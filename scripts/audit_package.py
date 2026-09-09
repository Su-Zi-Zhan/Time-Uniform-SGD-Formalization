"""Scan package contents and Markdown links. This is not mathematical verification."""
from pathlib import Path
from urllib.parse import unquote, urlsplit
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PUBLIC_PAPER_URL = 'https://arxiv.org/abs/2609.08537'
PUBLIC_REPOSITORY = 'Su-Zi-Zhan/Time-Uniform-SGD-Formalization'
OFFICIAL_REPOS = {
    'leanprover-community/mathlib4', 'leanprover-community/plausible',
    'leanprover-community/LeanSearchClient', 'leanprover-community/import-graph',
    'leanprover-community/ProofWidgets4', 'leanprover-community/aesop',
    'leanprover-community/quote4', 'leanprover-community/batteries', 'leanprover/lean4-cli',
}
PATTERNS = {
    'absolute_windows_path': r'(?<![A-Za-z])[A-Za-z]:[\\/](?:[^\s<>"\x27]+)',
    'unix_home_path': r'/(?:Users|home)/[A-Za-z0-9_.-]+',
    'root_or_mount_path': r'/(?:root|mnt|media|Volumes)/[A-Za-z0-9_.-]+',
    'email': r'\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b',
    'orcid': r'\b\d{4}-\d{4}-\d{4}-\d{3}[\dX]\b',
    'ssh_remote': r'git' + r'@[^\s]+|ssh' + r'://[^\s]+',
}
FORBIDDEN_NAMES = {'.git', '.hg', '.svn', '.vscode', '.idea', '.github', '.DS_Store',
                   'Thumbs.db', '__pycache__', '.gitmodules', '.gitconfig',
                   'scratch', '.lake'}

def audit(working_tree=False, private_terms=()):
    hits, official, files = [], set(), []
    def hit(path, category, line=None):
        # Never echo the matched personal value into an audit report.
        hits.append({'file': path.relative_to(ROOT).as_posix(), 'category': category, 'line': line})
    for path in sorted(ROOT.rglob('*')):
        rel = path.relative_to(ROOT)
        if working_tree and rel.parts[0] in {'.lake', '.git'}:
            continue
        if path.is_symlink():
            hit(path, 'symbolic_link')
        if path.name in FORBIDDEN_NAMES or path.suffix.lower() in {'.pyc', '.olean', '.ilean', '.tmp', '.bak', '.swp'} or path.name.endswith('~'):
            hit(path, 'cache_or_metadata')
        for term in private_terms:
            if term.casefold() in rel.as_posix().casefold():
                hit(path, 'private_term_in_filename')
        if not path.is_file():
            continue
        files.append(rel.as_posix())
        try:
            text = path.read_text(encoding='utf-8-sig')
        except UnicodeDecodeError:
            hit(path, 'unexpected_binary_file')
            continue
        for category, pattern in PATTERNS.items():
            for m in re.finditer(pattern, text):
                hit(path, category, text[:m.start()].count('\n') + 1)
        for term in private_terms:
            for m in re.finditer(re.escape(term), text, re.I):
                hit(path, 'known_private_term', text[:m.start()].count('\n') + 1)
        for m in re.finditer(r'https?://github\.com/([^\s)<>"\x27`]+)', text):
            repo = m.group(1).removesuffix('.git').rstrip('/')
            if repo == PUBLIC_REPOSITORY:
                continue
            if repo in OFFICIAL_REPOS:
                official.add(repo)
            else:
                hit(path, 'unreviewed_github_url', text[:m.start()].count('\n') + 1)
        if path.suffix.lower() == '.md':
            for m in re.finditer(r'\[[^\]\n]*\]\((<[^>]+>|[^)\n]+)\)', text):
                target = m.group(1).strip('<>')
                parsed = urlsplit(target)
                if parsed.scheme:
                    if target == PUBLIC_PAPER_URL:
                        continue
                    if parsed.scheme != 'https' or parsed.netloc not in {'lean-lang.org', 'github.com'}:
                        hit(path, 'unreviewed_external_link', text[:m.start()].count('\n') + 1)
                    continue
                resolved = (path.parent / unquote(parsed.path)).resolve()
                if not resolved.is_relative_to(ROOT) or not resolved.exists():
                    hit(path, 'broken_or_escaping_markdown_link', text[:m.start()].count('\n') + 1)
    result = {'passed': not hits, 'files_scanned': len(files), 'findings': hits,
              'permitted_public_paper_reference': PUBLIC_PAPER_URL,
              'permitted_public_project_repository': PUBLIC_REPOSITORY,
              'official_public_dependency_repositories': sorted(official),
              'ephemeral_lake_excluded': working_tree,
              'local_git_metadata_excluded': working_tree,
              'known_private_terms_supplied': bool(private_terms)}
    return result

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--working-tree', action='store_true', help='Exclude locally fetched .lake dependencies and .git metadata; omit for a strict distributable scan.')
    parser.add_argument('--private-terms-file', type=Path, help='Optional local newline-separated private terms; do not distribute that file.')
    parser.add_argument('--report', type=Path, help='Write a JSON report (relative to the current directory).')
    args = parser.parse_args()
    terms = args.private_terms_file.read_text(encoding='utf-8').splitlines() if args.private_terms_file else []
    result = audit(args.working_tree, [term for term in terms if term.strip()])
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2))
    raise SystemExit(0 if result['passed'] else 1)
