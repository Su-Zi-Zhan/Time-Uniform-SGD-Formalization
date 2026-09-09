"""Convenience orchestration only: Lean checks the mathematical proof terms."""
from pathlib import Path
import argparse
import json
import os
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
AUDITS = ['ProofAudit', 'SufficiencyAudit', 'NecessityAudit', 'ModelQuantifierAudit',
          'FrontierAudit', 'TargetAudit']

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audits-only', action='store_true', help='Run after a successful lake build; reuse the current compiled project.')
    args = parser.parse_args()
    if sys.flags.optimize:
        raise SystemExit('Run Python without -O: the audit scripts use assertions.')
    lake = shutil.which('lake')
    if lake is None:
        raise SystemExit('Install the pinned Lean/Lake toolchain and make lake available on PATH.')
    (ROOT / 'logs').mkdir(exist_ok=True)
    # Do not permit an inherited development search path to supply project modules.
    env = os.environ.copy()
    for name in ['LEAN_PATH', 'LEAN_SRC_PATH']:
        env.pop(name, None)
    env['PYTHONUTF8'] = '1'
    env['PYTHONDONTWRITEBYTECODE'] = '1'
    steps = []
    summary_path = ROOT / 'logs/VerificationSummary.json'
    summary = {'passed': False, 'build_requested': not args.audits_only, 'steps': steps}
    summary_path.write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')

    def run(command, name, build=False):
        executable = lake if command[0] == 'lake' else sys.executable
        print('Running: ' + ' '.join(command), flush=True)
        completed = subprocess.run([executable, *command[1:]], cwd=ROOT, env=env,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   encoding='utf-8', errors='replace')
        lines = [line for line in completed.stdout.splitlines() if line.strip()]
        if build and completed.returncode == 0:
            output = 'Command: lake build\nExit status: 0\n' + (lines[-1] if lines else '(No output)') + '\n'
            output += 'Summary only; routine progress and lint warnings omitted.\n'
        else:
            output = completed.stdout
        (ROOT / 'logs' / (name + '.log')).write_text(output, encoding='utf-8')
        steps.append({'command': command, 'exit_status': completed.returncode, 'log': 'logs/' + name + '.log'})
        if completed.returncode:
            summary_path.write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')
            print(completed.stdout, file=sys.stderr)
            raise SystemExit(completed.returncode)
        if lines and command[0] == 'python':
            print(lines[-1], flush=True)

    run(['python', 'scripts/audit_sources.py'], 'SourceCheck')
    if not args.audits_only:
        run(['lake', 'build'], 'FinalBuild', build=True)
    # Lake may use only the artifact's module paths and the installed Lean runtime.
    probe = "import json,os;print(json.dumps({k:os.environ.get(k,'') for k in ['LEAN_PATH','LEAN_SRC_PATH']}))"
    check = subprocess.run([lake, 'env', sys.executable, '-c', probe], cwd=ROOT, env=env,
                           capture_output=True, text=True, encoding='utf-8', check=True)
    search_paths = json.loads(check.stdout)
    prefix = subprocess.run([lake, 'env', 'lean', '--print-prefix'], cwd=ROOT, env=env,
                            capture_output=True, text=True, encoding='utf-8', check=True)
    runtime = Path(prefix.stdout.strip()).resolve()
    counts = {'artifact_paths': 0, 'installed_toolchain_paths': 0}
    for value in search_paths.values():
        for item in filter(None, value.split(os.pathsep)):
            path = (ROOT / item).resolve()
            if path.is_relative_to(ROOT):
                counts['artifact_paths'] += 1
            elif path.is_relative_to(runtime):
                counts['installed_toolchain_paths'] += 1
            else:
                raise SystemExit('Portability failure: Lake search path escapes the artifact and installed toolchain.')
    summary['module_search_path_check'] = dict(counts, passed=True)
    for name in AUDITS:
        run(['lake', 'env', 'lean', 'reconnaissance/' + name + '.lean'], name)
    for name in ['check_axiom_reports', 'audit_model_freeze', 'audit_manuscript_targets']:
        run(['python', 'scripts/' + name + '.py'], name)
    run(['python', 'scripts/audit_package.py', '--working-tree'], 'PackageCheck')
    summary['passed'] = True
    summary_path.write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')
    print('PASS: artifact verification completed; all production theorem axioms are standard.', flush=True)

if __name__ == '__main__':
    main()
