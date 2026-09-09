"""Structural/source audit only; mathematical truth is checked by Lean, not this script."""
from pathlib import Path
import hashlib
import json
import re
from functools import cache

root = Path(__file__).resolve().parents[1]
production = [root / 'TimeUniformSGD.lean', *sorted((root / 'TimeUniformSGD').rglob('*.lean'))]

def uncomment(text):
    # All production comments in this project are non-nested.
    return re.sub(r'--[^\n]*', '', re.sub(r'/\-.*?\-/', '', text, flags=re.S))

def statements(text):
    text = uncomment(text)
    result = {}
    for match in re.finditer(r'^def (\w+Statement) : Prop :=(.*?)(?=^(?:def |noncomputable def |theorem |open |section |variable |namespace |set_option |end\b)|\Z)',
                             text, flags=re.M | re.S):
        result[match[1]] = re.sub(r'\s+', '', match[2])
    return result

def theorem_names(code):
    """Track the project's explicit namespace/section blocks, including nested namespaces."""
    scopes = []
    for line in code.splitlines():
        opening = re.match(r'^(namespace|section)(?:\s+([\w.]+))?\s*$', line)
        if opening:
            scopes.append((opening[1], opening[2]))
            continue
        if re.match(r'^end(?:\s+[\w.]+)?\s*$', line):
            assert scopes, ('unmatched end', line)
            scopes.pop()
            continue
        theorem = re.match(r'^(?:@\[[^\]\n]*\][ \t]+)?theorem[ \t]+([\w.]+)', line)
        if theorem:
            qualified = '.'.join([name for kind, name in scopes if kind == 'namespace'] + [theorem[1]])
            assert qualified.startswith('TimeUniformSGD.'), qualified
            yield qualified.removeprefix('TimeUniformSGD.')
    assert not scopes, ('unclosed scopes', scopes)

baseline = json.loads((root / 'docs/FrozenSourceInventory.json').read_text(encoding='utf-8'))
before = baseline['original_statement_normalized_sha256']
frozen = {}
for line in (root / 'docs/ProductionSources.sha256').read_text(encoding='utf-8').splitlines():
    digest, relative = line.split('  ', 1)
    assert hashlib.sha256((root / relative).read_bytes()).hexdigest() == digest, relative
    frozen[relative] = digest
assert set(frozen) == {p.relative_to(root).as_posix() for p in production}

after = {}
theorems = []
graph = {}
target_proofs = {}
for path in production:
    raw = path.read_text(encoding='utf-8')
    code = uncomment(raw)
    assert not re.search(r'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide)\b', code), path
    after.update(statements(raw))
    for proof, target in re.findall(r'^theorem\s+(\w+)\s*:\s*(\w+Statement)(?:\.\{[^}]*\})?\s*:=', code, flags=re.M):
        assert target not in target_proofs, ('duplicate target proof', target)
        target_proofs[target] = proof
    theorems += list(theorem_names(code))
    imports = re.findall(r'^import\s+(\S+)', code, flags=re.M)
    module = str(path.relative_to(root).with_suffix('')).replace('\\', '.').replace('/', '.')
    graph[module] = [name for name in imports if name.startswith('TimeUniformSGD')]
    assert all(not name.lower().startswith(('reconnaissance', 'scratch')) for name in imports)
    for name in graph[module]:
        assert (root / (name.replace('.', '/') + '.lean')).is_file(), (path, name)
assert all(hashlib.sha256(after.get(k, '').encode('utf-8')).hexdigest() == v for k, v in before.items()), 'Frozen proposition hash mismatch'
new_statements = sorted(set(after) - set(before))
assert len(theorems) == len(set(theorems)), 'duplicate theorem inventory entries'

visited = set()
def visit(module, active):
    assert module not in active, ('import cycle', module)
    if module in visited:
        return
    for dependency in graph[module]:
        visit(dependency, active | {module})
    visited.add(module)
visit('TimeUniformSGD', set())
assert visited == set(graph), ('unbuilt modules', sorted(set(graph) - visited))

necessity_dependencies = set()
def visit_necessity(module):
    if module in necessity_dependencies:
        return
    necessity_dependencies.add(module)
    for dependency in graph[module]:
        visit_necessity(dependency)
visit_necessity('TimeUniformSGD.Necessity.NecessityProof')
assert not any(name.startswith('TimeUniformSGD.Sufficiency.') for name in necessity_dependencies)

@cache
def closure(module):
    result = {module}
    for dependency in graph[module]:
        result |= closure(dependency)
    return result

sequence_dependencies = closure('TimeUniformSGD.Profiles.SmallerProfile')
assert all(not any(part in name for part in ['Sufficiency', 'Necessity', 'Frontier', 'Probability', 'NoSmallest'])
           for name in sequence_dependencies), sequence_dependencies
assert set(target_proofs) == set(after), {'unproved_targets': sorted(set(after) - set(target_proofs))}
assert set(target_proofs.values()) <= set(theorems)
main_dependencies = {name: sorted(closure(module)) for name, module in {
    'sufficiency_proved': 'TimeUniformSGD.Sufficiency.Theorem',
    'necessity_proved': 'TimeUniformSGD.Necessity.NecessityProof',
    'frontier_proved': 'TimeUniformSGD.FrontierProof',
    'frontierSet_proved': 'TimeUniformSGD.FrontierProof',
    'noSmallestProfile_proved': 'TimeUniformSGD.NoSmallestProfile',
}.items()}

assert theorems == baseline['theorems']
assert target_proofs == baseline['target_proofs']

audit = ['import TimeUniformSGD', '', '/-! Kernel axiom reports for every production theorem. -/', '']
audit.extend('#print axioms TimeUniformSGD.' + name for name in theorems)
assert (root / 'reconnaissance/ProofAudit.lean').read_text(encoding='utf-8') == '\n'.join(audit) + '\n', 'Proof inventory differs from Lean audit entry point'
targets_audit = ['import TimeUniformSGD', '', '/-! Kernel checks of every target-proof type. -/', '']
for target, proof in sorted(target_proofs.items()):
    targets_audit.append(f'example : TimeUniformSGD.{target} := TimeUniformSGD.{proof}')
    targets_audit.append(f'#print axioms TimeUniformSGD.{proof}')
assert (root / 'reconnaissance/TargetAudit.lean').read_text(encoding='utf-8') == '\n'.join(targets_audit) + '\n', 'Target inventory differs from Lean audit entry point'
report = {'statement_count': len(after), 'original_statement_count': len(before),
          'all_target_statements_have_proofs': True, 'target_proofs': target_proofs,
          'pure_sequence_dependency_closure': sorted(sequence_dependencies),
          'pure_sequence_independent_of_achievability_and_probability': True,
          'main_theorem_module_dependency_closures': main_dependencies,
          'original_statement_normalized_sha256': before,
          'new_statements': new_statements,
          'all_original_statements_unchanged': True,
          'production_module_count_including_root': len(production), 'theorem_declaration_count': len(theorems),
          'theorems': theorems, 'production_import_graph': graph,
          'no_placeholders_or_extra_axiom_declarations': True,
          'all_production_modules_reachable_from_default_root': True,
          'necessity_has_no_sufficiency_module_dependency': True,
          'necessity_module_dependencies': sorted(necessity_dependencies),
          'production_files_matching_audited_sha256': len(frozen),
          'manuscript_source_not_bundled': True}
(root / 'logs/SourceAudit.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
print(f'{len(before)} original proposition definitions unchanged; {len(new_statements)} new statements; '
      f'{len(theorems)} theorem declarations; '
      f'{len(production)} modules reachable; {len(frozen)} production file hashes unchanged.')
print('Run lake build and lake env lean reconnaissance/ProofAudit.lean to check proof terms.')
