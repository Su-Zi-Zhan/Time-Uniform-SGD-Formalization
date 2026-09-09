"""Check coverage and allowed axioms in saved Lean kernel reports."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
source = json.loads((root / 'logs/SourceAudit.json').read_text(encoding='utf-8'))
expected = {'TimeUniformSGD.' + name for name in source['theorems']}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}

def inspect(path):
    raw = path.read_text(encoding='utf-8-sig')
    assert not re.search(r'\b(?:sorryAx|sorry|admit)\b|\berror:', raw), path
    records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw)
    found = set(re.findall(r"'([^']+)' does not depend on any axioms", raw))
    for name, axiom_text in records:
        axioms = {x.strip() for x in axiom_text.split(',') if x.strip()}
        assert axioms <= allowed, (name, axioms - allowed)
        found.add(name)
    return found

found = inspect(root / 'logs/ProofAudit.log')
assert found == expected, {'missing': sorted(expected - found), 'extra': sorted(found - expected)}
targets = inspect(root / 'logs/SufficiencyAudit.log')
assert {'TimeUniformSGD.constructiveSufficiency_proved', 'TimeUniformSGD.sufficiency_proved'} <= targets
necessity_targets = inspect(root / 'logs/NecessityAudit.log')
assert 'TimeUniformSGD.necessity_proved' in necessity_targets
all_targets = inspect(root / 'logs/TargetAudit.log')
assert all_targets == {'TimeUniformSGD.' + p for p in source['target_proofs'].values()}
frontier_targets = inspect(root / 'logs/FrontierAudit.log')
main_names = ['constructiveSufficiency_proved', 'sufficiency_proved', 'necessity_proved',
              'frontier_proved', 'frontierSet_proved', 'noSmallestProfile_proved']
assert {'TimeUniformSGD.' + name for name in main_names} <= frontier_targets
raw_frontier = (root / 'logs/FrontierAudit.log').read_text(encoding='utf-8-sig')
main_axioms = {}
for name, axiom_text in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw_frontier):
    if name.removeprefix('TimeUniformSGD.') in main_names:
        main_axioms[name] = sorted({x.strip() for x in axiom_text.split(',') if x.strip()})
assert set(main_axioms) == {'TimeUniformSGD.' + name for name in main_names}
assert all(set(axioms) == allowed for axioms in main_axioms.values())
result = {'all_production_theorems_audited': len(found), 'allowed_axioms': sorted(allowed),
          'target_statement_count_audited': len(all_targets),
          'main_theorem_axiom_closures': main_axioms,
          'frontier_target_reports': sorted(frontier_targets),
          'sufficiency_target_reports': sorted(targets),
          'necessity_target_reports': sorted(necessity_targets), 'passed': True}
(root / 'logs/AxiomAudit.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
print(f'PASS: all {len(found)} production theorems audited; only standard logical axioms.')
