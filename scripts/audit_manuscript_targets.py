"""Check recorded manuscript-to-proof coverage; manuscript sources are not bundled."""
from pathlib import Path
import json

root = Path(__file__).resolve().parents[1]
inventory = json.loads((root / 'docs/ManuscriptTargetInventory.json').read_text(encoding='utf-8'))
source = json.loads((root / 'logs/SourceAudit.json').read_text(encoding='utf-8'))
known = set(source['theorems'])
rows = inventory['rows']
for row in rows:
    if row['status'] == 'proved':
        assert row['proofs'] and set(row['proofs']) <= known, row['label']
    else:
        assert row['label'] == 'thm:intro-frontier'
assert len(rows) == 34
assert sum(row['status'] == 'proved' for row in rows) == 33
assert len({row['label'] for row in rows if row['status'] == 'proved' and row['label'] != '(unlabelled)'}) == 32
assert len(source['target_proofs']) == 39
report = dict(inventory, formal_statement_targets=39,
              recorded_proof_coverage_checked=True, manuscript_sources_reparsed=False, passed=True)
(root / 'logs/ManuscriptTargetAudit.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
print('PASS: recorded map covers 33 manuscript environments, 32 labelled targets, and 39 formal Statement targets.')
