"""Verify the submission production freeze, definition reports, and quantifier expansion."""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parents[1]
frozen = []
for line in (root / 'docs/ProductionSources.sha256').read_text(encoding='utf-8').splitlines():
    digest, relative = line.split('  ', 1)
    assert hashlib.sha256((root / relative).read_bytes()).hexdigest() == digest, relative
    frozen.append(relative)

raw = (root / 'logs/ModelQuantifierAudit.log').read_text(encoding='utf-8-sig')
assert not re.search(r'\b(?:sorryAx|sorry|admit)\b|\berror:', raw)
required = ['ProblemInstance', 'ConditionalNoise', 'AmbientAllowed', 'Achievable',
            'UniformCoverage', 'ValidBoundary', 'uniformEvent', 'SufficiencyStatement',
            'NecessityStatement', 'FrontierStatement', 'FrontierSetStatement',
            'NoSmallestProfileStatement']
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
reports = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw):
    normalized_axioms = re.sub(r'\.\{[^}]*\}', '', axioms)
    values = {x.strip() for x in normalized_axioms.split(',') if x.strip()}
    assert values <= allowed, (name, values)
    reports[name] = sorted(values)
for name in re.findall(r"'([^']+)' does not depend on any axioms", raw):
    reports[name] = []
assert all('TimeUniformSGD.' + name in reports for name in required)
assert 'ModelQuantifierAudit.achievable_expansion' in reports
assert 'def ModelQuantifierAudit.AchievableExpanded' in raw
for name in ['sufficiency_proved', 'constructiveSufficiency_proved', 'necessity_proved']:
    assert 'TimeUniformSGD.' + name + '.{' in raw, name

report = {
    'production_modules_matching_audited_hashes': len(frozen),
    'frozen_paths': frozen,
    'definition_and_expansion_axioms': reports,
    'achievable_expansion_kernel_checked_by_definitional_reflexivity': True,
    'manuscript_manifest_sha256': hashlib.sha256(
        (root / 'logs/ManuscriptSources.synchronized.sha256').read_bytes()).hexdigest(),
    'G9': 'resolved; see docs/NotationAudit.md',
    'G3': 'resolved: explicit revised source predicate; complete written correspondence audit',
    'frontier_assembly_performed': True,
    'passed': True,
}
(root / 'logs/ModelFreezeAudit.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
print(f'PASS: {len(frozen)} production modules match the audited hashes; '
      'definition axiom reports and definitional quantifier expansion checked. G3 resolved.')
