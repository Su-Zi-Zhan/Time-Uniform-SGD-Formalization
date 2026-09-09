# Time-Uniform Raw-Iterate SGD in Lean 4

This repository contains the Lean 4 formalization accompanying
[**The Exact Time-Uniform Rate Frontier for Stochastic Gradient Descent on Smooth Convex Objectives**](https://arxiv.org/abs/2609.08537)
(arXiv:2609.08537).
The targeted theoretical results are machine-checked in Lean 4 on Mathlib,
establishing the exact time-uniform raw-iterate rate frontier for stochastic
gradient descent on smooth convex objectives.

**Lean 4.31.0** · **Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`**.
Main theorem: **`TimeUniformSGD.frontier_proved`**.
Verify from this directory with `lake build`, then
`python scripts/verify_artifact.py --audits-only` (Python 3.10+).

## The main theorem

The frozen statement in [Frontier.lean](TimeUniformSGD/Frontier.lean) is:

```lean
namespace TimeUniformSGD
universe uE uΩ uSeed

def FrontierStatement : Prop :=
  ∀ h : RateProfile, AdmissibleProfile h →
    (Achievable.{uE, uΩ, uSeed} h ↔ DyadicSummable h)

end TimeUniformSGD
```

Its proved declaration in [FrontierProof.lean](TimeUniformSGD/FrontierProof.lean)
has the exact signature `frontier_proved : FrontierStatement.{uE,uΩ,uSeed}`.
The code block above reproduces the target definition; it is not a replacement proof.

For a positive, eventually nondecreasing profile $h=o(\sqrt n)$, this is the paper's
exact frontier: a uniform raw-iterate boundary of order
$\min\{1,h(n)/\sqrt n\}$ is achievable if and only if
$\sum_{j\ge1}h(2^j)^{-2}<\infty$.
For each profile and positive problem parameters, **one deterministic schedule is
selected before confidence, instance, and horizon**. The constant may depend on
confidence, but precedes the instance and time. The probability bound holds on
**one event simultaneously over all positive times**, rather than on separately
chosen fixed-time events. [ModelQuantifierAudit.lean](reconnaissance/ModelQuantifierAudit.lean)
expands this quantifier order and checks definitional equality.

## What is formalized

Names in the table have namespace `TimeUniformSGD`.

| Paper result | Lean statement | Proved declaration | Source file |
|---|---|---|---|
| Exact frontier (`thm:main`) | `FrontierStatement` | `frontier_proved` | [FrontierProof](TimeUniformSGD/FrontierProof.lean) |
| Set equality (`thm:main`) | `FrontierSetStatement` | `frontierSet_proved` | [FrontierProof](TimeUniformSGD/FrontierProof.lean) |
| Constructive sufficiency / Algorithm 1 | `ConstructiveSufficiencyStatement` | `constructiveSufficiency_proved` | [Sufficiency/Theorem](TimeUniformSGD/Sufficiency/Theorem.lean) |
| Sufficiency (`thm:sufficiency`) | `SufficiencyStatement` | `sufficiency_proved` | [Sufficiency/Theorem](TimeUniformSGD/Sufficiency/Theorem.lean) |
| Necessity (`thm:necessity`) | `NecessityStatement` | `necessity_proved` | [NecessityProof](TimeUniformSGD/Necessity/NecessityProof.lean) |
| Conditional restart (`thm:additive-conditional-restart`) | `RestartStatement` | `restart_proved` | [Restart](TimeUniformSGD/Probability/Restart.lean) |
| Global radius (`lem:global-radius`) | `GlobalRadiusStatement` | `globalRadius_proved` | [GlobalRadius](TimeUniformSGD/Probability/GlobalRadius.lean) |
| No-smallest-profile (`cor:no-smallest-profile`) | `NoSmallestProfileStatement` | `noSmallestProfile_proved` | [NoSmallestProfile](TimeUniformSGD/NoSmallestProfile.lean) |

The complete [theorem correspondence](docs/TheoremCorrespondence.md) includes
intermediate results and definitions. There are 32 distinct labelled paper targets
plus the Appendix restart restatement, 39 formal `Statement` targets, and 442
production theorem declarations in 80 Lean files including the root module.

## How it was verified

The complete project passes `lake build`. Every production theorem declaration
has its **transitive axiom closure** inspected through Lean's `#print axioms`;
all 442 use only the standard logical axioms `propext`, `Classical.choice`, and
`Quot.sound` (or a subset). Each of the six main results uses exactly these three.
All 39 named Statement targets are paired with checked proof terms.

Production code contains no `sorry`, `sorryAx`, `admit`, custom `axiom`, `unsafe`,
or `native_decide`. Source scans check this and the complete production import
closure. SHA-256 checks preserve every production file, including frozen theorem
definitions; the 27 original proposition definitions also retain their normalized
hashes. These checks detect snapshot drift; they do not prove mathematics.

**Trust boundary:** Lean kernel checking establishes correctness of the formal
statements. It does not by itself establish that those statements represent the
manuscript. The stochastic-optimization model correspondence was separately
audited in [ModelCorrespondenceAudit.md](docs/ModelCorrespondenceAudit.md), which
distinguishes kernel-proved supporting facts from written representation arguments.
The [certificate](docs/FormalizationCertificate.md) records scope and gap disposition.

## Check it yourself

Install [Lean and Lake](https://lean-lang.org/install/) and use the pinned toolchain.
Clone this repository:

```sh
git clone https://github.com/Su-Zi-Zhan/Time-Uniform-SGD-Formalization.git
cd Time-Uniform-SGD-Formalization
```

From the project root, the shortest build and complete proof/axiom check is:

```sh
lake build
python scripts/verify_artifact.py --audits-only
```

Alternatively, one command includes the build and every audit:

```sh
python scripts/verify_artifact.py
```

The runner uses only Python's standard library and invokes Lean; it establishes no
mathematical fact outside Lean. Successful completion ends with
`PASS: artifact verification completed; all production theorem axioms are standard.`
Fresh reports are written to `logs/`. On systems where the Python executable is
called `python3`, substitute that name for `python`.

For individual inspection, this is the full verification sequence. Save each Lean
audit's output under its matching name in `logs/` before running the report checkers
(the runner does this portably, including UTF-8 output on Windows):

```sh
python scripts/audit_sources.py
lake build
lake env lean reconnaissance/ProofAudit.lean
lake env lean reconnaissance/SufficiencyAudit.lean
lake env lean reconnaissance/NecessityAudit.lean
lake env lean reconnaissance/ModelQuantifierAudit.lean
lake env lean reconnaissance/FrontierAudit.lean
lake env lean reconnaissance/TargetAudit.lean
python scripts/check_axiom_reports.py
python scripts/audit_model_freeze.py
python scripts/audit_manuscript_targets.py
python scripts/audit_package.py --working-tree
```

| Check | What success establishes |
|---|---|
| `audit_sources.py` | All 80 production hashes match; frozen definitions, 442-theorem inventory, 39 target pairings, import closure and forbidden-token checks agree. |
| `lake build` | Lean compiles every production module reachable from the default root. |
| `ProofAudit.lean` | Lean reports the transitive axioms of every production theorem. |
| `SufficiencyAudit.lean`, `NecessityAudit.lean` | Inspect both directions, their signatures and selected supporting results. |
| `ModelQuantifierAudit.lean` | Inspect model fields and definition axioms; kernel-check the expanded achievability formula by definitional reflexivity. |
| `FrontierAudit.lean`, `TargetAudit.lean` | Check main results, Appendix A properties, integer endpoints and all target/proof types. |
| `check_axiom_reports.py` | Every expected theorem report is present and uses only allowed axioms; prints `PASS: all 442 production theorems audited; only standard logical axioms.` |
| `audit_model_freeze.py` | Verify frozen source hashes, model-definition reports and the checked quantifier expansion. |
| `audit_manuscript_targets.py` | Check proof coverage against the shipped manuscript inventory; it does not reparse absent manuscript sources. |
| `audit_package.py --working-tree` | Scan project files and Markdown links, excluding fetched `.lake` dependencies and local `.git` metadata. The public paper and project links are explicitly permitted. Omit the flag for a strict scan of a source package without caches or Git history. |

The first build needs the public dependencies pinned by Lake. If desired,
`lake exe cache get` obtains Mathlib's standard precompiled dependency cache before
`lake build`; otherwise missing dependency outputs are built locally. Once Lean
and these dependencies are available, proof verification needs no network, web
API, external prover, LLM, remote service, private repository or proprietary data.
The runner checks that module search paths remain within the artifact or the
installed Lean toolchain. Existing lint warnings do not indicate proof failures.

## Relation to the paper

The accompanying paper is available on [arXiv](https://arxiv.org/abs/2609.08537).
The following documents record the synchronized manuscript revision used for the
formalization, its theorem correspondence, and the verification evidence:
[theorem map](docs/TheoremCorrespondence.md),
[formalization certificate](docs/FormalizationCertificate.md) and
[model correspondence audit](docs/ModelCorrespondenceAudit.md).
The model audit covers the exact pre-query filtration, conditional vector-valued
noise, the manuscript's explicit causal oracle-response measurability condition,
arbitrary probability spaces without `StandardBorelSpace`, and the operational
quantifier order. G1–G10 are resolved. The historical diagnostic explains the
causal clarification and is excluded by the synchronized manuscript's premise.

The manuscript hashes identify the revision used for the recorded correspondence
audit; they do not certify subsequent paper revisions. The anonymity audit and
packaging reports describe the original anonymous supplementary snapshot. This
public README intentionally identifies the accompanying paper.

## Project structure

- `TimeUniformSGD/Basic/` — profiles, schedules, dyadic and Hilbert foundations.
- `TimeUniformSGD/Optimization/` — smooth-convex and deterministic SGD inequalities.
- `TimeUniformSGD/Probability/` — conditional MGF, martingale, restart and radius machinery.
- `TimeUniformSGD/Sufficiency/` — the constructive upper-bound proof.
- `TimeUniformSGD/Necessity/` — the lower bound and Gaussian witnesses.
- `TimeUniformSGD/Profiles/` — the independent Appendix A smaller-profile construction.
- `TimeUniformSGD/Audit/` — proved supporting model and boundary facts, including the historical diagnostic.
- `Frontier.lean`, `FrontierProof.lean`, `NoSmallestProfile.lean` inside `TimeUniformSGD/` — frozen final targets and proofs.
- `docs/` — correspondence, certificate, source audits, frozen inventories and the original submission audit.
- `reconnaissance/` — Lean verification entry points; not imported by production proofs.
- `scripts/` — portable verification and source-audit utilities.
- `logs/` — freshly generated final audit reports and a compact build summary.

## Toolchain

Lean is pinned in [lean-toolchain](lean-toolchain) to `leanprover/lean4:v4.31.0`.
Mathlib is pinned in [lakefile.toml](lakefile.toml) and
[lake-manifest.json](lake-manifest.json) to
`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`; the manifest also pins transitive dependencies.

## Scope

The targeted mathematical results of the synchronized manuscript are formally
verified, including the exact frontier and no-smallest-profile corollary.
Narrative prose, literature comparisons, and the illustrative iterated-logarithm
examples classified as non-target are outside this claim. The manuscript sources
are not bundled; their logical-path hashes identify the audited revision and
are not recomputed by standalone verification.

## License

This project's source and documentation are released under the [MIT License](LICENSE).
Lean, Mathlib and other dependencies retain their own licenses.
