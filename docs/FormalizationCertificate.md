# Final formalization certificate

**Proof status: complete.** All targeted mathematical results of the synchronized
manuscript are proved in Lean, and G1–G10 are resolved. Model correspondence combines
kernel-proved supporting facts, the explicit revised source assumption, and the
documented mathematical transport argument; it is not misrepresented as a separate
kernel-checked bidirectional instance conversion.

## Source and toolchain

Manuscript: **The Exact Time-Uniform Rate Frontier for the Last Iterate of
Stochastic Gradient Descent on Smooth Convex Objectives** (the submitted manuscript).
The synchronized revision at Section 2 in the submitted manuscript requires that
every pre-query measurable query has a next-history measurable oracle response.
The source manifest is [`ManuscriptSources.synchronized.sha256`](../logs/ManuscriptSources.synchronized.sha256).

| Source identifier | SHA-256 |
|---|---|
| Revised 14-file manifest | `a5b9ac7f3d8bb0ad19222c638eac7644a2e3abd607dc0b22c8df43f022859c7c` |
| Logical manuscript source `main.tex` | `e2478476a63b17da7aab98a6c35551865b544f21d310071f6cc240ea947525ce` |
| Logical manuscript source `sections/preliminaries.tex` | `a6b8065f082fe2c213223efd79e1f0a0ab21444fa24f476b48551122527256f1` |

The manifest identifies the manuscript revision corresponding to the submitted
paper. Its entries use logical manuscript paths. The manuscript source is not
bundled; the standalone checks do not claim to recompute these manuscript hashes.

Lean: **`leanprover/lean4:v4.31.0`**.
Mathlib: **`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`**, pinned in [lake-manifest.json](../lake-manifest.json).
The supplementary artifact is a source snapshot with no version-control metadata.

## Formal model

The full correspondence and written derivations are in
[`ModelCorrespondenceAudit.md`](ModelCorrespondenceAudit.md).

| Definition 2.1 requirement | `ProblemInstance` fields | Correspondence |
|---|---|---|
| Positive finite Euclidean dimension or $\ell_2$ | `E`, `ambient` | Exact up to real linear isometry; all needed convexity, smoothness, oracle, recursion, norm, and event invariances proved in the written audit |
| Real Hilbert space and Borel random vectors | `normed`, `innerProduct`, `complete`, `measurableE`, `borelE` | Hilbert/Borel conventions; separability derived, not assumed additionally |
| Convex Fréchet differentiable $L$-smooth objective | `objective` | Exact predicates; no strong convexity or PL condition |
| Deterministic $x_0$, chosen minimizer $x^*$, distance at most $R$ | `x0`, `xstar`, `minimizes`, `initial_distance` | Exact explicit source requirement |
| Arbitrary probability space | `Ω`, `measurableΩ`, `μ`, `probability` | No topology or `StandardBorelSpace Ω` restriction |
| Independent random seeds | `Seed`, `measurableSeed`, `ξ`, `seed_measurable`, `seed_independent` | Joint seed independence; no identical-law requirement |
| Exact pre-query seed history | `F`, `pre_query` | Equality to previous seed comaps; no enlarged or completed history |
| Revised causal query measurability | `G`, `query_measurable` | Every time and every pre-query measurable query; evaluated response measurable in $\mathcal F_{t+1}$; no joint-measurability requirement on $G$ |
| Conditional zero mean and exponential norm-square bound | `noise`, `ConditionalNoise` | Integrability and a.e. ordinary conditional expectations; finiteness and noise integrability follow from the exponential-moment assumption |

A random query is a function $q : \Omega\to E$, and its evaluated response is
$\omega\mapsto G(q(\omega),\xi_t(\omega))$. Substitution in the revised sentence
gives exactly `∀ t q, Measurable[F t] q → Measurable[F (t+1)] (fun ω => G (q ω) (ξ t ω))`;
applying that predicate to each $t,q$ gives the converse. No Lean hypothesis changed.
The earlier indiscrete-seed diagnostic violates this new explicit premise and is
retained solely to explain the clarification, not as an unresolved gap.

All space universes are arbitrary parameters. Evaluated state-dependent noise
need not be independent. Iterates, noise, and stochastic gradients are not assumed
bounded. `sgd_adapted` and `oracleNoise_conditional` prove the actual trajectory
bridge. `lintegral_finite_of_condLExp_bound` and `integrable_of_exp_norm_sq` prove
the principal integrability consequences; totalized conditional expectations do
not admit nonintegrable noise under `ConditionalNoise`.

## Exact main results and operational quantifiers

All names have namespace `TimeUniformSGD` and the original arbitrary universe
parameters `uE`, `uΩ`, `uSeed`.

| Frozen target | Proved theorem |
|---|---|
| `ConstructiveSufficiencyStatement` | `constructiveSufficiency_proved` |
| `SufficiencyStatement` | `sufficiency_proved` |
| `NecessityStatement` | `necessity_proved` |
| `FrontierStatement` | `frontier_proved` |
| `FrontierSetStatement` | `frontierSet_proved` |
| `NoSmallestProfileStatement` | `noSmallestProfile_proved` |

For admissible $h$, the frontier is exactly
$\mathrm{Achievable}(h)\leftrightarrow\sum_{j\ge1}h(2^j)^{-2}<\infty$.
The operational left side has the quantifiers
$$h\in\mathcal H_0\ \wedge\ \forall L,R,\sigma>0\ \exists\eta:\mathbb N\to\mathbb R,\ (\forall t,\eta_t\ge0)\ \wedge\ \forall\alpha\in(0,1)\ \exists C\in\mathbb R\ \forall P,$$
$$1-\alpha\le\mu_P\{\omega:\forall n\in\mathbb N_+,\ \Delta_n^P(\omega)\le C\min(1,h(n)/\sqrt n)\}.$$
One deterministic schedule precedes confidence, instance, and horizon. The finite
real constant follows confidence but precedes instance and time. Probability
surrounds one event containing every positive time, with the exact cap.
`ModelQuantifierAudit.achievable_expansion` checks the expanded formula by
definitional reflexivity; signatures and definitions are in
[`ModelQuantifierAudit.log`](../logs/ModelQuantifierAudit.log).

The frontier instantiates necessity at $L=R=\sigma=1$, $\alpha=1/2$.
Proved coverage monotonicity replaces unrestricted $C$ by $\max(C,1)>0$, and
$\min(1,h(n)/\sqrt n)\le h(n)/\sqrt n$ supplies the uncapped envelope. No sign of
the original $C$ is assumed. The set equality uses extensionality; admissibility
is part of `Achievable` and explicit on the criterion side.

Appendix A is proved independently in `Profiles/`: summable tails, increasing
thresholds, divergent positive block weights preserving weighted summability,
$r_j=H_j/\sqrt{c_j}$, its running maximum, and the exact positive-integer extension.
The resulting $g$ is admissible, has summable dyadic reciprocal squares, and
satisfies **$g=o(h)$**. Only the final wrapper uses frontier for achievability.
[`AppendixAAudit.md`](AppendixAAudit.md) records the indexing and auxiliary tail-budget
conventions, the finite-prefix argument, and all pure sequence properties.

## Target coverage and gap disposition

[`ManuscriptTargetAudit.json`](../logs/ManuscriptTargetAudit.json) inventories
**33 targeted theorem environments**: **32 distinct labelled results** plus the
Appendix restart restatement. Every one is covered by proved declarations.
The one informal introductory theorem environment is non-target descriptive material.
**All 39 named formal `Statement` targets have kernel-checked proof pairings**;
these include constructive versions and supporting propositions, so their count
differs from the number of numbered paper results. The full mapping is in
[`TheoremCorrespondence.md`](TheoremCorrespondence.md).

| Gap | Final resolution |
|---|---|
| G1 | Direct compensated conditional MGF proved on arbitrary measurable probability spaces |
| G2 | Arbitrary predictable comparators handled by proved integrability; localization also proved |
| G3 | Explicit submitted-manuscript causal assumption plus complete field, isometry, universe, and integrability correspondence |
| G4 | Corrected energy upper-bound algebra and proved necessity chain |
| G5 | Corrected squared radius calibration, proved |
| G6 | Corrected tolerance-envelope limit, proved |
| G7 | Full Gaussian Mills/density factor retained and proved |
| G8 | Proved recurrence barrier; the printed odd-index aggregate is also valid by the written check |
| G9 | Explicit boundary signs with proved padding, integer extension, positive terminal tails, and exact endpoints |
| G10 | Proved confidence split, first-power Riccati constant, and explicit overshoot premise |

No gap remains open. Exact formulas and source resolutions are in
[`FormalizationGaps.md`](FormalizationGaps.md) and [`NotationAudit.md`](NotationAudit.md).

## Proof integrity and reproducibility

From the extracted artifact root, run `python scripts/verify_artifact.py`. It runs
the following verification sequence and saves fresh outputs in `logs/`:

```text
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
```

Requirements are Lean/Lake as pinned and Python 3.10 or later (standard library
only). Build and audit results are recorded in [VerificationSummary.json](../logs/VerificationSummary.json).
Existing Lean lint warnings are retained in frozen sources; there are no build errors
in the successful verification. Logs are freshly generated, with the build log
limited to its exit status and final completion line.

Production inventory: **80 modules including the root, 442 theorem declarations**.
Every theorem's transitive axiom closure passed. Each of the six main proof
declarations depends on exactly **`propext`, `Classical.choice`, `Quot.sound`**,
with no additional axiom; [`AxiomAudit.json`](../logs/AxiomAudit.json) records them
separately. Model, event, achievability, and target definitions are also inspected,
and the correspondence audit checks their semantic fields recursively.

Production scanning finds no `sorry`, `sorryAx`, `admit`, custom `axiom`, `unsafe`,
or `native_decide`. All production modules are reachable from the root, and none
imports scratch or reconnaissance code. All **27 original proposition definitions**
retain their normalized hashes in [`SourceAudit.json`](../logs/SourceAudit.json).
All **80 production Lean files**, including all 39 Statement definitions,
match the audited source byte for byte. [ArtifactSourceAudit.md](ArtifactSourceAudit.md)
records the export comparison and [ProductionSources.sha256](ProductionSources.sha256)
allows reviewers to check snapshot integrity. [ModelFreezeAudit.json](../logs/ModelFreezeAudit.json)
records the model-definition axiom check and definitional quantifier expansion.
Neither hashes nor scripts establish mathematical truth; Lean checks proof terms.
The manuscript correspondence remains the separately documented mathematical audit.

## Dependencies and verified scope

```mermaid
flowchart TD
  B["Shared foundations and unchanged model"] --> S["Sufficiency"]
  B --> N["Necessity"]
  S --> F["Exact frontier"]
  N --> F
  F --> E["Set equality"]
  A["Pure Appendix A sequence construction"] --> C["No-smallest-profile"]
  F --> C
```

The source audit checks necessity has no sufficiency-module dependency, and the
pure sequence construction has no probability, sufficiency, necessity, frontier,
or achievability dependency. Machine-readable main-result closures are recorded
in [SourceAudit.json](../logs/SourceAudit.json).

The verified scope is the targeted mathematical results of this synchronized
manuscript, including frontier and no-smallest-profile, under the audited
Definition 2.1 correspondence. Narrative prose, literature comparisons, and the
illustrative iterated-log examples are not claimed verified. “Type-checked
specification” and “proved theorem” were distinguished throughout: every target
now has an actual proof term, not merely a well-formed proposition.
