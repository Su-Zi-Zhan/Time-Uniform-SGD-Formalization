# Formalization gaps

All G1–G10 are resolved. G3 is resolved by the synchronized causal clarification
and the full [ModelCorrespondenceAudit.md](ModelCorrespondenceAudit.md); G9 is resolved in [NotationAudit.md](NotationAudit.md). Both frozen sufficiency statements
and the frozen necessity statement have compiled proofs. G8 is resolved for the unchanged necessity
target by a valid bound on the full geometric recurrence. G3/G9 are not extra hypotheses of these
proved Lean statements; formal-model equivalence remains a separate audit. The final-stage audit
identified the exact G3 causal-measurability implication, now an explicit manuscript assumption.

## G1 — Resolved: general conditional MGF infrastructure

Category: **resolved by a direct conditional-expectation proof**.

- Manuscript claim: B.2 `eq:conditional-directional-mgf`, used by B.1 and the global radius, on the unrestricted probability space of Definition 2.1.
- Target Lean goal: under the manuscript noise assumptions and predictable `u`, for fixed `λ : ℝ`, `∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (λ * inner ℝ (Z ω) (u ω)) | F]) ω ≤ Real.exp (2 * σ^2 * λ^2 * ‖u ω‖^2)`. For unbounded `u`, this expression needs localization/extended interpretation as described in G2.
- Existing results: `ProbabilityTheory.HasCondSubgaussianMGF`, `.ae_condExp_le`, `measure_sum_ge_le_of_hasCondSubgaussianMGF` (Mathlib v4.31.0).
- Insufficiency: the conditional kernel API assumes `StandardBorelSpace Ω`; the paper does not. Its parameter is a deterministic nonnegative real, whereas the compensated expression in the paper has predictable random variance.
- Resolution: `compensated_directional_integrable` and `conditional_directional_mgf_scaled` prove the exact compensated inequality directly. The proof damps the predictable linear and exponential-remainder coefficients, making them bounded before applying Mathlib's ordinary conditional pull-out identities. This handles an arbitrary strongly measurable predictable vector without localization or a global bound.
- Supporting declarations: [ExponentialBounds.lean](../TimeUniformSGD/Probability/ExponentialBounds.lean) contains `compensated_exp_remainder`, `damped_direction_bound`, and `compensated_coefficient_bound`; [AdaptedProcess.lean](../TimeUniformSGD/Probability/AdaptedProcess.lean) supplies `oracleNoise_directional_mgf` with the exact pre-query filtration.
- Mathlib use: ordinary Bochner conditional expectation and pull-out theorems are reused. The `HasCondSubgaussianMGF` conditional-kernel API is not used.
- Assumptions: no `StandardBorelSpace Ω`, finite-dimensionality, scalarization, independence, bounded noise, bounded stochastic gradients, or bounded predictable direction was added. Integrability is proved before every conditional expectation identity.

## G2 — Resolved: arbitrary comparator and conditional expectations

Category: **resolved by normalized exponential integrability, with reusable localization infrastructure**.

- Manuscript claim: `thm:additive-conditional-restart` for every a.s. finite `F_m`-measurable comparator, conditionally on `F_m`.
- Resolution: `compensated_directional_integrable` proves integrability of the compensated exponential for every finite-valued strongly measurable predictable Hilbert vector. `integrable_mul_of_condExp_le_one` then uses bounded truncations and monotone convergence to multiply by an arbitrary nonnegative past-measurable supermartingale value without assuming that value bounded. Consequently `inner_product_martingale_conditional`, `terminal_inequality_conditional`, and `restart_proved` accept the original arbitrary measurable comparator directly.
- Localization infrastructure: `normLocalization_measurable`, `normLocalization_mono`, `normLocalization_exhausts`, `localizedObject_stronglyMeasurable`, `localizedObject_bound`, `conditional_event_eq_on`, and `conditional_event_bound_of_localizations` provide the requested bounded-localization/exhaustion/conditional-indicator transfer method. The final restart proof uses the stronger direct normalized argument, so it does not need to impose or retain a localization bound.
- Conditional expectations: every exponential input and every product to which a conditional-expectation identity is applied has a preceding `Integrable` proof. Event indicators are integrable by measurability and the probability-measure hypothesis. Lean's totalized nonintegrable default is never used as an estimate.
- Mathlib use: ordinary conditional expectation, monotone convergence, stopped processes, and filtration APIs are reused. No regular conditional probability or standard-Borel conditional kernel is used.
- Assumptions: no comparator boundedness or integrability, `StandardBorelSpace Ω`, finite-dimensionality, scalarization, independence, bounded noise, or stronger moment assumption was added.

## G3 — Probability-space, oracle, and integrability representation

Category: **resolved by the explicit revised assumption, mathematical audit, and compiled supporting lemmas**.

- Manuscript claim: Definition 2.1's entire class, independent seeds, oracle for every measurable query, ordinary conditional mean and nonnegative conditional exponential expectation.
- Target Lean goal (representation-equivalence obligation, not compiler output): every manuscript instance yields the proposed `ProblemInstance L R σ`, and its SGD trajectory law is preserved; conversely no extra noise law is admitted by totalized conditional expectations.
- Existing results: `MeasurableSpace.comap`, `iIndepFun`, `Filtration`, `Integrable`, `condExp`, `lp`, `EuclideanSpace`.
- Insufficiency: type-checking a structure cannot prove that explicit integrability/measurability fields are just the manuscript's implicit random-variable conventions. Quantifying only over sample spaces in one universe also needs a scope statement or transport argument. Joint measurability of `G` is not printed and is stronger than query-wise measurability.
- Completed audit: [ModelCorrespondenceAudit.md](ModelCorrespondenceAudit.md) supplies the full field table, a written isometric-transport proof, universe scope, exact initial optimizer interpretation, and the integrability argument. `lintegral_finite_of_condLExp_bound` proves finiteness from the extended bound; `integrable_of_exp_norm_sq` proves noise integrability by domination. `sgd_adapted` is the existing kernel-checked bridge within the Lean model.
- Historical blocker: conditional moments alone do not imply causal response measurability. Revised Section 2 in the submitted manuscript explicitly requires this for every time and every pre-query measurable query, exactly matching `ProblemInstance.query_measurable`. No joint-measurability requirement is present in Lean.
- Compiled diagnostic: [Audit/OracleMeasurability.lean](../TimeUniformSGD/Audit/OracleMeasurability.lean) uses Gaussian sample space and indiscrete seed sigma-algebra. `seeds_independent`, `evaluation_measurable`, and `evaluation_conditionalNoise` hold, while `evaluation_not_past_measurable` proves failure of the causal field. This is not a `ProblemInstance` or a counterexample to its proved theorems.
- Source resolution: the synchronized submitted manuscript explicitly includes the exact sentence. [ModelCorrespondenceAudit.md](ModelCorrespondenceAudit.md) proves the two-way predicate correspondence by expanding queries and evaluated responses.
- Disposition: **G3 resolved**. The diagnostic is explanatory history and violates the revised source assumption. Both directions retain the exact frozen Lean model; all other representation obligations have the written or kernel-checked justifications listed in the model audit.

## G8 — Resolved for the frozen target: geometric recurrence estimate

Category: **resolved by a corrected bound sufficient for the unchanged existential theorem**.

- Manuscript claim: Appendix C splits at `floor(j/2)` and bounds the late sum by a geometric expression with factor `2/j`. A naive termwise proof would use `1/i ≤ 2/j`, which is not valid at every included index.
- Target Lean goal of termwise argument: `(1:ℝ)/i ≤ 2/j` for `floor(j/2) ≤ i`; false for odd positive `j` at `i=floor(j/2)`.
- Compiled replacement: `geometric_harmonic_barrier` in [Necessity/StepUpper.lean](../TimeUniformSGD/Necessity/StepUpper.lean) bounds the full forced geometric recurrence, including its arbitrary initial value. From the epoch ceiling and eventual monotonicity it receives $\sqrt2 p_{j+1}\le p_j+C h_{j+1}/j$, with $C=C_bB/\sigma^2$.
- Choose a late $m\ge4$ and $D=\max\{20C,0,p_m m/h_m\}$. Induction gives $p_j\le D h_j/j$ for all $j\ge m$. The induction uses $D+C\le21D/20$ and $(21/20)(j+1)\le(4/3)j\le\sqrt2 j$, so it controls the entire recurrence without splitting at an odd midpoint.
- `stepUpperBound_proved` combines this estimate with the stochastic lower bound and takes $C_p=D\sigma^2/B$, $C_q=64C_p/z_\alpha^2$. Both frozen existential conclusions follow exactly; no global monotonicity, small-step, or energy premise is added.
- The manuscript is unchanged. The printed aggregate is valid for $j\ge4$, including odd $j$; [NotationAudit.md](NotationAudit.md) now supplies its written geometric-series verification. The earlier suspicion concerned only the false termwise proof, not that aggregate. The compiled replacement remains the dependency of necessity; the written aggregate verification is not mislabelled a new Lean theorem.

## G9 — Resolved: notation and terminal context

Category: **resolved by explicit conventions, theorem-level robustness, and contextual identities**.

- Manuscript claims: `ℝ_+` as boundary codomain; Appendix A defines `g:[1,∞)→(0,∞)` although the main profile domain is positive integers; terminal master inequality mentions nonnegative weights while its `W_t` divisions require positive tails.
- Target Lean goals: type and positivity predicates for `Boundary`; `g : ℕ+ → ℝ`; well-defined `v_t = C/W_t` under exact contextual hypotheses.
- Existing results: subtype domains and finite-tail positivity.
- Insufficiency: library conventions cannot decide manuscript notation. The used terminal weights are strictly positive, so that application is unambiguous; the most general printed master lemma needs hypotheses recovered from its setup.
- Resolution: [NotationAudit.md](NotationAudit.md) quotes every location and distinguishes the strict boundary convention from the alternate nonnegative reading. `positive_boundary_padding` proves identical eventual rate-order consequences; `positive_capped_constant` handles the sign-unrestricted finite constant in Definition 2.3. Appendix A's real step function is restricted to the printed positive-integer profile domain. Positive terminal tails follow from the earlier positive $a,v$ setup and, for the application, the explicit terminal weights. `terminal_tail_positive` supplies the finite-tail lemma. All endpoint conventions are documented.
- Mathematical assessment: closed for the targeted integer-time statements; the smaller-profile construction is proved separately, and G3 is resolved by the model correspondence audit.

Implementation note: `PositiveBoundary` retains strict positivity, with the alternate convention handled above. The implemented `deterministic_master_inequality` already permits nonnegative weights with explicit positive parameters, cancellation, and normalization. It does not claim arbitrary nonnegative weights define $v=C/W$ when a tail vanishes.

## Resolved source issues in the synchronized manuscript

These entries are a correction record, not active proof blockers. The source was re-read at each
location below. Earlier incorrect intermediate formulas are retired. Proofs of the corresponding
paper lemmas still have their separate status in TheoremCorrespondence.md.
References below identify the submitted manuscript; its source is not required by the artifact.

### G4 — Resolved: energy upper bound

Appendix C in the submitted manuscript now reads
$$\mathcal Q_j\le\frac{64B}{z_\alpha^2\sigma^2}h_jp_j
\le C_q\frac{B^2}{\sigma^4}\frac{h_j^2}{j}.$$
This follows algebraically from the step lower bound, then the mass upper bound. Only the latter
introduces $1/j$. The existing `StepUpperBoundStatement` already encodes the unchanged conclusion.

### G5 — Resolved: radius calibration

Appendix B.2 in the submitted manuscript now includes the square:
$$B_{\alpha/2}\le R^2\left(\sqrt{1+\tfrac92\ell_{\alpha/2}}+2\sqrt{\ell_{\alpha/2}}\right)^2
\le\tfrac{81}{4}R^2\log(4/\alpha).$$
The final constant and `radiusConstant` definition are unchanged. Calibration must use this squared
intermediate bound and monotonicity on nonnegative quantities.

### G6 — Resolved: tolerance convergence

Appendix C in the submitted manuscript consistently uses $\bar\varepsilon_j$ and gives
$$\bar\varepsilon_j=B\hat h_j/\sqrt{N_j}\le\sqrt2 B h_{j+1}/\sqrt{N_{j+1}}\to0.$$
The limit follows from $h=o(\sqrt n)$; no equality with the actual boundary is asserted or needed.
The unchanged conclusion is $16R^2\bar\varepsilon_j/L\le\beta_j^4\le64R^2\bar\varepsilon_j/L$
eventually. The local algebra uses $0\le\bar\varepsilon_j\le LR^2$.

### G7 — Resolved: Gaussian density factor

Appendix C in the submitted manuscript retains the Mills factor throughout:
$$\mathbb P(\mathcal C)\le\exp\left(-K\frac{\sqrt{\gamma_0j}}{1+\gamma_0j}
\frac{1}{\sqrt{2\pi}}\mathrm e^{-\gamma_0j/2}\right),$$
and after substitution,
$$\mathbb P(\mathcal C)\le\exp\left(-\frac{C_bB^{3/2}}{4\sqrt{2\pi}}
\frac{L^{1/2}}{R\sigma^2}\frac{\sqrt{\gamma_0}\hat h_j^{3/2}2^{j/8}}
{j^{1/2}(1+\gamma_0j)}\right)\to0.$$
The constant $C_b=800/(\vartheta\gamma_0)$ is unchanged. `normal_mills_lower`,
`gaussian_product_bound`, and `epochCeiling_proved` now prove this chain. The final limit uses a
weaker polynomial denominator after preserving the full Mills factor; its positive prefactor
and remaining exponential growth are proved explicitly.

### G10 — Resolved: three secondary proof steps

- Appendix B.1 in the submitted manuscript: $p=1/9$ minimizes
  $-\log p-8\log(1-p)$; its value is $\log9+8\log(9/8)\le4$.
- Section 4 in the submitted manuscript: $\kappa T_J/h_J^2\le\kappa C_qB^2\sigma^{-4}/J\le1$
  eventually. The constant occurs to the first power.
- Appendix C in the submitted manuscript: overshoot uses the explicit
  hypothesis $\max_{N_j\le t<N_{j+1}}\eta_t\le\tau_j/4$, giving
  $\tau_j\le H_j^{(k)}\le5\tau_j/4$. It is not inferred from vanishing steps for an arbitrary threshold.

## Synchronization disposition for G8 and G9

G8's manuscript formula is unchanged. The necessity proof now uses the compiled full-recurrence
majorant above, so the printed aggregate formula is no longer an unproved proof prerequisite.
G9 was re-read in preliminaries (boundary codomain), Appendix A (real extension of the smaller
profile), and Appendix B.1 (positive $a_t,v_t$, terminal normalization, nonnegative $w_t$).
The positive-tail context is now audited against the implemented master statement in
[NotationAudit.md](NotationAudit.md). G9 is closed; G3 is resolved in [ModelCorrespondenceAudit.md](ModelCorrespondenceAudit.md).
The final certificate records the actual final theorem status separately from this closed model audit.
