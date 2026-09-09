# Definition 2.1 correspondence audit — G3 resolved

This audit concerns the synchronized submitted manuscript. All production Lean files
are preserved in this export; see [ArtifactSourceAudit.md](ArtifactSourceAudit.md).

**Result:** G3 is resolved for the synchronized causality revision. The field
table and written derivations below discharge the representation obligations;
causal query measurability is now explicitly assumed at Section 2 in the submitted manuscript.
The diagnostic is retained as historical justification, not an unresolved gap.
No Lean model definition or proved-half dependency was changed.

The revised manuscript quantifies over every $t\ge0$ and every $\mathcal F_t$-measurable
query $x_t$, and requires the evaluated response $G(x_t,\xi_t)$ to be
$\mathcal F_{t+1}$-measurable. A random query is precisely a function $q : \Omega\to E$;
the response is the function $\omega\mapsto G(q(\omega),\xi_t(\omega))$.
Substituting these expressions gives exactly
`∀ t (q : Ω → E), Measurable[F t] q → Measurable[F (t+1)] (fun ω => G (q ω) (ξ t ω))`.
Conversely applying that predicate to each such $t,q$ gives the source sentence.
This is the type of `ProblemInstance.query_measurable`, with no extra binder or
premise: neither direction uses joint measurability, topology on the sample/seed
spaces, identical seed laws, or independence of evaluated noise.

## Field-by-field audit

The table refers to Definition 2.1 and the SGD recursion in the submitted manuscript.
“Written derivation” means a mathematical audit argument below, not a new
kernel-checked model-conversion theorem. No bidirectional conversion is claimed.

| Manuscript field | Lean field(s) | Status | Justification |
|---|---|---|---|
| $L,R,\sigma>0$ | parameters of `ProblemInstance`; positivity in the theorem binders | Exact in theorem context | A structure may be formed for other parameters, but the proved statements only assert the positive context. |
| $\mathfrak H=\{\mathbb R^d:d\in\mathbb N_+\}\cup\{\ell_2\}$ 13–15 | `E`, `normed`, `innerProduct`, `ambient` | Exact up to real linear isometry; written derivation | `AmbientAllowed` is precisely a disjunction of these isometries. Positive dimension excludes the zero space. The proof of invariance is below. |
| Real Hilbert geometry | `complete`, `measurableE`, `borelE` | Explicit Hilbert/random-vector convention | Completeness is part of “Hilbert”. The measurable structure is exactly Borel, not a stronger completion. Separability is derived by `ambient_secondCountable`, not an extra field. |
| Convex Fréchet differentiable $L$-smooth $f$ | `objective.f`, `.convex`, `.differentiable`, `.smooth` | Exact | `ConvexOn ℝ Set.univ`, Fréchet `Differentiable ℝ`, and the $L$-Lipschitz gradient inequality. No strong convexity or PL assumption. |
| Nonempty minimizers, chosen $x^*$ | `xstar`, `minimizes` | Exact | The chosen-minimizer clause explicitly says “Fix $x^*\in X^*$ such that $\|x_0-x^*\|\le R$”; this is not inferred solely from an unattained distance infimum. |
| Deterministic $x_0$ | `x0`, `initial_distance` | Exact | `x0 : E` has no sample argument and the printed chosen-minimizer distance is the actual field. |
| Underlying probability space | `Ω`, `measurableΩ`, `μ`, `probability` | Explicit well-formedness | Arbitrary measurable space and probability measure. No topology, countable generation, completion, or `StandardBorelSpace Ω` is present. |
| Random seeds $\xi_t$ | `Seed`, `measurableSeed`, `ξ`, `seed_measurable` | Explicit random-variable convention | One arbitrary measurable seed space and measurable maps into it. Their laws need not be identical. A common seed space is consistent with the single printed map $G(x,\xi)$. |
| Independence | `seed_independent : iIndepFun ξ μ` | Exact | Joint independence of generated seed sigma-algebras. Neither identical distribution nor independence of the evaluated noise occurs in this field. |
| $\mathcal F_t=\sigma(\xi_0,\ldots,\xi_{t-1})$ | `F`, `pre_query` | Exact | Equality to the supremum of the `Fin t` seed comaps; `Fin 0` yields the trivial sigma-algebra. No completed/enlarged history is substituted. |
| Oracle at every $\mathcal F_t$-measurable query | `G`, `query_measurable` | Exact explicit manuscript assumption | The substitution and converse above establish the same predicate. There is no joint-measurability field. |
| Conditional mean | `noise`, `ConditionalNoise` first and third clauses | Explicit finite Bochner expectation | `Integrable Z μ` and almost-everywhere equality of `μ[Z\|F]` to zero. No totalized nonintegrable conditional expectation is admitted. |
| Conditional exponential moment | `ConditionalNoise` second and fourth clauses | Derived finiteness / explicit finite-expectation convention | Extended conditional expectation bounded by $\mathrm e$ gives finite unconditional expectation by the tower identity; details below. The finite conditional and extended interpretations then agree a.e. |
| Every time and every admissible query | `query_measurable`, `noise` universal binders | Exact | These are not assumptions only at deterministic query points or along one selected schedule. |
| Actual raw trajectory | `sgd`, `gap`, `oracleNoise` | Kernel-proved bridge within the Lean model | `sgd_adapted`, `oracleNoise_conditional`, and `oracleNoise_measurable` apply the query-wise assumptions inductively. |

## Ambient transport: explicit written invariance proof

Let $U:E\to E'$ be a surjective real linear isometry. On the same probability
space and with the same seeds, set
$$f'(y)=f(U^{-1}y),\qquad G'(y,s)=U G(U^{-1}y,s),\qquad x'_0=Ux_0,\quad x'^*=Ux^*.$$
The inverse is also linear, continuous, and isometric, so both maps are Borel
measurable. For $0\le a\le1$, linearity of $U^{-1}$ and convexity of $f$ give
$f'(ay+(1-a)z)\le a f'(y)+(1-a)f'(z)$. The Fréchet chain rule gives
$Df'(y)[v]=Df(U^{-1}y)[U^{-1}v]$.
The defining inner-product identity for the gradient, and preservation of inner
products by a real linear isometry, identify the unique gradient as
$\nabla f'(y)=U\nabla f(U^{-1}y)$.
Consequently
$$\|\nabla f'(y)-\nabla f'(z)\|=\|\nabla f(U^{-1}y)-\nabla f(U^{-1}z)\|\le L\|y-z\|.$$
Minimization and the initial distance are preserved by surjectivity and
$\|Ux-Uz\|=\|x-z\|$. If $q'$ is a measurable query, $U^{-1}q'$ is a
measurable query in $E$. Assuming the query-wise causal field on the original
model, its response composed with $U$ is measurable in the same next sigma-algebra.
The transformed noise is exactly $Z'=UZ$, so its exponential norm-square is
unchanged and it is integrable precisely when $Z$ is.

For the conditional mean, a bounded linear map commutes with the Bochner
integral. For each $A\in\mathcal F_t$, therefore,
$\int_A U\mathbb E[Z\mid\mathcal F_t]=U\int_A Z=\int_A UZ$.
The left integrand is $\mathcal F_t$-measurable and integrable; uniqueness of
Bochner conditional expectation identifies it a.e. with
$\mathbb E[UZ\mid\mathcal F_t]$. Thus the zero conditional mean is preserved.
The scalar exponential conditional bound is literally the same random variable.

Induction in the exact SGD recursion yields $x'_t(\omega)=Ux_t(\omega)$ for
every $t,\omega$: apply $U$ to subtraction and scalar multiplication in the
update. Hence $f'(x'_n)-f'(x'^*)=f(x_n)-f(x^*)$ pointwise. Every all-time
boundary event is the same subset of the same sample space, so all probabilities,
boundary constants, schedules, and quantifier dependencies are unchanged.
Apply the same construction with $U^{-1}$ for the converse. These arguments
discharge representation by isometric copies at the mathematical audit level;
they are **not** an assertion that a Lean `ProblemInstance.transport` was implemented.

The ambient class includes the literal representatives by identity isometry.
Conversely `AmbientAllowed` supplies exactly the isometry needed above.
Hilbert completeness follows also by transport from the listed complete spaces.
`l2_secondCountable` and `ambient_secondCountable` already prove the separability
consequence inside Lean; thus no finite-dimensional assumption is hidden.

The declarations are polymorphic in `uE`, `uΩ`, `uSeed`. Each theorem is a family
of statements for arbitrary universe levels, not a demand that every sample space
fit a single fixed small universe. Ordinary set-based instances can be placed in
a chosen universe. Necessity's explicit `ULift` witnesses work at arbitrary levels.
No standard-Borel reduction or probability-space transport is used or needed.

## Integrability and conditional expectations

Put $Y=\exp(\|Z\|^2/\sigma^2)\ge0$. Interpret the manuscript's nonnegative
conditional expectation as an extended conditional expectation $K$. Its defining
integral identity, at the whole sample space, gives
$$\int Y\,d\mu=\int K\,d\mu\le\mathrm e\,\mu(\Omega)=\mathrm e<\infty.$$
This argument does not presume integrability of $Y$. It uses its nonnegative
integral and the a.e. bound on $K$. The audit lemma
`lintegral_finite_of_condLExp_bound` kernel-checks precisely this implication
using Mathlib's extended `condLExp` and `lintegral_condLExp`, with the explicit
sub-sigma-algebra premise. Probability measures and their trims are finite, so
no conditional-expectation default for a non-sigma-finite trim is available.
For a nonnegative measurable real $Y$, finiteness of this integral is exactly
ordinary integrability. Once integrable, the ordinary and extended conditional
expectations satisfy the same defining integrals on every $A\in\mathcal F_t$;
uniqueness proves their agreement a.e. The extra `Integrable Y μ` field therefore
makes explicit a consequence of the intended nonnegative bound.

For $r=\|Z\|/\sigma\ge0$, $r\le1+r^2\le\exp(r^2)$, so
$\|Z\|\le\sigma\exp(\|Z\|^2/\sigma^2)$. Strong measurability of the noise
and integrability of the exponential imply Bochner integrability of $Z$ by
domination. `integrable_of_exp_norm_sq` proves this implication in Lean.
In the Hilbert class at issue, Borel-measurable vectors are strongly measurable
because the ambient space is separable. Thus the first integrability field is
also derived from the moment plus random-vector measurability.

Conversely `ConditionalNoise` explicitly stores both integrability proofs, the
a.e. zero mean, and the a.e. finite scalar conditional bound. Ordinary expectation
is therefore meaningful. Neither a null exceptional set nor Mathlib's totalized
nonintegrable branch makes the premise vacuous. No stronger tail law is imposed.

## Historical diagnostic: why the causal clarification was needed

The pre-revision Definition 2.1 specified independent seeds, their pre-query
filtration, responses at every measurable query, and the two conditional moments.
It did not explicitly say that the response is measurable in
$\sigma(\xi_0,\ldots,\xi_t)$ or impose joint measurability of $G$.
Calling the output a random variable ensures ambient measurability, but does not
by itself prove measurability in this smaller sigma-algebra for arbitrary measurable
seed spaces. Set-theoretic dependence on the seeds is insufficient.

Here is the exact diagnostic formalized in [Audit/OracleMeasurability.lean](../TimeUniformSGD/Audit/OracleMeasurability.lean):

* Take $\Omega=\mathbb R$ with its Borel sigma-algebra and
  $\mu=N(0,1/4)$, and the seed set $S=\mathbb R$ with the **trivial** sigma-algebra.
* Set $\xi_t(\omega)=\omega$ for every $t$. Each seed is measurable into $S$.
  Their generated sigma-algebras are all trivial, so the family is jointly
  independent in the precise measure-theoretic sense. `seeds_independent` proves it.
* Let $f=0$ on the one-dimensional Euclidean Hilbert space, $x_0=x^*=0$, and
  $L=R=\sigma=1$. Set $G(x,s)=s$. This objective and initial point satisfy the
  geometric conditions. For **every** query $q$, the evaluation is $\omega$,
  an ambient-measurable integrable real variable, regardless of $q$.
* Every $\mathcal F_t$ is trivial. The conditional mean is $0$, and the exponential
  moment is $\mathbb E\exp(\omega^2)=\sqrt2\le\mathrm e$.
  `evaluation_conditionalNoise` proves the exact existing `ConditionalNoise`
  predicate, including both integrability clauses, for every time and every query.
* The evaluation $\omega\mapsto\omega$ is nonconstant, hence not measurable
  from the trivial sigma-algebra to Borel reals. The theorem
  `evaluation_not_past_measurable` proves failure of the exact next-history
  measurability requirement, for every time and every query.

The object is deliberately **not** a `ProblemInstance`, and these lemmas are not
a counterexample to a proved Lean theorem or a disproof of the intended paper.
They show that the *weak literal interpretation* of the displayed assumptions
does not entail the formalization's measurability field. In ordinary usage,
“fresh random seed” and “stochastic oracle” may well already intend measurable
use of the available seed information; that interpretation must be made explicit
in a faithful correspondence certificate, rather than silently assumed.

The issue is used in the manuscript itself at
Appendix B.1 in the submitted manuscript, which states that
`Z^t is \mathcal{G}_t-measurable` before applying the terminal inequality.
This is a proof-level use of the needed property, not a derivation from the two
conditional moments.

The clarification now explicitly adopted in Definition 2.1 is:

> For every $t$ and every $\mathcal F_t$-measurable query $x_t$, the response
> $G(x_t,\xi_t)$ is $\mathcal F_{t+1}$-measurable.

This is exactly `query_measurable`. It requires neither joint measurability of
$G$, standard-Borel seed/sample spaces, identical seed laws, nor independent
state-dependent noise. The synchronized submitted manuscript explicitly contains this condition. The diagnostic fails the new explicit premise
and is therefore excluded by both the revised manuscript and the unchanged Lean model.
Simply enlarging $\mathcal F_t$ is not a repair: conditional moments given a
smaller sigma-algebra need not persist after enlargement.

## Shared interface and achievable quantifiers

[../reconnaissance/ModelQuantifierAudit.lean](../reconnaissance/ModelQuantifierAudit.lean) prints both proved signatures,
their proposition definitions, every field of `ProblemInstance`, and the
coverage/event predicates. It also prints `AchievableExpanded`, which expands
all operational quantifier, admissibility, coverage, event, gap, and cap predicates;
`achievable_expansion := Iff.rfl` checks that this is definitionally the same
proposition. Ordinary Mathlib operations, the SGD recursion, and the separately
printed `ProblemInstance` structure remain named. Output is saved in
[../logs/ModelQuantifierAudit.log](../logs/ModelQuantifierAudit.log).
This is a generated inspection log, not a second proof of semantic equivalence.

The exact operational shape is
$$h\in\mathcal H_0\ \wedge\ \forall L,R,\sigma>0\ \exists\eta:\mathbb N\to\mathbb R,
\ (\forall t,\eta_t\ge0)\ \wedge\ \forall\alpha\in(0,1)\ \exists C\in\mathbb R\ \forall P,
\quad 1-\alpha\le\mu_P\{\omega:\forall n\in\mathbb N_+,\ \Delta_n^P(\omega)\le C\min(1,h(n)/\sqrt n)\}.$$
The source match is Section 2 in the submitted manuscript. The schedule precedes confidence,
the instance, and time; $C$ precedes the instance and time; probability surrounds
one event containing all positive times. The cap is definitionally `min 1` of
the exact rate envelope. ENNReal `ofReal (1-α)` is the same real lower bound
when $0<\alpha<1$. The infimum formulation is equivalent to a universal lower
bound: $c\le\inf S$ iff every member of $S$ is at least $c$ (probabilities lie in
the complete ordered interval $[0,1]$). No pathwise or fixed-time reinterpretation occurs.

Sufficiency's constructive witness is `dyadicSchedule h L R σ`; it has no
confidence or instance parameter. Necessity universally quantifies a schedule
*after* fixing confidence and needs only nonnegativity, whole-class coverage,
and an eventual positive-constant uncapped envelope. Both statements use exactly
the same `ProblemInstance`, `UniformCoverage`, and `uniformEvent`, at the same
arbitrary universes. The positive-boundary/capped-envelope logical conversion is
available in [Audit/BoundaryConventions.lean](../TimeUniformSGD/Audit/BoundaryConventions.lean); G9 does not obstruct their meeting.

**Gate:** G3 is resolved. All table rows are exact source assumptions, explicit
well-formedness conventions, kernel-proved consequences, or the documented
mathematical transport/integrability derivations above. No artificial duplicate
model assumes an unproved equivalence. The proved frontier uses this frozen interface; its proof status is recorded in
the final certificate.
