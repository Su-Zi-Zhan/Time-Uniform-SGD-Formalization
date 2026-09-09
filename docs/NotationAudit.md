# G9 — resolved notation and contextual hypotheses

This audit resolves G9 for the targeted statements of the synchronized submitted
manuscript. Section and appendix references below are manuscript references.
G3 is resolved separately in [ModelCorrespondenceAudit.md](ModelCorrespondenceAudit.md).

## Positive reals and boundary codomain

Definition 2.2 in the submitted manuscript says exactly
`b_{\alpha,\eta}:\mathbb{N}_+\to\mathbb{R}_+`. There is no global explicit definition
of the symbol $\mathbb R_+$ in the source. The only other active occurrence is
Appendix B.1 in the submitted manuscript:
`D: \mathcal{H} \times \mathcal{H} \to \mathbb{R}_{+} \cup \{ 0 \}`,
with $D(a,b)=\|a-b\|^2/2$. This supports the strict-positive reading; the redundant
union alone would not logically exclude an author using the nonnegative convention.

Lean chooses `Boundary := ℕ+ → ℝ` and `PositiveBoundary b := ∀ n, 0 < b n`.
Thus `ValidBoundary` explicitly uses the strict-positive convention. The represented
codomain is equivalent to a function into the positive-real subtype by forgetting
or attaching the proof; no boundary value changes.

For completeness, the alternate nonnegative convention has the same rate-order
consequences, although it does not give the identical set of boundary functions.
Given $b\ge0$ with uniform coverage and $b(n)\le B h(n)/\sqrt n$ eventually, set
$b_\varepsilon(n)=b(n)+\varepsilon h(n)/\sqrt n$ for $\varepsilon>0$.
Then $b_\varepsilon>0$, its success event contains the old event, and its eventual
envelope constant is $B+\varepsilon$. These implications are kernel-proved in
`positive_boundary_padding` and `uniformCoverage_mono`.
Conversely every strictly positive boundary is nonnegative. This is sufficient
to make the strict/nonnegative notation harmless for the frontier's rate criterion;
it is not an assertion that every zero-valued boundary is strictly positive.

Definition 2.3 asks for `a constant C_{h,\alpha,L,R,\sigma} < \infty`,
without a separate sign requirement. `Achievable` accordingly quantifies over a
finite Lean real, unrestricted in sign. `positive_capped_constant` proves that
any such witness can be increased to $\max(C,1)>0$, preserving the exact cap and
uniform coverage and giving a strictly positive valid boundary.

All other signs in Section 2 are explicit: $L,R,\sigma>0$, $\eta_t\ge0$,
profiles valued in $(0,\infty)$, and $0<\alpha<1$.
They are encoded with the same inequalities.

## Positive-integer profiles and Appendix A's real extension

Section 2 in the submitted manuscript states
`h: \mathbb{N}_+ \to (0, \infty)` with eventual nondecrease and $h=o(\sqrt n)$.
`RateProfile := ℕ+ → ℝ`, with `AdmissibleProfile`, is exactly this domain and these
three properties. Eventual monotonicity compares any two positive integers past
one fixed positive-integer threshold, as in the paper's profile-class definition.

Appendix A in the submitted manuscript says
`g: [1, \infty) \to (0, \infty)` and
`g(n) := g_{\max \{ 1, \lfloor \log_2 n \rfloor \}}`.
This formula defines a real step-function extension, but the comparison $g(n)/h(n)$
in its displayed definition must be restricted to integer $n$: $h$ was only defined on integers.
The restriction has exactly the required domain; at every integer $j\ge1$ its
dyadic sample is $g(2^j)=g_j$. At $n=1$ it is $g_1>0$. Restricting a positive
nondecreasing step function to positive integers preserves both properties.
For integer $n\ge2$ and $j=\lfloor\log_2 n\rfloor$, $2^j\le n<2^{j+1}$;
eventual monotonicity of $h$ gives $0\le g(n)/h(n)\le g_j/h_j$.
Thus the printed proof is an integer-time proof, using an optional real extension
of $g$. The real-domain notation is harmless; no theorem about a real-domain $h$
is claimed. The complete sequence construction is proved separately; see [AppendixAAudit.md](AppendixAAudit.md).

Appendix A says `\{c_k\}_{k \geq 1}` immediately before defining $c_j$ by
blocks in its displayed definition. The subscript $k$ there is a dummy sequence index; $k$ in
the displayed cases is the block number. There is only one sequence $c$.

## Positive terminal tails and the master inequality

Appendix B.1 in the submitted manuscript has
`0 < \eta_t \leq 1/(2L)`. The setup requires `a_t > 0` and a
`positive, nondecreasing` parameter sequence with `0 < v_0 = v_1` and $v_T=1$.
The setup defines `b_t = a_t/v_t` and `W_t = \sum_{k=t}^{T} b_k`.
Consequently $b_t>0$, every tail $W_t>0$, and $C=a_T>0$ in this setup.
The `nonincreasing, nonnegative weight sequence` is introduced *inside*
this setup with $b_t=w_t\eta_t$. It does not discard the preceding positivity
and normalization conditions, nor authorize division by a zero tail.

Lean's `deterministic_master_inequality` uses explicit positive $v$, positive small
steps, nonnegative $w$, initial normalization, cancellation, and final normalization.
It does not define $v=C/W$ by totalized division, nor assert that arbitrary
nonnegative weights determine such $v$. Every contextual manuscript choice
satisfies these hypotheses by the displayed terminal identities in Appendix B.1.
The Lean theorem even permits some zero weights when its explicit identities hold.
Antitone weights make the retained signed potential nonpositive via
`weighted_distance_potential_nonpos`.

For the actual terminal application, the displayed terminal identities choose
$w_t=T-t+1$, $\eta_t=\gamma>0$, $W_t=\gamma w_t(w_t+1)/2$ and
$v_t=2/(w_t(w_t+1))$. On $1\le t\le T$, $w_t\ge1$, so $W_t>0$.
`terminalPrevV_pos`, `terminal_normalization_exact`, `terminal_cancellation_exact`,
and `terminal_last_exact` prove the needed instantiated properties.
The new `terminal_tail_positive` also proves the general finite-tail positivity
consequence from nonnegative summands and a positive last summand.
There is no outstanding division-by-zero convention in the implemented master chain.

## Endpoints and the former odd-index suspicion

Raw SGD starts at $x_0$; the event in `uniformEvent` ranges over `ℕ+`, so its
first constrained iterate is $x_1$, exactly as Section 2 in the submitted manuscript says.
`stepMass η n` and `stepEnergy η n` sum $t=0,\ldots,n-1$.
The displayed main series starts at $j=1$ (Section 2 in the submitted manuscript);
`dyadicIndex j = 2^(j+1)` reindexes it by naturals starting at zero, whereas
`dyadicTime j = 2^j` uses the actual epoch index, including epoch zero.
Epoch step sums use $[2^j,2^{j+1})$; amplification uses $j=m+1,\ldots,J-1$,
with the empty first sum at $J=m+1$. These are the existing proved conventions.
Finite-prefix and confidence endpoints are not silently added to the event.

The aggregate late-sum bound at
Appendix C in the submitted manuscript is **not false**
for odd indices. The earlier objection applied only to the proposed termwise
inequality $1/i\le2/j$ at $i=\lfloor j/2\rfloor$.
Here is a direct mathematical verification of the printed aggregate for $j\ge4$.
Put $q=2^{-1/2}\le3/4$. Then
$$\sum_{i=\lfloor j/2\rfloor}^{j-1}\frac{q^{j-i}}i\le\frac{2}{j-1}\sum_{k\ge1}q^k=\frac{2q}{(j-1)(1-q)}\le\frac{2}{j(1-q)},$$
because $qj\le j-1$ for $j\ge4$. The printed aggregate therefore needs no
correction. This paragraph is a written check, not an additional Lean theorem;
the audited necessity proof uses `geometric_harmonic_barrier` instead.

**Disposition:** G9 is closed for the targeted integer-time statements with the
explicit strict boundary convention and the contextual terminal identities above.
No mathematical profile-construction or model-equivalence proof is concealed by this closure.
