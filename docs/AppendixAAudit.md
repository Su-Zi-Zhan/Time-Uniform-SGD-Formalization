# Appendix A construction audit

The pure result is `TimeUniformSGD.SmallerProfile.exists_smaller_profile` in
[TimeUniformSGD/Profiles/SmallerProfile.lean](../TimeUniformSGD/Profiles/SmallerProfile.lean). It assumes exactly
`AdmissibleProfile h` and `DyadicSummable h`, and returns $g$ with
`AdmissibleProfile g`, `DyadicSummable g`, and `IsLittleO atTop g h`.
It has no probability, achievability, sufficiency, necessity, or frontier dependency.
[scripts/audit_sources.py](../scripts/audit_sources.py) checks that separation in its full module closure.

## Tail weights and thresholds

Write $H_j=h(2^{j+1})$, $a_j=H_j^{-2}$, with zero-based $j$ corresponding to the
paper's positive dyadic index $j+1$. The assumptions give $a_j>0$ and summability.
`exists_slow_weights` uses convergence of partial sums to choose tail cutoffs,
then `thresholds` enlarges them recursively to a strictly increasing $J_k$.
It proves the tail budget
$$\sum_{j\ge J_k}a_j\le\frac{2^{-k}}{(k+1)^2}.$$
The implementation writes this tail as total sum minus the finite prefix; both
are meaningful because `Summable a` is an explicit premise.

Define $c_j=1+\sum_{k\le j}\mathbf1_{J_k\le j}$.
Strict increase implies $J_k\ge k$, so the finite sum counts every threshold
crossed by time $j$. `blockWeight_before_first` proves $c_j=1$ before $J_0$;
`blockWeight_on_block` proves $c_j=k+2$ on $[J_k,J_{k+1})$.
`blockWeight_pos`, `blockWeight_monotone`, and `blockWeight_tendsto` prove positivity,
monotonicity, and divergence. This is the paper's stepwise increasing correction
with the redundant first threshold (where the level remains 1) omitted.
The zero-based tail budget above is an auxiliary summability allocation, not a
claimed literal equality to the paper's positive-index budget $2^{-k}k^{-2}$.
No frozen statement specifies the auxiliary thresholds or these budgets.

The finite identity `weighted_partial_sum` and `filtered_sum_le_tail` give
$$\sum_{j<M}c_ja_j=\sum_{j<M}a_j+\sum_{k<M}\sum_{\substack{j<M\\J_k\le j}}a_j\le\sum_{j\ge0}a_j+\sum_{k<M}2^{-k}\le\sum_{j\ge0}a_j+2.$$
Thus `Summable (fun j => c_j*a_j)` is proved from bounded nonnegative partial sums.
The finite rearrangement avoids any unproved interchange of divergent sums.

## Correction and running maximum

Set $r_j=H_j/\sqrt{c_j}$, and $g_j=\max_{0\le i\le j}r_i$.
`corrected_pos` uses $H_j,c_j>0$, so square-root denominators are nonzero.
`corrected_reciprocal_sq` proves $r_j^{-2}=c_jH_j^{-2}$.
`corrected_isLittleO` proves $r=o(H)$ directly from $c_j\to\infty$.

`runningMax` is the recursive finite maximum: initial value $r_0$, then
$\max(g_j,r_{j+1})$. Its upper-bound and monotonicity lemmas identify it with the
paper's finite-prefix maximum. It is positive and dominates $r_j$, hence
$g_j^{-2}\le r_j^{-2}$ and its reciprocal-square series is summable.

`tendsto_atTop_of_reciprocal_sq` derives $H_j\to\infty$ from positivity and the
original series; divergence is not an added assumption on the profile.
`runningMax_isLittleO` separates finitely many early terms from late terms:
the fixed early maximum is eventually at most $\varepsilon H_j$ by divergence;
late $r_i\le\varepsilon H_i\le\varepsilon H_j$ by the proved little-o bound and
the original **eventual**, not global, monotonicity. This proves exactly
$g_j=o(H_j)$, including any irregular finite prefix of $h$.

## Positive-integer extension

`dyadicSlot n = Nat.log 2 n - 1` uses truncated natural subtraction.
[FrontierAudit.lean](../reconnaissance/FrontierAudit.lean) checks that it equals
$\max(1,\lfloor\log_2 n\rfloor)-1$ and that the slot at $n=1$ is zero.
`extend g n = g (dyadicSlot n)` is precisely the integer restriction of Appendix A's
step function, with the sequence shifted to zero-based indices.

`dyadicSlot_dyadicIndex` proves the exact identity at $n=2^{j+1}$.
Thus the extended reciprocal-square series is the already-proved dyadic series,
without omission or duplication of a positive dyadic time.
`dyadicSlot_monotone` proves global monotonicity of the constructed extension,
which supplies the weaker eventual monotonicity required by `AdmissibleProfile`.
`dyadicSlot_tendsto` proves slots tend to infinity.

For $n\ge2$, `dyadicIndex_le_of_slot` proves the lower dyadic endpoint is at
most $n$. Past the original monotonicity threshold,
$H_{\mathrm{slot}(n)}\le h(n)$. Pulling the sequence little-o bound through the
slot map gives $g(n)=o(h(n))$ (`extension_isLittleO`). Composition with the
original $h=o(\sqrt n)$ yields $g=o(\sqrt n)$. No statement about real-time
trajectories or an unspecified real extension of $h$ is introduced.

## Final use of the frontier

Only [NoSmallestProfile.lean](../TimeUniformSGD/NoSmallestProfile.lean) uses `frontier_proved`: first to get summability
from achievability of $h$, then to obtain achievability of the independently
constructed $g$. `noSmallestProfile_proved` proves the exact frozen
`NoSmallestProfileStatement` with `IsLittleO`, not merely eventual domination.
The construction never mentions `Achievable` and makes no choice using it.

The pure properties, the six main theorem signatures, all axiom closures, and
the integer endpoint identities are inspected by [reconnaissance/FrontierAudit.lean](../reconnaissance/FrontierAudit.lean).
All production lemmas in this chain are also included in the generated complete
[ProofAudit.lean](../reconnaissance/ProofAudit.lean); [TargetAudit.lean](../reconnaissance/TargetAudit.lean) checks every frozen statement/proof pairing.
