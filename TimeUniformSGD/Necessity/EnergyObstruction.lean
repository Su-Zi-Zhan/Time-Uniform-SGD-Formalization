import TimeUniformSGD.Necessity.LinearGaussian
import TimeUniformSGD.Necessity.NormalQuantile
import TimeUniformSGD.Necessity.Obstructions

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem energyObstruction_proved : EnergyObstructionStatement.{uE,uΩ,uSeed} := by
  intro h L R σ α η b B n₀ hh n hmass
  obtain ⟨hL,hR,hσ,hα,hα1,hh,hη,hb,hB,henv⟩ := hh
  have hS : 0 < stepMass η n := (one_div_pos.mpr hL).trans_le hmass
  let lam := 1 / (2 * stepMass η n)
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hls : lam * stepMass η n = 1/2 := by dsimp only [lam]; field_simp
  have hlamL : lam ≤ L := by
    have hi := one_div_le_one_div_of_le (one_div_pos.mpr hL) hmass
    simp only [one_div_one_div] at hi
    dsimp only [lam]
    have hs : 0 ≤ 1 / stepMass η n := (one_div_pos.mpr hS).le
    calc
      _ = (1 / stepMass η n) / 2 := by ring
      _ ≤ L := by linarith
  let v : ℝ≥0 := NNReal.mk (σ^2/4) (by positivity)
  have hv : 0 < v := by change 0 < σ^2/4; positivity
  have hvar : (v : ℝ) ≤ gaussianVarianceFactor * σ^2 := by
    change σ^2/4 ≤ gaussianVarianceFactor*σ^2
    nlinarith only [mul_le_mul_of_nonneg_right gaussianVarianceFactor_quarter (sq_nonneg σ)]
  have hcover := validBoundary_gaussian_quadratic hL hσ hv hvar hlam hlamL
    (show |(0:ℝ)| ≤ R by simpa using hR.le) η hη b hb n hls.le
  let V := quadraticNoiseVariance η lam v n
  have hvl : σ^2 * stepEnergy η n / 16 ≤ (V : ℝ) := by
    have ht := quadraticNoiseVariance_lower hlam η hη v n hls.le
    change (σ^2/4) * stepEnergy η n / 4 ≤ (V : ℝ) at ht
    linarith only [ht]
  by_cases hQ : stepEnergy η n = 0
  · simp only [hQ, zero_div, mul_zero]
    exact (hb.1 n).le
  have hQpos : 0 < stepEnergy η n := lt_of_le_of_ne (stepEnergy_nonneg η n) (Ne.symm hQ)
  have hV : 0 < V := by
    change (0:ℝ) < (V:ℝ)
    exact (show 0 < σ^2 * stepEnergy η n /16 by positivity).trans_le hvl
  have hlaw := quadraticIterate_gaussian_law.{uΩ} η lam v n
  have hp : ENNReal.ofReal (1-α) ≤ (gaussianReal 0 V) {x | lam/2*x^2 ≤ b n} := by
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
      (measurableSet_le (by fun_prop) measurable_const)]
    exact hcover
  have hq := gaussian_quadratic_quantile_bound hα hα1 hlam (hb.1 n).le hV hp
  calc
    _ = ((normalQuantile α)^2 * lam/2) * (σ^2 * stepEnergy η n/16) := by
      dsimp only [lam]
      ring
    _ ≤ ((normalQuantile α)^2 * lam/2) * (V:ℝ) :=
      mul_le_mul_of_nonneg_left hvl (by positivity)
    _ ≤ b n := by nlinarith only [hq]

end TimeUniformSGD
