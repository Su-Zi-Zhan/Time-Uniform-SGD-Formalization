import TimeUniformSGD.Necessity.EpochScales
import TimeUniformSGD.Necessity.GaussianProduct

namespace TimeUniformSGD
set_option autoImplicit false
open Filter

theorem sqrt_exp_half (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
  have he : Real.exp (x/2)^2 = Real.exp x := by rw [sq,← Real.exp_add]; congr 1; ring
  rw [← he,Real.sqrt_sq (Real.exp_pos _).le]

theorem dyadicQuarter_exp (j : ℕ) : dyadicQuarter j = Real.exp ((Real.log 2/4)*(j:ℝ)) := by
  have hn : (dyadicTime j:ℝ) = Real.exp ((j:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    simp [dyadicTime]
  unfold dyadicQuarter
  rw [hn,sqrt_exp_half,sqrt_exp_half]
  congr 1
  ring

theorem exp_linear_div_nat_pow_tendsto {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Tendsto (fun j : ℕ => Real.exp (c*(j:ℝ))/(j:ℝ)^n) atTop atTop := by
  have ht := (Real.tendsto_exp_div_pow_atTop n).comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).const_mul_atTop hc)
  have hm := ht.const_mul_atTop (pow_pos hc n)
  convert hm using 1
  ext j
  simp only [Function.comp_def,mul_pow]
  field_simp

theorem dyadicQuarter_div_tendsto : Tendsto (fun j => dyadicQuarter j/(j:ℝ)) atTop atTop := by
  have hc : 0 < Real.log 2/4 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  simpa only [dyadicQuarter_exp,pow_one] using exp_linear_div_nat_pow_tendsto hc 1

/-- The positive prefactor from Mills' bound is retained; only a final polynomial is enlarged. -/
theorem quarter_mills_tendsto :
    Tendsto (fun j : ℕ => dyadicQuarter j/(j:ℝ)*millsFactor (Real.sqrt ((Real.log 2/4)*(j:ℝ)))) atTop atTop := by
  let γ := Real.log 2/4
  have hγ : 0 < γ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let c := (1/Real.sqrt (2*Real.pi))/(1+γ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hexp : Tendsto (fun j : ℕ => c*(Real.exp ((Real.log 2/8)*(j:ℝ))/(j:ℝ)^2)) atTop atTop :=
    (exp_linear_div_nat_pow_tendsto (div_pos (Real.log_pos (by norm_num)) (by norm_num)) 2).const_mul_atTop hc
  apply tendsto_atTop_mono' _ _ hexp
  filter_upwards [eventually_ge_atTop (1:ℕ),
    ((tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).const_mul_atTop hγ).eventually
      (eventually_ge_atTop (1:ℝ))] with j hj hjγ
  have hjR : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjp : (0:ℝ) < j := by linarith
  have hgj : 0 ≤ γ*(j:ℝ) := by positivity
  have hx : 1 ≤ Real.sqrt (γ*(j:ℝ)) := by
    have hs := Real.sq_sqrt hgj
    have hp := Real.sqrt_nonneg (γ*(j:ℝ))
    nlinarith
  have hq := dyadicQuarter_pos j
  have hfac : (1/Real.sqrt (2*Real.pi))*Real.exp (-γ*(j:ℝ)/2)/(1+γ*(j:ℝ)) ≤
      millsFactor (Real.sqrt (γ*(j:ℝ))) := by
    unfold millsFactor
    rw [Real.sq_sqrt hgj]
    have he : -(γ*(j:ℝ))/2 = -γ*(j:ℝ)/2 := by ring
    rw [he]
    calc
      _ = (1/(1+γ*(j:ℝ)))*(1/Real.sqrt (2*Real.pi))*Real.exp (-γ*(j:ℝ)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx (by positivity)) (by positivity))
        (Real.exp_pos _).le
  have hden : (j:ℝ)*(1+γ*(j:ℝ)) ≤ (1+γ)*(j:ℝ)^2 := by nlinarith
  have halg : dyadicQuarter j/(j:ℝ)*
      ((1/Real.sqrt (2*Real.pi))*Real.exp (-γ*(j:ℝ)/2)/(1+γ*(j:ℝ))) =
      (1/Real.sqrt (2*Real.pi))*Real.exp ((Real.log 2/8)*(j:ℝ))/((j:ℝ)*(1+γ*(j:ℝ))) := by
    rw [dyadicQuarter_exp]
    have he : Real.exp ((Real.log 2/4)*(j:ℝ))*Real.exp (-γ*(j:ℝ)/2) =
        Real.exp ((Real.log 2/8)*(j:ℝ)) := by rw [← Real.exp_add]; congr 1; dsimp [γ]; ring
    field_simp
    <;> rw [← Real.exp_add]
    <;> congr 1
    <;> dsimp [γ]
    <;> ring
  change c*(Real.exp ((Real.log 2/8)*(j:ℝ))/(j:ℝ)^2) ≤ _
  calc
    _ = (1/Real.sqrt (2*Real.pi))*Real.exp ((Real.log 2/8)*(j:ℝ))/((1+γ)*(j:ℝ)^2) := by
      dsimp [c]
      field_simp
    _ ≤ (1/Real.sqrt (2*Real.pi))*Real.exp ((Real.log 2/8)*(j:ℝ))/((j:ℝ)*(1+γ*(j:ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := halg.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hfac (by positivity)

end TimeUniformSGD
