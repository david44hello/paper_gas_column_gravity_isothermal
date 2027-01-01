-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Surface
public import Column.WallIntegral
public import Column.Finite

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

def psi (E : ℝ) (v : V) : ℝ := uqPhi E (0,v)

@[fun_prop] theorem psi_meas (E : ℝ) : Measurable (psi E) :=
  (uqPhi_meas E).comp (measurable_const.prodMk measurable_id)

theorem psi_eq (E : ℝ) (v : V) :
    psi E v = uqA v + E*wallBias (v 0) := rfl

theorem psi_bounds {E : ℝ} (hE : 0 ≤ E) (v : V) :
    uqA v ≤ psi E v ∧ psi E v ≤ (1+E)*uqA v :=
  ⟨(uqPhi_range (z := (0,v)) hE ⟨le_rfl,zero_le_one⟩).1,
    (le_abs_self _).trans (uqPhi_bound (z := (0,v)) hE ⟨le_rfl,zero_le_one⟩)⟩

theorem psi_pos {E : ℝ} (hE : 0 ≤ E) (v : V) : 0 < psi E v :=
  (uq_pos v).trans_le (psi_bounds hE v).1

theorem bias_small {a : ℝ} (ha : 0 < a) : wallBias a < 1/2 := by
  rw [wallBias,← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [one_lt_exp_iff.mpr ha])

theorem bias_large {a : ℝ} (ha : 0 < a) : 1/2 ≤ wallBias (-a) := by
  rw [wallBias,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)])

theorem psi_reflect {E : ℝ} (hE : 0 ≤ E) (q : Ray) (hq : 0 < q.1) :
    psi E (plus q) ≤ psi E (minus q) ∧ 1+E/2 ≤ psi E (minus q) := by
  rw [psi_eq,psi_eq,plus_first,minus_first,
    show uqA (minus q) = uqA (plus q) by unfold uqA; rw [norm_eq]]
  constructor
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((bias_small hq).le.trans (bias_large hq)) hE)
  · linarith [uq_one (plus q),mul_le_mul_of_nonneg_left (bias_large hq) hE]

def wallGas (q : Ray) : ℝ := (1/(2*π))*exp (-‖plus q‖^2/(2*1))
def rate (q : Ray) := q.1 * wallGas q
def cost (q : Ray) := rate q * uqA (plus q)
def margin (q : Ray) := rate q * (1/2-wallBias q.1)

theorem rate_pos {q : Ray} (hq : 0 < q.1) : 0 < rate q := by
  unfold rate wallGas
  positivity

theorem rate_integral : (∫ q, rate q ∂rays) = 1 := by
  have h := wall_integral zero_lt_one (show 0 < 1/(2*π) by positivity)
  rw [incoming_flux (by fun_prop)] at h
  unfold rate wallGas
  simpa only [norm_eq,one_pow,mul_one,one_div,inv_mul_cancel₀
    (show 2*π ≠ 0 by positivity)] using h

theorem rate_integrable : Integrable rate rays := by
  by_contra h
  have hh := rate_integral
  rw [integral_undef h] at hh
  norm_num at hh

theorem cost_integrable : Integrable cost rays := by
  obtain ⟨C,hC,h⟩ := gaussian_weight (show 0 < 1/(2*π) by positivity)
    zero_lt_one (show 0 < (8:ℝ) by norm_num)
  refine ((ray_dom_int (by norm_num : (6:ℝ)<8)).const_mul C).mono' ?_ ?_
  · unfold cost rate wallGas uqA
    fun_prop
  filter_upwards [a_pos] with q hq
  have hu : wallGas q ≤ C * ang (plus q)^(-(8:ℝ)) := by
    have hh := h (‖plus q‖^2/2) (by positivity)
    rw [uq_ang,Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity : 0 ≤ 1+‖plus q‖^2),
      show (1:ℝ)/2 * -8 = -8/2 by norm_num]
    unfold wallGas
    rw [show 1+‖plus q‖^2 = 1+2*(‖plus q‖^2/2) by ring,
      show -‖plus q‖^2/(2*1) = -1*(‖plus q‖^2/2) by ring]
    exact hh
  rw [Real.norm_of_nonneg (show 0 ≤ cost q from mul_nonneg (rate_pos hq).le (uq_pos _).le)]
  have hs : q.1 ≤ 1+‖plus q‖ := (speed_le q).trans (le_add_of_nonneg_left zero_le_one)
  refine (mul_le_mul (mul_le_mul hs hu (by unfold wallGas; positivity) (by positivity))
    (uq_A_le _) (uq_pos _).le (by have := ang_pos (plus q); positivity)).trans ?_
  exact le_of_eq (by ring)

theorem margin_pos {q : Ray} (hq : 0 < q.1) : 0 < margin q :=
  mul_pos (rate_pos hq) (sub_pos.mpr (bias_small hq))

theorem margin_integrable : Integrable margin rays := by
  refine rate_integrable.mono' ?_ ?_
  · unfold margin wallBias rate wallGas
    fun_prop
  filter_upwards [a_pos] with q hq
  rw [Real.norm_of_nonneg (margin_pos hq).le]
  exact mul_le_of_le_one_right (rate_pos hq).le
    (by have : 0 ≤ wallBias q.1 := by unfold wallBias; positivity
        linarith)

theorem margin_integral : 0 < ∫ q, margin q ∂rays := by
  have hm : 0 ≤ᵐ[rays] margin := a_pos.mono fun _ hq => (margin_pos hq).le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hm) ?_
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hm margin_integrable).mp h.symm
  have hr : rate =ᵐ[rays] 0 := by
    filter_upwards [hz,a_pos] with q hq hq'
    exact ((margin_pos hq').ne' hq).elim
  have he := rate_integral
  rw [integral_congr_ae hr] at he
  simp at he

theorem exists_wall_weight :
    ∃ E : ℝ, 0 ≤ E ∧ Integrable (fun q => rate q * psi E (plus q)) rays ∧
      (∫ q, rate q * psi E (plus q) ∂rays) ≤ 1+E/2 := by
  let A := ∫ q, cost q ∂rays
  let B := ∫ q, margin q ∂rays
  have hB : 0 < B := margin_integral
  have hA : 0 ≤ A := integral_nonneg_of_ae
    (a_pos.mono fun q hq => mul_nonneg (rate_pos hq).le (uq_pos _).le)
  let E := A/B
  have hE : 0 ≤ E := div_nonneg hA hB.le
  have heq : (fun q => rate q * psi E (plus q)) =
      fun q => cost q + E/2*rate q - E*margin q := by
    funext q
    rw [psi_eq,plus_first,cost,margin]
    ring
  refine ⟨E,hE,?_⟩
  rw [heq]
  have h₁ := rate_integrable.const_mul (E/2)
  have h₂ := margin_integrable.const_mul E
  have h₃ : Integrable (fun q => cost q + E/2 * rate q) rays := cost_integrable.add h₁
  refine ⟨h₃.sub h₂,?_⟩
  rw [integral_sub h₃ h₂,integral_add cost_integrable h₁,integral_const_mul,
    integral_const_mul,rate_integral]
  change A + E/2*1 - E*B ≤ 1+E/2
  rw [show E*B=A from div_mul_cancel₀ A hB.ne']
  linarith

end
end Column.Stability
