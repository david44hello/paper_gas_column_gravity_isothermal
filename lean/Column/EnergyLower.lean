-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PhysicalSlow
public import Column.EntropyInitial

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

open Column.Units Versions
variable {f : Gas} {g θ α p m c : ℝ}

theorem energy_rescale {b : ℝ} (hg : 0 < g) (hb : 0 < b) (f : Gas) (m t : ℝ) :
    (moment f g (b^2) m t id).toReal =
      b^2 * (moment (convertGas g b f) 1 1 m (g*t/b) id).toReal := by
  have hsq := sq_pos_of_pos hb
  rw [scale_moment hg hb]
  conv_rhs => lhs; rw [← ENNReal.toReal_ofReal hsq.le]
  rw [← ENNReal.toReal_mul]
  apply congrArg ENNReal.toReal
  unfold moment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro v
  simp only [id_eq,← ENNReal.ofReal_mul hsq.le,← mul_assoc,mul_div_cancel₀ _ hsq.ne']

theorem local_energy_lower (hf : ∀ T : ℝ, 0 < T → ∃ P, Local T α p P f)
    (hp : 7 < p) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤)
    (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, c*(1+2*energy 1 x v)^(-p/2) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C*t^(-(p-7)) ≤ (moment f 1 1 m t id).toReal := by
  have hbound (e : ℝ) (he : 0 ≤ e) : id e ≤ momentWeight 2 e := by
    norm_num [momentWeight]
    linarith
  have he (t A : ℝ) (ht : 1 ≤ t) (hA : t ≤ A) (e : ℝ) (he : e ∈ shellBand A) :
      t^(2:ℝ) ≤ id e := by
    rw [Real.rpow_two]
    exact (pow_le_pow_left₀ (zero_le_one.trans ht) hA 2).trans he.1
  rw [show p-7 = p-5-2 by ring]
  exact power_moment hf (by linarith) ha hm hH hc h₀ (by linarith : (2:ℝ) < p-5) hbound he

/-- The lower energy estimate in Theorem 1.3. -/
theorem physical_energy_lower (hg : 0 < g) (hθ : 0 < θ)
    (hf : ∀ T : ℝ, 0 < T → ∃ P, PhysicalLocal T g θ α p P f)
    (hp : 7 < p) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, c*(1+‖v‖^2+x)^(-p/2) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      C*t^(-(p-7)) ≤ (moment f g θ m t id).toReal := by
  obtain ⟨P,hP⟩ := hf 1 one_pos
  have hH := entropy_initial hg hθ one_pos hP hp hm
  let b := sqrt θ
  have hb : 0 < b := Real.sqrt_pos.mpr hθ
  have hs : b^2 = θ := Real.sq_sqrt hθ.le
  rw [← hs] at hf hH ⊢
  rw [← scale_entropy hg hb] at hH
  obtain ⟨a,ha',h⟩ := scale_power_initial hg hb hp hc h₀
  obtain ⟨C,hC,hc'⟩ := local_energy_lower (local_scale hg hb hf) hp ha hm hH ha' h
  refine ⟨b^2*C*(g/b)^(-(p-7)),by positivity,?_⟩
  filter_upwards [(rescale_late hg hb).eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (0:ℝ)] with t ht ht'
  rw [energy_rescale hg hb]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc' (g*t/b) ht) (sq_nonneg _))
  rw [show g*t/b = g/b*t by ring,Real.mul_rpow (by positivity) ht']
  exact le_of_eq (by ring)

end
end Column.HTheorem
