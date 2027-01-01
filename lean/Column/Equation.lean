-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Duhamel
public import Column.Physical
public import Column.Attenuation

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section



variable {f : Gas} {g θ α p S a y z d l r : ℝ}

theorem Solution.envelope (hf : Solution f g θ α p) :
    ∃ S : ℝ, 0 < S ∧ Envelope f g p S := by
  obtain ⟨C,hC,h⟩ := hf.uniform
  let K := max 1 θ
  have hθ := hf.temp
  have hg := hf.gravity
  have hp := hf.power
  have hk : 1 ≤ K := le_max_left _ _
  have hk' : 0 < K := by linarith
  refine ⟨C*K^(p/2), by positivity, fun t ht => ?_⟩
  filter_upwards [h t ht] with x hx hx'
  filter_upwards [hx hx'] with v hv
  have hE : 0 ≤ energy g x v := by unfold energy; positivity
  have hW : 1+2*g*x+‖v‖^2 ≤ K*(1+2*energy g x v/θ) := by
    have h₂ : θ ≤ K := le_max_right _ _
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2*energy g x v/θ by positivity)
    rw [mul_div_cancel₀ _ hθ.ne'] at h₃
    unfold energy at *
    linarith
  have hw := Real.rpow_le_rpow (by positivity) hW (show 0 ≤ p/2 by linarith)
  rw [Real.mul_rpow hk'.le (by positivity)] at hw
  rw [neg_div, Real.rpow_neg (by positivity : 0 ≤ 1+2*g*x+‖v‖^2),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rw [abs_of_nonneg (hf.nonneg _ _ _)] at hv
  refine (mul_le_mul_of_nonneg_left hw (hf.nonneg _ _ _)).trans ?_
  calc
    _ = ((1+2*energy g x v/θ)^(p/2)*f t x v) * K^(p/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hv (by positivity)

theorem Solution.loss_meas (hf : Solution f g θ α p) (a y z d : ℝ) :
    StronglyMeasurable (loss f g a y z d) := by
  have h₁ : Measurable (fun q : ℝ × V => slice f g a d q.1 q.2) := by
    unfold slice
    exact hf.measurable.comp (show Measurable
      (fun q : ℝ × V => (((d+q.1)/g,height g a q.1),q.2)) by unfold height; fun_prop)
  have h₂ : Measurable (fun q : ℝ × V => vel a y z q.1) :=
    velocity_map.measurable.comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.prodMk measurable_const))
  exact (((h₂.sub measurable_snd).norm.mul h₁).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure V)))

theorem Solution.loss_int (hf : Solution f g θ α p) (ha : 0 < a)
    (hs : SliceOK f g p S a d) (hS : 0 < S)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 2*a) (ht : 0 ≤ d+l) (y z : ℝ) :
    IntervalIntegrable (loss f g a y z d) volume l r := by
  have hg := hf.gravity
  let M := 1+a+|y|+|z|
  have hM : 1 ≤ M := by unfold M; linarith [abs_nonneg y,abs_nonneg z]
  have hM' : 0 < M := by linarith
  have hC := lossConstant_nonneg (p := p) hS.le
  apply (intervalIntegrable_const (c := lossConstant p S * M)).mono_fun'
    (hf.loss_meas a y z d).aestronglyMeasurable
  rw [uIoc_of_le hlr]
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [hs, show ∀ᵐ u : ℝ, u ≠ 2*a by simp [ae_iff]] with u hu hne hui
  have hu₁ := hl.trans_lt hui.1
  have hu₂ : u < 2*a := lt_of_le_of_ne (hui.2.trans hr) hne
  have hx : 0 < height g a u :=
    div_pos (mul_pos hu₁ (sub_pos.mpr hu₂)) (by positivity)
  have hV : ‖vel a y z u‖ ≤ 2*M := by
    have e := vel_sq a y z u
    have h₁ : (a-u)^2 ≤ M^2 := by
      have : |a-u| ≤ M := by
        unfold M
        rw [abs_le]
        constructor <;> linarith [abs_nonneg y,abs_nonneg z]
      nlinarith [sq_abs (a-u),abs_nonneg (a-u)]
    have h₂ : y^2 ≤ M^2 := by
      have : |y| ≤ M := by unfold M; linarith [abs_nonneg z]
      nlinarith [sq_abs y,abs_nonneg y]
    have h₃ : z^2 ≤ M^2 := by
      have : |z| ≤ M := by unfold M; linarith [abs_nonneg y]
      nlinarith [sq_abs z,abs_nonneg z]
    nlinarith
  have hw : 1 ≤ 1+2*g*height g a u := by nlinarith [mul_pos hg hx]
  have hh := hu (div_nonneg (by linarith [hui.1]) hg.le) hx
  have ht' := frequency_le hf.power hS hM hw (hf.nonneg _ _) hh hV
  have hn : 0 ≤ loss f g a y z d u :=
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (hf.nonneg _ _ _)
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact ht'.trans (mul_le_of_le_one_right (mul_nonneg hC hM'.le)
    (Real.rpow_le_one_of_one_le_of_nonpos hw (by unfold decay; linarith [hf.power])))

theorem Solution.bounded (hf : Solution f g θ α p) : ∃ S, BoundedSolution f g θ α p S := by
  obtain ⟨S,hS,hb⟩ := hf.envelope
  refine ⟨S,hf.gravity,hf.temp,hf.accommodation,hf.power,hS,hf.measurable,hf.nonneg,hb,?_⟩
  filter_upwards [hf.equation,hb.along hf.gravity hf.measurable] with a he hs ha
  filter_upwards [he ha] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz,hs] with d hd hslice
  refine ⟨?_,hd.2⟩
  intro l r hl hlr hr ht
  have hN := hf.loss_int ha hslice hS hl hlr hr ht y z
  obtain ⟨hAC,hder⟩ := hd.1 l r hl hlr hr ht
  exact ⟨hN,duhamel (Q := fun u => gain (slice f g a d u) (vel a y z u))
    hf.gravity hN hAC hder⟩

end
end Column
