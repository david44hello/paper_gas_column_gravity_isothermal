-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Coordinates

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- Pull a measurable null set back to almost every flight, including
the initial slice. The weight of a flight is strictly positive. -/
theorem null_lift {g : ℝ} (hg : 0 < g) {F : ℝ × V → ℝ≥0∞} (hF : Measurable F)
    (hz : (∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, F (x,v)) = 0) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ, u ∈ Ioo 0 (2*a) →
      F (height g a u, vel a y z u) = 0 := by
  let G (q : ((ℝ × ℝ) × ℝ) × ℝ) :=
    if q.2 ∈ Ioo 0 (2*q.1.1.1) then lift g q.1.1.1 F q.2 q.1.1.2 q.1.2 else 0
  have hG : Measurable G := by
    unfold G
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst.fst.fst))
    · unfold lift
      apply Measurable.mul (by fun_prop)
      apply hF.comp
      apply Measurable.prodMk
      · unfold height; fun_prop
      · exact velocity_map.measurable.comp
          ((measurable_fst.fst.fst.sub measurable_snd).prodMk
            (measurable_fst.fst.snd.prodMk measurable_fst.snd))
    · exact measurable_const
  have h₁ := hG.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have h₂ := h₁.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have h₃ := h₂.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have hzero : (∫⁻ a in Ioi (0:ℝ), ∫⁻ y : ℝ, ∫⁻ z : ℝ, ∫⁻ u : ℝ,
      G (((a,y),z),u)) = 0 := by
    rw [← hz, ← flight_integral hg hF]
    refine lintegral_congr fun a => lintegral_congr fun y => lintegral_congr fun z => ?_
    rw [← lintegral_indicator measurableSet_Ioo]
    exact lintegral_congr fun u => by simp [G, Set.indicator]
  apply (ae_restrict_iff' measurableSet_Ioi).mp
  filter_upwards [(lintegral_eq_zero_iff h₃).mp hzero, ae_restrict_mem measurableSet_Ioi]
    with a ha ha'
  filter_upwards [(lintegral_eq_zero_iff
    (h₂.comp ((measurable_const (a := a)).prodMk measurable_id))).mp ha] with y hy
  filter_upwards [(lintegral_eq_zero_iff
    (h₁.comp ((measurable_const (a := (a,y))).prodMk measurable_id))).mp hy] with z hz'
  apply (ae_restrict_iff' measurableSet_Ioo).mp
  filter_upwards [ae_restrict_of_ae ((lintegral_eq_zero_iff
    (hG.comp ((measurable_const (a := ((a,y),z))).prodMk measurable_id))).mp hz'),
    ae_restrict_mem measurableSet_Ioo] with u hu hu'
  have hpos : 0 < a := ha'
  have hw : ENNReal.ofReal (a/g) ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hpos hg)).ne'
  simpa only [Function.comp_apply, G, id_eq, hu', ite_true, lift, Pi.zero_apply,
    mul_eq_zero, hw, false_or] using hu

theorem ae_physical {g : ℝ} (hg : 0 < g) {P : ℝ → V → Prop}
    (hm : MeasurableSet {q : ℝ × V | P q.1 q.2})
    (h : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, P x v) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ, u ∈ Ioo 0 (2*a) →
      P (height g a u) (vel a y z u) := by
  classical
  let F (q : ℝ × V) : ℝ≥0∞ := if P q.1 q.2 then 0 else 1
  have hF : Measurable F := Measurable.ite hm measurable_const measurable_const
  have hz : (∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, F (x,v)) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioi] with x hx hx'
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hx hx'] with v hv
    simp [F,hv]
  simpa [F] using null_lift hg hF hz

variable {f : Gas} {g θ α p S : ℝ}

theorem slice_meas (hf : BoundedSolution f g θ α p S) (t : ℝ) :
    Measurable (fun q : ℝ × V => f t q.1 q.2) :=
  hf.measurable.comp (((measurable_const (a := t)).prodMk measurable_fst).prodMk measurable_snd)

theorem physical_floor (hf : BoundedSolution f g θ α p S) {b : ℝ → ℝ} (hb : Measurable b)
    (h : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, b (energy g x v) ≤ f 0 x v) :
    InitialFloor f g b := by
  have hm : MeasurableSet {q : ℝ × V | b (energy g q.1 q.2) ≤ f 0 q.1 q.2} :=
    measurableSet_le (hb.comp (by unfold energy; fun_prop)) (slice_meas hf 0)
  simpa only [InitialFloor, onShell, energy_flight hf.gravity] using
    ae_physical hf.gravity hm h


theorem distance_eq (hf : BoundedSolution f g θ α p S) (m t : ℝ) :
    distance f g θ m t = physicalDistance f g θ m t := by
  let F (q : ℝ × V) := ENNReal.ofReal |f t q.1 q.2 - barometric m g θ (energy g q.1 q.2)|
  have hF : Measurable F := by
    have h := slice_meas hf t
    unfold F barometric energy
    fun_prop
  unfold physicalDistance
  refine Eq.trans ?_ (flight_integral hf.gravity hF)
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro a ha
  have ha' : 0 < a := ha
  simp only [F,lift,onShell,energy_flight hf.gravity, ENNReal.ofReal_mul (div_pos ha' hf.gravity).le]

end
end Column
