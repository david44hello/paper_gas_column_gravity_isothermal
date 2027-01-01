-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Vertical
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- Cartesian components carry product Lebesgue measure. -/
theorem velocity_map :
    MeasurePreserving (fun q : ℝ × ℝ × ℝ => (!₂[q.1,q.2.1,q.2.2] : V)) := by
  have h₁ := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h₂ := (volume_preserving_finTwoArrow ℝ).symm
  have h₃ := ((PiLp.volume_preserving_toLp (Fin 3)).comp h₁).comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod h₂)
  convert h₃ using 1
  funext x
  ext i
  fin_cases i <;> rfl

theorem vel_integral {G : V → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ b : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, G !₂[b,y,z]) = ∫⁻ v : V, G v := by
  rw [← velocity_map.lintegral_comp hG, show (volume : Measure (ℝ × ℝ × ℝ)) =
    (volume : Measure ℝ).prod volume from rfl, lintegral_prod (fun p : ℝ × ℝ × ℝ => G !₂[p.1,p.2.1,p.2.2])
      (hG.comp velocity_map.measurable).aemeasurable]
  apply lintegral_congr
  intro b
  symm
  exact lintegral_prod (fun q : ℝ × ℝ => G !₂[b,q.1,q.2])
    (((hG.comp velocity_map.measurable).comp
      (measurable_const.prodMk measurable_id)).aemeasurable)

def transverse (F : ℝ × V → ℝ≥0∞) (x b : ℝ) :=
  ∫⁻ y : ℝ, ∫⁻ z : ℝ, F (x,!₂[b,y,z])

theorem transverse_meas {F : ℝ × V → ℝ≥0∞} (hF : Measurable F) :
    Measurable (Function.uncurry (transverse F)) := by
  unfold Function.uncurry transverse
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun q : (ℝ × ℝ) × ℝ => ∫⁻ z : ℝ, F (q.1.1,!₂[q.1.2,q.2,z])) ?_
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun q : ((ℝ × ℝ) × ℝ) × ℝ => F (q.1.1.1,!₂[q.1.1.2,q.1.2,q.2])) ?_
  exact hF.comp (measurable_fst.fst.fst.prodMk
    (velocity_map.measurable.comp
      (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))))

def lift (g a : ℝ) (F : ℝ × V → ℝ≥0∞) (u y z : ℝ) :=
  ENNReal.ofReal (a/g) * F (height g a u, vel a y z u)

theorem lift_meas (g a : ℝ) {F : ℝ × V → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun q : (ℝ × ℝ) × ℝ => lift g a F q.1.1 q.1.2 q.2) := by
  unfold lift
  apply Measurable.mul measurable_const
  apply hF.comp
  apply Measurable.prodMk
  · unfold height; fun_prop
  · exact velocity_map.measurable.comp
      ((measurable_const.sub measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd))

theorem lift_sum (g a u : ℝ) {F : ℝ × V → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y : ℝ, ∫⁻ z : ℝ, lift g a F u y z) =
      ENNReal.ofReal (a/g) * transverse F (height g a u) (a-u) := by
  have hm : Measurable (fun q : ℝ × ℝ => F (height g a u, vel a q.1 q.2 u)) :=
    hF.comp (measurable_const.prodMk (velocity_map.measurable.comp
      (measurable_const.prodMk measurable_id)))
  unfold transverse lift
  refine Eq.trans ?_ (lintegral_const_mul _
    (f := fun y => ∫⁻ z : ℝ, F (height g a u, vel a y z u))
    (hm.lintegral_prod_right' (ν := (volume : Measure ℝ))))
  apply lintegral_congr
  intro y
  exact lintegral_const_mul _ (f := fun z => F (height g a u, vel a y z u))
    (hm.comp ((measurable_const (a := y)).prodMk measurable_id))

theorem lift_swap (g a : ℝ) {F : ℝ × V → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y : ℝ, ∫⁻ z : ℝ, ∫⁻ u in Ioo 0 (2*a), lift g a F u y z) =
      ∫⁻ u in Ioo 0 (2*a), ENNReal.ofReal (a/g) * transverse F (height g a u) (a-u) := by
  have hm := lift_meas g a hF
  calc
    _ = ∫⁻ y : ℝ, ∫⁻ u in Ioo 0 (2*a), ∫⁻ z : ℝ, lift g a F u y z := by
      apply lintegral_congr
      intro y
      symm
      exact lintegral_lintegral_swap
        (f := fun u z => lift g a F u y z)
        (hm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
    _ = ∫⁻ u in Ioo 0 (2*a), ∫⁻ y : ℝ, ∫⁻ z : ℝ, lift g a F u y z :=
      (lintegral_lintegral_swap (f := fun u y => ∫⁻ z : ℝ, lift g a F u y z)
        (hm.lintegral_prod_right' (ν := (volume : Measure ℝ))).aemeasurable).symm
    _ = _ := lintegral_congr fun u => lift_sum g a u hF

/-- Change variables for arbitrary nonnegative measurable functions. -/
theorem flight_integral {g : ℝ} (hg : 0 < g) {F : ℝ × V → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a in Ioi (0:ℝ), ∫⁻ y : ℝ, ∫⁻ z : ℝ, ∫⁻ u in Ioo 0 (2*a),
      lift g a F u y z) = ∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, F (x,v) := by
  rw [lintegral_congr (fun a => lift_swap g a hF), vertical_integral hg (transverse_meas hF)]
  apply lintegral_congr
  intro x
  exact vel_integral (hF.comp (measurable_const.prodMk measurable_id))

end
end Column
