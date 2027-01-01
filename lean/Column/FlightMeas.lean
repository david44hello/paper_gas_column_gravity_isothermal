-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabFlight

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private theorem measurable_component (i : Fin 3) :
    Measurable (fun w : Direction => w.val i) := by
  have h : Continuous (fun v : V => v i) := by fun_prop
  exact (h.comp continuous_subtypeVal).measurable

private theorem measurable_vertical_draw :
    Measurable (fun y : Draw => y.1.val 0) := by
  exact (measurable_component 0).comp measurable_fst

private theorem measurable_real_abs :
    Measurable (fun t : ℝ => |t|) := by
  simpa only [Real.norm_eq_abs] using
    (continuous_norm : Continuous (fun t : ℝ => ‖t‖)).measurable

private theorem measurable_reflected : Measurable reflected := by
  unfold reflected
  apply Measurable.subtype_mk
  exact Falling.cart_meas.comp
    ((measurable_component 0).neg.prodMk
      ((measurable_component 1).prodMk (measurable_component 2)))

private theorem measurable_clipped : Measurable clipped := by
  unfold clipped
  apply Measurable.subtype_mk
  exact measurable_const.max (measurable_id.min measurable_const)

theorem measurable_phase (x : Site) : Measurable (phase x) := by
  have hp : MeasurableSet {y : Draw | 0 < y.1.val 0} :=
    measurableSet_lt measurable_const measurable_vertical_draw
  have hs : Measurable (fun y : Draw =>
      if 0 < y.1.val 0 then x.1.val else 2 - x.1.val) :=
    Measurable.ite hp measurable_const measurable_const
  have ha : Measurable (fun y : Draw => |y.1.val 0|) :=
    measurable_real_abs.comp measurable_vertical_draw
  unfold phase
  exact hs.sub (ha.mul measurable_snd)

theorem measurable_contacts (x : Site) : Measurable (contacts x) := by
  have hc : Monotone (fun t : ℝ => ⌈t⌉₊) := by
    intro a b hab
    exact Nat.ceil_le.mpr (hab.trans (Nat.le_ceil b))
  unfold contacts
  exact hc.measurable.comp ((measurable_phase x).neg.div_const 2)

private theorem measurable_folded (x : Site) : Measurable (folded x) := by
  have hn : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
  unfold folded
  exact (measurable_phase x).add
    (measurable_const.mul (hn.comp (measurable_contacts x)))

private theorem measurable_leg_iff {p r : Draw → Prop}
    (hp : MeasurableSet {y | p y}) (hr : MeasurableSet {y | r y}) :
    MeasurableSet {y | p y ↔ r y} := by
  have he : {y | p y ↔ r y} =
      ({y | p y} ∩ {y | r y}) ∪ ({y | p y}ᶜ ∩ {y | r y}ᶜ) := by
    ext y
    by_cases hy : p y <;> simp [hy]
  rw [he]
  exact (hp.inter hr).union (hp.compl.inter hr.compl)

theorem measurable_previous (x : Site) : Measurable (previous x) := by
  have hf := measurable_folded x
  have hz : MeasurableSet {y : Draw | y.1.val 0 = 0} :=
    measurable_vertical_draw (measurableSet_singleton 0)
  have hp : MeasurableSet {y : Draw | 0 < y.1.val 0} :=
    measurableSet_lt measurable_const measurable_vertical_draw
  have hl : MeasurableSet {y : Draw | folded x y ≤ 1} :=
    measurableSet_le hf measurable_const
  have hleg : MeasurableSet {y : Draw | folded x y ≤ 1 ↔ 0 < y.1.val 0} :=
    measurable_leg_iff hl hp
  have hsub : Measurable (fun y : Draw => 1 - folded x y) :=
    measurable_const.sub hf
  have ha : Measurable (fun y : Draw => |1 - folded x y|) :=
    measurable_real_abs.comp hsub
  have hh : Measurable (fun y : Draw => clipped (1 - |1 - folded x y|)) :=
    measurable_clipped.comp (measurable_const.sub ha)
  have hd : Measurable (fun y : Draw =>
      if (folded x y ≤ 1 ↔ 0 < y.1.val 0) then y.1 else reflected y.1) :=
    Measurable.ite hleg measurable_fst (measurable_reflected.comp measurable_fst)
  unfold previous
  exact Measurable.ite hz (measurable_const.prodMk measurable_fst) (hh.prodMk hd)

theorem measurable_scattering (q : ℝ) (v : Direction) : Measurable (scattering q v) := by
  let t : Direction → ℝ := fun w => inner ℝ v.val w.val
  have hc : Continuous t := by
    unfold t
    fun_prop
  have ht : Measurable t := hc.measurable
  have hp : MeasurableSet {w : Direction | 0 < t w} :=
    measurableSet_lt measurable_const ht
  change Measurable (fun w : Direction =>
    if 0 < t w then 8 * t w ^ (q - 3) else 0)
  exact Measurable.ite hp
    (measurable_const.mul (ht.pow_const (q - 3))) measurable_const

theorem measurable_density (α m q : ℝ) (x : Site) : Measurable (density α m q x) := by
  have hs : Measurable (fun y : Draw => scattering q x.2 y.1) :=
    (measurable_scattering q x.2).comp measurable_fst
  have hn : Measurable (fun n : ℕ => (1 - α) ^ n) :=
    measurable_of_countable _
  have he : Continuous (fun y : Draw => exp (-m * y.2)) := by
    fun_prop
  unfold density
  exact (hs.mul (hn.comp (measurable_contacts x))).mul he.measurable

end
end Column.Slab
