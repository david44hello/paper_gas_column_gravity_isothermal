-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearIncrement
public import Column.RayWindow

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {u : History} {m α q T C : ℝ}

/-- A spatial decay bound controls the whole closed flight for almost
every departure. The countable intersection precedes the choice of
a strip wide enough to contain that flight. -/
theorem flight_decay (hu : Linear m α u)
    (hb : ∀ t : ℝ, t ≤ 0 → ∀ᵐ z ∂space,
      |u t z| ≤ C*(1+2*energy 1 z.1 z.2)^(-q/2)) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ, d < 0 →
      ∀ s ∈ Icc (0:ℝ) (2*a), d+s ≤ 0 →
        |ray u a y z d s| ≤ C*(1+2*shell a y z)^(-q/2) := by
  have hf (T : ℝ) : regularFlights u T := by
    filter_upwards [hu.paths] with a ha ha'
    filter_upwards [ha ha'] with y hy
    filter_upwards [hy] with z hz
    filter_upwards [hz] with d hd l r hl hlr hr _ ht
    simpa only [uIcc_of_le hlr] using (hd.2 l r hl hlr hr ht).1.continuousOn
  have h (n : ℕ) := window_decay (show 0 < (n:ℝ)+1 by positivity) hu.measurable
    (hf _) fun t ht => hb t ht.2.le
  filter_upwards [ae_all_iff.mpr h] with a ha ha'
  filter_upwards [ae_all_iff.mpr fun n => ha n ha'] with y hy
  filter_upwards [ae_all_iff.mpr hy] with z hz
  filter_upwards [ae_all_iff.mpr hz] with d hd hd' s hs ht
  obtain ⟨n,hn⟩ := exists_nat_gt (-d)
  exact hd n hd' (by linarith) s hs ⟨by linarith [hs.1],ht⟩

def wallValue (T : ℝ) (u : History) (v : Ray → V) (z : ℝ × Ray) :=
  u (z.1-T) (0,v z.2)

theorem wallValue_meas (hu : Linear m α u) {v : Ray → V} (hv : Measurable v) (T : ℝ) :
    Measurable (wallValue T u v) :=
  hu.measurable.comp ((measurable_fst.sub measurable_const).prodMk
    (measurable_const.prodMk (hv.comp measurable_snd)))

theorem wall_decay (hu : Linear m α u)
    (hb : ∀ t : ℝ, t ≤ 0 → ∀ᵐ z ∂space,
      |u t z| ≤ C*(1+2*energy 1 z.1 z.2)^(-q/2))
    {v : Ray → V} (hv : v = plus ∨ v = minus) (T : ℝ) :
    ∀ᵐ b ∂(times T).prod rays,
      |wallValue T u v b| ≤ C*(1+‖plus b.2‖^2)^(-q/2) := by
  have hm : Measurable v := by rcases hv with rfl|rfl <;> fun_prop
  let B (r : Ray) (t : ℝ) := |wallValue T u v (t,r)| ≤ C*(1+‖plus r‖^2)^(-q/2)
  have hset : MeasurableSet {b : Ray × ℝ | B b.1 b.2} := by
    apply measurableSet_le ((continuous_abs.measurable.comp (wallValue_meas hu hm T)).comp measurable_swap)
    fun_prop
  suffices h : ∀ᵐ r ∂rays, ∀ᵐ t ∂times T, B r t by
    have h' := (Measure.ae_prod_iff_ae_ae (p := fun z : Ray × ℝ => B z.1 z.2) hset).mpr h
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h'
  apply ae_ray
  case hm =>
    simp only [ae_iff]
    exact measurableSet_eq_fun
      (measurable_measure_prodMk_left (ν := times T) hset.compl) measurable_const
  filter_upwards [flight_decay hu hb] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  obtain ⟨s,hs,hx,hv'⟩ : ∃ s ∈ Icc 0 (2*a), height 1 a s = 0 ∧
      v (a,y,z) = vel a y z s := by
    rcases hv with rfl|rfl
    · exact ⟨0,⟨le_rfl,by positivity⟩,by simp [height],rfl⟩
    exact ⟨2*a,⟨by positivity,le_rfl⟩,by simp [height],rfl⟩
  unfold times
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae ((measurePreserving_sub_right volume T).quasiMeasurePreserving.ae
      ((measurePreserving_sub_right volume s).quasiMeasurePreserving.ae hz))]
    with t ht hd
  have h := hd (by linarith [hs.1,ht.2]) s hs (by linarith [ht.2])
  simpa only [B,wallValue,hv',plus_norm,ray,value,sub_add_cancel,hx] using h

end
end Column.Ancient
