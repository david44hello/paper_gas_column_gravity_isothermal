-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Local

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {T α p P a y z d : ℝ} {f : Gas}

/-- An almost everywhere bound propagates to the two traces by continuity. -/
theorem closed_bound {l r B : ℝ} (hlr : l < r) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Icc l r)) (h : ∀ᵐ u : ℝ, u ∈ Ioo l r → F u ≤ B) :
    ∀ u ∈ Icc l r, F u ≤ B := by
  have eq : F =ᵐ[volume.restrict (Icc l r)] fun u => min (F u) B := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae h] with u hu h'
    exact (min_eq_left (h' hu)).symm
  have he := Measure.eqOn_Icc_of_ae_eq volume hlr.ne eq hc (hc.inf continuousOn_const)
  exact fun u hu => le_trans (he hu).le (min_le_right _ _)

def wallSpeed (q : Ray) (u : ℝ) : V := vel q.1 q.2.1 q.2.2 u

theorem OnInterval.contact_bound (hf : OnInterval T α p P f) (hT : 0 < T) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ, -2*a < d → d < T →
      ∀ u ∈ Icc (0:ℝ) (2*a), d+u ∈ Icc 0 T →
      (1+2*shell a y z)^(p/2) * traceVal f 1 a y z d u ≤ P := by
  filter_upwards [hf.swept_bound,hf.flights] with a ha h₁ ha'
  filter_upwards [ha ha',h₁ ha'] with y hy h₂
  filter_upwards [hy,h₂] with z hz h₃
  filter_upwards [hz,h₃] with d hd h₄ hd₁ hd₂
  let l := max 0 (-d)
  let r := min (2*a) (T-d)
  have h₅ : 0 ≤ l := le_max_left _ _
  have h₆ : -d ≤ l := le_max_right _ _
  have h₇ : r ≤ 2*a := min_le_left _ _
  have h₈ : r ≤ T-d := min_le_right _ _
  have h₉ : l < r :=
    max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  have hc := (h₄.2 l r h₅ h₉.le h₇ (by linarith) (by linarith)).1.continuousOn
  rw [uIcc_of_le h₉.le] at hc
  have hb : ∀ᵐ u : ℝ, u ∈ Ioo l r →
      (1+2*shell a y z)^(p/2) * traceVal f 1 a y z d u ≤ P := by
    filter_upwards [hd] with u hu hi
    have ht : d+u ∈ Icc 0 T := ⟨by linarith [hi.1],by linarith [hi.2]⟩
    have hw : u ∈ Ioo 0 (duration (a,y,z)) := ⟨h₅.trans_lt hi.1,hi.2.trans_le h₇⟩
    simpa only [traceVal,slice,div_one,val,point] using hu ht hw
  intro u hu ht
  exact closed_bound h₉ (continuousOn_const.mul hc) hb u
    ⟨max_le hu.1 (by linarith [ht.1]),le_min hu.2 (by linarith [ht.2])⟩

def traceAt (f : Gas) (u : Ray → ℝ) (z : ℝ × Ray) : ℝ :=
  f z.1 0 (wallSpeed z.2 (u z.2))

def surfaceWeight (p : ℝ) (q : Ray) : ℝ :=
  (1+2*shell q.1 q.2.1 q.2.2)^(p/2)

theorem trace_meas (hf : OnInterval T α p P f) {u : Ray → ℝ} (hu : Measurable u) :
    Measurable (traceAt f u) := by
  unfold traceAt
  exact hf.measurable.comp ((measurable_fst.prodMk measurable_const).prodMk
    (velocity_map.measurable.comp
      ((measurable_snd.fst.sub (hu.comp measurable_snd)).prodMk measurable_snd.snd)))

theorem OnInterval.bound_at_wall (hf : OnInterval T α p P f) (hT : 0 < T)
    {u : Ray → ℝ} (hu : Measurable u) (he : ∀ q, u q = 0 ∨ u q = duration q) :
    ∀ᵐ r ∂(times T).prod rays, surfaceWeight p r.2 * traceAt f u r ≤ P := by
  have hm : MeasurableSet {b : Ray × ℝ |
      surfaceWeight p b.1 * traceAt f u (b.2,b.1) ≤ P} := by
    apply measurableSet_le _ measurable_const
    apply Measurable.mul (by unfold surfaceWeight shell; fun_prop)
    exact (trace_meas hf hu).comp measurable_swap
  let B (q : Ray) (t : ℝ) := surfaceWeight p q * traceAt f u (t,q) ≤ P
  suffices h : ∀ᵐ q ∂rays, ∀ᵐ t ∂times T, B q t by
    have h' := (Measure.ae_prod_iff_ae_ae (p := fun z : Ray × ℝ => B z.1 z.2) hm).mpr h
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h'
  apply ae_ray
  case hm =>
    simp only [ae_iff]
    exact measurableSet_eq_fun
      (measurable_measure_prodMk_left (ν := times T) hm.compl) measurable_const
  filter_upwards [hf.contact_bound hT] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  let w := u (a,y,z)
  have hh : w = 0 ∨ w = 2*a := he _
  have h₀ : w ∈ Icc 0 (2*a) := by
    rcases hh with h | h <;> constructor <;> linarith
  have hx : height 1 a w = 0 := by rcases hh with h | h <;> rw [h] <;> simp [height]
  unfold times
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae ((measurePreserving_sub_right volume w).quasiMeasurePreserving.ae hz)]
    with t ht hd
  have ht₁ := ht.1
  have ht₂ := ht.2
  have h := hd (by linarith [h₀.2]) (by linarith [h₀.1]) w h₀
    ⟨by linarith,by linarith⟩
  simpa only [traceVal,slice,div_one,sub_add_cancel,hx,B,traceAt,surfaceWeight,wallSpeed,w] using h

end
end Column.Stability
