-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.StripBound
public import Column.LinearMass

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {m α q : ℝ} {u : History} {G : Grid} {P Z : State} {σ : ℝ}

/-- A spacetime bound for a signed solution controls each of its
closed slices. Only the flight law is used to reach exceptional times. -/
theorem Linear.decay_upgrade (hu : Linear m α u)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t : ℝ, t < 0 → ∀ᵐ z ∂space,
      |u t z| ≤ C*(1+2*energy 1 z.1 z.2)^(-q/2)) : decayBound q u := by
  obtain ⟨C,hC,hb⟩ := h
  let W : History := fun t z => max (|u t z|-C*(1+2*energy 1 z.1 z.2)^(-q/2)) 0
  have hm : Measurable (Function.uncurry W) := by
    apply Measurable.max _ measurable_const
    apply Measurable.sub (continuous_abs.measurable.comp hu.measurable)
    unfold energy
    fun_prop
  have hf (T : ℝ) : regularFlights W T := by
    filter_upwards [hu.paths] with a ha ha'
    filter_upwards [ha ha'] with y hy
    filter_upwards [hy] with z hz
    filter_upwards [hz] with d hd l r hl hlr hr _ ht
    have hc := (hd.2 l r hl hlr hr ht).1.continuousOn
    rw [uIcc_of_le hlr] at hc
    have he : ray W a y z d = fun s => max (|ray u a y z d s| -
        C*(1+2*shell a y z)^(-q/2)) 0 := by
      funext s
      simp only [ray,value,W,energy_flight zero_lt_one]
    rw [he]
    exact (hc.abs.sub continuousOn_const).sup continuousOn_const
  refine ⟨C,hC,fun t ht => ?_⟩
  have hs (n : ℕ) : openBound W (1-t) n 0 := by
    apply strip hm
    filter_upwards [hb] with s hs hs'
    filter_upwards [hs hs'.2] with z hz _
    simp only [W,max_eq_right (sub_nonpos.mpr hz),abs_zero,le_refl]
  have hslice (n : ℕ) := closed_slice hm (hf _) (hs n) (by linarith : -(1-t) < t) ht
  filter_upwards [ae_all_iff.mpr hslice] with z hz
  obtain ⟨n,hn⟩ := exists_nat_gt (energy 1 z.1 z.2)
  exact sub_nonpos.mp ((le_max_left _ _).trans ((le_abs_self _).trans (hz n hn.le)))

/-- Close the history at any strictly negative cut time. -/
theorem OpenMember.cut (hu : OpenMember m α q u) (s : Past) (hs : s.val < 0) :
    Member m α q (earlier s u) := by
  have hl : Linear m α (earlier s u) := by
    refine ⟨hu.measurable.comp
      ((measurable_fst.add measurable_const).prodMk measurable_snd),?_⟩
    filter_upwards [hu.paths] with a ha ha'
    filter_upwards [ha ha'] with y hy
    filter_upwards [hy] with z hz
    filter_upwards [(measurePreserving_add_right volume s.val).quasiMeasurePreserving.ae hz]
      with d hd
    refine ⟨fun hneg => hd.1 (by linarith),?_⟩
    have hval : value (earlier s u) a d = value u a (d+s.val) := by
      funext b w
      unfold value earlier
      rw [add_right_comm d b s.val]
    have hray : ray (earlier s u) a y z d = ray u a y z (d+s.val) := by
      funext b
      exact congrFun (congrFun hval b) (vel a y z b)
    intro l r h₁ h₂ h₃ h₄
    rw [hray,hval]
    exact hd.2 l r h₁ h₂ h₃ (by linarith)
  refine ⟨hl,hl.decay_upgrade ?_,hu.nullMass.earlier s⟩
  obtain ⟨C,hC,hb⟩ := hu.decay
  refine ⟨C,hC,?_⟩
  filter_upwards [(measurePreserving_add_right volume s.val).quasiMeasurePreserving.ae hb]
    with t ht ht'
  exact ht (by linarith)

theorem OpenMember.constant (hu : OpenMember m α q u) (h : Comparison G P Z m α q σ)
    (hq : 5 < q) {s t : ℝ} (hs : s < 0) (ht : t < 0) :
    u s =ᵐ[space] u t := by
  let b : Past := ⟨max s t,(max_lt hs ht).le⟩
  have hc := h.all_stationary hq (hu.cut b (max_lt hs ht))
  have h₁ := hc (s-b.val) (sub_nonpos.mpr (le_max_left _ _))
  have h₂ := hc (t-b.val) (sub_nonpos.mpr (le_max_right _ _))
  simpa only [earlier,sub_add_cancel] using h₁.trans h₂.symm

theorem OpenMember.multiple {D : State} (hu : OpenMember m α q u)
    (h : Comparison G P Z m α q σ) (hq : 5 < q)
    (hmul : ∀ v, Member m α q v → ∃ k : ℝ, pastEq v (k • fixed D)) :
    ∃ k : ℝ, ∀ t : ℝ, t < 0 → u t =ᵐ[space] k • D := by
  let b : Past := ⟨-1,by norm_num⟩
  have hb : b.val < 0 := neg_one_lt_zero
  obtain ⟨k,hk⟩ := hmul _ (hu.cut b hb)
  refine ⟨k,fun t ht => (hu.constant h hq ht hb).trans ?_⟩
  simpa only [earlier,zero_add,Pi.smul_apply,fixed] using hk 0 le_rfl

end
end Column.Ancient
