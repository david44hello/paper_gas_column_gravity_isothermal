-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Polynomial

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

instance : NeZero clock := by
  constructor
  intro h
  have he := congrArg (fun μ : Measure ℝ => μ univ) h
  simp [clock,Real.volume_Ioo] at he

theorem clock_ne (x : ℝ) : ∀ᵐ y ∂clock, x ≠ y :=
  ae_restrict_of_ae (by simp [ae_iff])

def shift (M : Cell) (κ t : ℝ) : Cell := ⟨M.a,M.b-κ*t,M.c,M.d,M.e⟩

variable {t s κ m : ℝ} {F H : ℝ → Cell} {G : ℝ × V → ℝ} {M : Cell}

theorem propagate (ht : t ≠ s) (hF : onLines t F G) (hH : onLines s H G)
    (hfm : cellMeas F) (hhm : cellMeas H) (hG : Measurable G)
    (hc : 0 < M.c) (h : baseForm t F κ M) :
    baseForm s H κ (shift M κ (s-t)) := by
  obtain ⟨x₀,hx₀,hcmp⟩ := (h.and (chords hF hH hhm hG ht)).exists
  have hfpos : 0 < (F x₀).c := by rw [hx₀]; exact hc
  filter_upwards [hcmp,chords hH hF hfm hG (Ne.symm ht)] with y hy hback
  have hfirst := compare_cell hy hfpos ht
  rw [hx₀] at hfirst
  obtain ⟨hC,hD,hE,_⟩ := hfirst
  have hpos : 0 < (H y).c := by rw [← hC]; exact hc
  have heq : ∀ᵐ x ∂inAir t, (t-s)*(M.a+κ*x-(H y).a)+(x-y)*(M.b-(H y).b)=0 := by
    filter_upwards [h,hback] with x hx hx'
    have he := (compare_cell hx' hpos (Ne.symm ht)).2.2.2
    rw [hx] at he
    exact he
  obtain ⟨x,z,hxz,hx,hz⟩ := choose_two heq
  have hB : (H y).b=M.b-κ*(s-t) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxz)
    linarith only [hx,hz]
  have hA : (H y).a=M.a+κ*y := by
    rw [hB] at hx
    apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
    linarith only [hx]
  change H y = ⟨M.a+κ*y,M.b-κ*(s-t),M.c,M.d,M.e⟩
  change M.c=(H y).c at hC
  change M.d=(H y).d at hD
  change M.e=(H y).e at hE
  rw [←hA,←hB,hC,hD,hE]

/-- The characteristic form of free transport in the falling frame.
Time and frame height are restricted by 0<t<1 and t²/2<x. -/
def freeFlow (F : ℝ → ℝ → Cell) :=
  ∃ G : ℝ × V → ℝ, Measurable G ∧
    ∀ᵐ t ∂clock, cellMeas (F t) ∧ onLines t (F t) G

/-- Every freely transported family of local Maxwellians, possibly vacuum
at some points, of constant positive mass has a fixed quadratic part. Its
vertical linear coefficient has slope opposite to the log density slope. -/
theorem global_form {f : ℝ → ℝ → Cell} (h : freeFlow f) (hm : 0 < m)
    (hM : ∀ᵐ t ∂clock, frameMass t (f t) = ENNReal.ofReal m) :
    ∃ (κ : ℝ) (M : Cell), 0 < M.c ∧
      ∀ᵐ t ∂clock, baseForm t (f t) κ (shift M κ t) := by
  obtain ⟨G,hG,hf⟩ := h
  obtain ⟨t,⟨ht₁,ht₂⟩,htm⟩ := (hf.and hM).exists
  obtain ⟨s,⟨hs₁,hs₂⟩,hts⟩ := (hf.and (clock_ne t)).exists
  obtain ⟨r,⟨hr₁,hr₂⟩,htr,hsr⟩ := (hf.and ((clock_ne t).and (clock_ne s))).exists
  obtain ⟨hs,hc⟩ := one_time_fit hts ht₂ hs₂ ht₁ hs₁ hG hm htm
  have hr := (one_time_fit htr ht₂ hr₂ ht₁ hr₁ hG hm htm).1
  obtain ⟨k,A,hA,hbase⟩ := base_form hts hsr hs hr hc
  refine ⟨k,shift A k (-t),hA,?_⟩
  filter_upwards [hf,clock_ne t] with v hv htv
  rw [show shift (shift A k (-t)) k v = shift A k (v-t) by unfold shift; simp; ring]
  exact propagate htv ht₂ hv.2 ht₁ hv.1 hG hA hbase

end
end Column.Falling
