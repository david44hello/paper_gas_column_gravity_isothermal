-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Chords

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- A single second time forces an affine linear coefficient and a
quadratic constant term. The two leading coefficients are linked. -/
def fit (t s : ℝ) (F : ℝ → Cell) (m b u v : ℝ) :=
  ∀ᵐ x ∂inAir t, (F x).b=m*x+b ∧ (s-t)*(F x).a=m*x^2+u*x+v

def fixedPart (t : ℝ) (F : ℝ → Cell) (c d e : ℝ) :=
  ∀ᵐ x ∂inAir t, (F x).c=c ∧ (F x).d=d ∧ (F x).e=e

def baseForm (t : ℝ) (F : ℝ → Cell) (κ : ℝ) (M : Cell) :=
  ∀ᵐ x ∂inAir t, F x = ⟨M.a+κ*x,M.b,M.c,M.d,M.e⟩

variable {t s r : ℝ} {F H : ℝ → Cell} {G : ℝ × V → ℝ}

theorem one_time_fit (ht : t ≠ s) (hF : onLines t F G) (hH : onLines s H G)
    (hfm : cellMeas F) (hhm : cellMeas H) (hG : Measurable G)
    {m : ℝ} (hm : 0 < m) (hmass : frameMass t F = ENNReal.ofReal m) :
    (∃ b₁ b₀ u v : ℝ, fit t s F b₁ b₀ u v) ∧
      ∃ c d e : ℝ, 0 < c ∧ fixedPart t F c d e := by
  obtain ⟨x₀,hpos,hcmp⟩ := live hm hmass (chords hF hH hhm hG ht)
  have hpositive : ∀ᵐ y ∂inAir s, 0 < (H y).c := by
    filter_upwards [hcmp] with y hy
    rw [← (compare_cell hy hpos ht).1]
    exact hpos
  have hback := chords hH hF hfm hG (Ne.symm ht)
  obtain ⟨y,z,hyz,⟨hy,hy'⟩,hz,hz'⟩ := choose_two (hpositive.and hback)
  let b₁ := ((H z).b-(H y).b)/(y-z)
  let b₀ := ((s-t)*((H y).a-(H z).a)+y*(H y).b-z*(H z).b)/(y-z)
  have heq : ∀ᵐ x ∂inAir t, (F x).b = b₁*x+b₀ := by
    filter_upwards [hy',hz'] with x hxy hxz
    have h₁ := (compare_cell hxy hy (Ne.symm ht)).2.2.2
    have h₂ := (compare_cell hxz hz (Ne.symm ht)).2.2.2
    have hd : y-z ≠ 0 := sub_ne_zero.mpr hyz
    unfold b₁ b₀
    field_simp
    linarith
  constructor
  · refine ⟨b₁,b₀,b₀-(H y).b-y*b₁,(s-t)*(H y).a+y*((H y).b-b₀),?_⟩
    filter_upwards [hy',heq] with x hx hb
    have he := (compare_cell hx hy (Ne.symm ht)).2.2.2
    rw [hb] at he
    exact ⟨hb,by linarith⟩
  · refine ⟨(H y).c,(H y).d,(H y).e,hy,?_⟩
    filter_upwards [hy'] with x hx
    obtain ⟨hc,hd,he,_⟩ := compare_cell hx hy (Ne.symm ht)
    exact ⟨hc.symm,hd.symm,he.symm⟩

theorem second_difference {A B C D E J : ℝ}
    (h : ∀ᵐ x ∂inAir t, A*x^2+B*x+C=D*x^2+E*x+J) : A=D := by
  have he := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ))
    (U := Ioi (t^2/2)) (f := fun x => A*x^2+B*x+C) (g := fun x => D*x^2+E*x+J)
    h isOpen_Ioi (by fun_prop) (by fun_prop)
  have h₁ := he (show t^2/2+1 ∈ Ioi (t^2/2) from by rw [mem_Ioi]; linarith)
  have h₂ := he (show t^2/2+2 ∈ Ioi (t^2/2) from by rw [mem_Ioi]; linarith)
  have h₃ := he (show t^2/2+3 ∈ Ioi (t^2/2) from by rw [mem_Ioi]; linarith)
  dsimp only at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem two_time_fit {b₁ b₀ u v b₁' b₀' u' v' : ℝ}
    (h : fit t s F b₁ b₀ u v) (h' : fit t r F b₁' b₀' u' v') (hsr : s ≠ r) :
    b₁ = 0 := by
  have hsame : b₁=b₁' := by
    obtain ⟨x,y,hxy,⟨hx,hx'⟩,hy,hy'⟩ := choose_two (h.and h')
    apply (mul_right_cancel₀ (sub_ne_zero.mpr hxy) : _ * (x-y) = _ * (x-y) → _)
    linarith only [hx.1,hx'.1,hy.1,hy'.1]
  have hlead : (r-t)*b₁ = (s-t)*b₁' := by
    refine second_difference (t := t) (B := (r-t)*u) (C := (r-t)*v)
      (E := (s-t)*u') (J := (s-t)*v') ?_
    filter_upwards [h,h'] with x hx hx'
    linear_combination -(r-t)*hx.2 + (s-t)*hx'.2
  rw [← hsame] at hlead
  exact (mul_eq_zero.mp (show (s-r)*b₁=0 by linarith)).resolve_left
    (sub_ne_zero.mpr hsr)

theorem base_form (ht : t ≠ s) (hsr : s ≠ r)
    (h : ∃ b₁ b₀ u v : ℝ, fit t s F b₁ b₀ u v)
    (h' : ∃ b₁ b₀ u v : ℝ, fit t r F b₁ b₀ u v)
    (hc : ∃ c d e : ℝ, 0 < c ∧ fixedPart t F c d e) :
    ∃ (κ : ℝ) (M : Cell), 0 < M.c ∧ baseForm t F κ M := by
  obtain ⟨b₁,b₀,u,v,he⟩ := h
  obtain ⟨_,_,_,_,he'⟩ := h'
  obtain ⟨c,d,e,hc,hf⟩ := hc
  have hzero := two_time_fit he he' hsr
  have hn := sub_ne_zero.mpr (Ne.symm ht)
  refine ⟨u/(s-t),⟨v/(s-t),b₀,c,d,e⟩,hc,?_⟩
  filter_upwards [he,hf] with x hx hx'
  have hA : (F x).a = v/(s-t) + u/(s-t)*x := by
    have hh := hx.2
    rw [hzero] at hh
    field_simp
    linarith
  have hB : (F x).b = b₀ := by rw [hx.1,hzero]; ring
  obtain ⟨hC,hD,hE⟩ := hx'
  rw [←hA,←hB,←hC,←hD,←hE]

end
end Column.Falling
