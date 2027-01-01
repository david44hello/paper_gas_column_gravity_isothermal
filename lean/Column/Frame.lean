-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Coordinates
public import Column.Slices

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- Parameters of a Maxwellian in logarithmic form. If the quadratic
coefficient is nonpositive the state is the vacuum. -/
structure Cell where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

def polynomial (M : Cell) (v : V) :=
  M.a + M.b * v 0 + M.d * v 1 + M.e * v 2 - M.c*‖v‖^2

def value (M : Cell) (v : V) :=
  if 0 < M.c then exp (polynomial M v) else 0

def cart (u : ℝ) (w : ℝ × ℝ) : V := !₂[u,w.1,w.2]

def frameMass (t : ℝ) (F : ℝ → Cell) : ℝ≥0∞ :=
  ∫⁻ x, (∫⁻ v : V, ENNReal.ofReal (value (F x) v)) ∂inAir t

def onLines (t : ℝ) (F : ℝ → Cell) (G : ℝ × V → ℝ) : Prop :=
  ∀ᵐ x ∂inAir t, ∀ᵐ v : V, value (F x) v = G (x-t*v 0,v)

def chord (t s x y : ℝ) := (y-x)/(s-t)

def compare (t s x y : ℝ) (F H : Cell) : Prop :=
  ∀ᵐ w : ℝ × ℝ, value F (cart (chord t s x y) w) =
    value H (cart (chord t s x y) w)

instance (t : ℝ) : SigmaFinite (inAir t) := by unfold inAir; infer_instance
instance (t : ℝ) : NeZero (inAir t) := by
  constructor
  intro h
  have e := congrArg (fun μ : Measure ℝ => μ univ) h
  simp [inAir,domain] at e

@[fun_prop] theorem cart_meas : Measurable (Function.uncurry cart) := velocity_map.measurable

theorem cart_sq (u : ℝ) (w : ℝ × ℝ) :
    ‖cart u w‖^2 = u^2+w.1^2+w.2^2 := by
  simpa only [cart,vel,sub_zero] using vel_sq u w.1 w.2 0

theorem horizontal_cont (M : Cell) (u : ℝ) :
    Continuous (fun w => value M (cart u w)) := by
  unfold value
  split
  · have he (w : ℝ × ℝ) : polynomial M (cart u w) =
        M.a+M.b*u+M.d*w.1+M.e*w.2-M.c*(u^2+w.1^2+w.2^2) := by
      rw [polynomial,cart_sq]
      rfl
    simp_rw [he]
    fun_prop
  · exact continuous_const

theorem compare_cell {t s x y : ℝ} {M N : Cell} (h : compare t s x y M N)
    (hm : 0 < M.c) (hs : t ≠ s) :
    M.c=N.c ∧ M.d=N.d ∧ M.e=N.e ∧
      (s-t)*(N.a-M.a) + (y-x)*(N.b-M.b) = 0 := by
  let u := chord t s x y
  have he : ∀ w, value M (cart u w) = value N (cart u w) :=
    congrFun (Measure.eq_of_ae_eq h (horizontal_cont _ _) (horizontal_cont _ _))
  have hn : 0 < N.c := by
    by_contra hh
    have hv := he (0,0)
    rw [value,ite_eq_left hm,value,ite_eq_right hh] at hv
    exact (exp_pos _).ne' hv
  have hpoly (a b : ℝ) :
      M.a+M.b*u+M.d*a+M.e*b-M.c*(u^2+a^2+b^2) =
      N.a+N.b*u+N.d*a+N.e*b-N.c*(u^2+a^2+b^2) := by
    have hv := he (a,b)
    rw [value,ite_eq_left hm,value,ite_eq_left hn,Real.exp_eq_exp,polynomial,polynomial,
      cart_sq] at hv
    exact hv
  have hbase := hpoly 0 0
  have h₁ := hpoly 1 0
  have h₂ := hpoly (-1) 0
  have h₃ := hpoly 0 1
  have hc : M.c=N.c := by linarith
  refine ⟨hc,by linarith,by linarith,?_⟩
  rw [hc] at hbase
  have ht : s-t ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have h₄ : N.a-M.a+u*(N.b-M.b)=0 := by linarith
  unfold u chord at h₄
  field_simp at h₄
  linarith

theorem choose_two {t : ℝ} {P : ℝ → Prop} (h : ∀ᵐ x ∂inAir t, P x) :
    ∃ x y : ℝ, x ≠ y ∧ P x ∧ P y := by
  obtain ⟨x,hx⟩ := h.exists
  have hn : ∀ᵐ y ∂inAir t, x ≠ y := ae_restrict_of_ae (by simp [ae_iff])
  obtain ⟨y,hy,hne⟩ := (h.and hn).exists
  exact ⟨x,y,hne,hx,hy⟩

end
end Column.Falling
