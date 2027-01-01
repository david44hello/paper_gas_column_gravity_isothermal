-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Physical
public import Column.Slices
public import Column.Exchange

@[expose] public section
namespace Column.Versions
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

def forward (g : ℝ) (q : Launch) (u : ℝ) : Phase :=
  (((q.2+u)/g, height g q.1.1 u),vel q.1.1 q.1.2.1 q.1.2.2 u)

def speed (g x : ℝ) (v : V) := sqrt ((v 0)^2 + 2*g*x)

def phaseTime (g : ℝ) (p : Phase) := speed g p.1.2 p.2 - p.2 0

def launch (g : ℝ) (p : Phase) : Launch :=
  ((speed g p.1.2 p.2,p.2 1,p.2 2),g*p.1.1-phaseTime g p)

def start (q : Launch) := max 0 (-q.2)

def endAt (T : ℝ) (q : Launch) := min (2*q.1.1) (T-q.2)

def fullEnd (q : Launch) := 2*q.1.1

def shrink (l r u : ℝ) (n : ℕ) (s : ℝ) :=
  u + ((l + (r-l)*s) - u) / ((n : ℝ)+1)

def smoothValue (B : Launch → ℝ → ℝ) (R : Launch → ℝ) (q : Launch) (u : ℝ) :=
  limsup (fun n : ℕ => ∫ s in Ioo (0:ℝ) 1,
    B q (shrink (start q) (R q) u n s)) atTop

def safe (S : Set Launch) (g : ℝ) (p : Phase) : Prop :=
  0 < p.1.2 → launch g p ∈ S

def matched (D : Set Phase) (p : Phase) : Prop :=
  (∀ᵐ w : V, (p.1,w) ∈ D) ∧
  ∀ᵐ w : V, ∀ᵐ σ ∂angular,
    (p.1,vPost p.2 w σ.val) ∈ D ∧ (p.1,wPost p.2 w σ.val) ∈ D

@[fun_prop] theorem forward_meas (g : ℝ) :
    Measurable (Function.uncurry (forward g)) := by
  unfold Function.uncurry forward
  refine Measurable.prodMk (by unfold height; fun_prop) ?_
  exact velocity_map.measurable.comp
    ((measurable_fst.fst.fst.sub measurable_snd).prodMk measurable_fst.fst.snd)

@[fun_prop] theorem phaseTime_meas (g : ℝ) : Measurable (phaseTime g) := by
  unfold phaseTime speed
  fun_prop

@[fun_prop] theorem launch_meas (g : ℝ) : Measurable (launch g) := by
  unfold launch speed
  fun_prop

@[fun_prop] theorem start_meas : Measurable start := by unfold start; fun_prop
@[fun_prop] theorem endAt_meas (T : ℝ) : Measurable (endAt T) := by unfold endAt; fun_prop
@[fun_prop] theorem fullEnd_meas : Measurable fullEnd := by unfold fullEnd; fun_prop

theorem lift_inverse {g : ℝ} (hg : 0 < g) (q : Launch) (ha : 0 < q.1.1) (u : ℝ) :
    launch g (forward g q u) = q ∧ phaseTime g (forward g q u) = u := by
  rcases q with ⟨⟨a,y,z⟩,d⟩
  change 0 < a at ha
  have h : speed g (height g a u) (vel a y z u) = a := by
    change sqrt ((a-u)^2+2*g*(u*(2*a-u)/(2*g))) = a
    rw [show (a-u)^2+2*g*(u*(2*a-u)/(2*g)) = a^2 by field_simp; ring,
      Real.sqrt_sq ha.le]
  have ht : phaseTime g (forward g ((a,y,z),d) u) = u := by
    change speed g (height g a u) (vel a y z u) - (a-u) = u
    rw [h,sub_sub_cancel]
  refine ⟨?_,ht⟩
  unfold launch
  rw [ht]
  change ((speed g (height g a u) (vel a y z u),y,z),g*((d+u)/g)-u) = _
  rw [h,mul_div_cancel₀ _ hg.ne',add_sub_cancel_right]

theorem phase_inverse {g : ℝ} (hg : 0 < g) (p : Phase) (hx : 0 ≤ p.1.2) :
    forward g (launch g p) (phaseTime g p) = p := by
  rcases p with ⟨⟨t,x⟩,v⟩
  change 0 ≤ x at hx
  have hs : speed g x v ^ 2 = (v 0)^2 + 2*g*x := Real.sq_sqrt (by positivity)
  let a := speed g x v
  let u := a - v 0
  change (( (g*t-u+u)/g,height g a u),vel a (v 1) (v 2) u) = ((t,x),v)
  rw [sub_add_cancel,mul_div_cancel_left₀ _ hg.ne']
  have hh : height g a u = x := by
    unfold height u a
    field_simp
    nlinarith only [hs]
  rw [hh]
  congr 1
  unfold vel u
  rw [sub_sub_cancel]
  ext i
  fin_cases i <;> rfl

theorem in_flight {g : ℝ} (hg : 0 < g) (p : Phase) (hx : 0 < p.1.2) :
    0 < (launch g p).1.1 ∧ phaseTime g p ∈ Ioo 0 (2*(launch g p).1.1) := by
  have hs : |p.2 0| < speed g p.1.2 p.2 := by
    rw [speed,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hs
  unfold launch phaseTime
  dsimp only
  exact ⟨(abs_nonneg _).trans_lt hs,sub_pos.mpr h₂,by linarith⟩

end
end Column.Versions
