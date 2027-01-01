-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandSup

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

open Versions
variable {f : Gas} {α p m q c : ℝ}

/-- The weighted supremum conclusion of Theorem 6.1(ii). At q = p
the exponent is zero, giving a positive constant even at time zero. -/
theorem local_peak (hf : ∀ S : ℝ, 0 < S → ∃ P, Local S α p P f)
    (hp : 6 < p) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hH : entropy f m 0 ≠ ⊤)
    (hq : 0 ≤ q) (hqp : q ≤ p) (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1^2+v 2^2 ≤ 1 →
      c*(1+2*energy 1 x v)^(-p/2) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      C*(max 1 t)^(-(p-q)) ≤ (supError f 1 1 m t q).toReal ∧ supError f 1 1 m t q < ⊤ := by
  obtain ⟨d,hd,h⟩ := power_cut (by linarith : 0 < p) hc hm
  obtain ⟨N,hcut⟩ := eventually_atTop.1 h
  obtain ⟨L,hL,hD,hN⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (lossBudget f m 4)).and (eventually_ge_atTop N))).exists
  have hLp := zero_lt_one.trans_le hL
  refine ⟨d*L^(-(p-q))/24,by positivity,fun t ht => ?_⟩
  let R := max (1:ℝ) t
  let A := L*R
  have hr : 1 ≤ R := le_max_left _ _
  have hr' := zero_lt_one.trans_le hr
  have hla : L ≤ A := le_mul_of_one_le_right hLp.le hr
  have hA := hL.trans hla
  have ha' : 0 < A := hLp.trans_le hla
  let l := d*A^(-p)
  have hl : 0 < l := by unfold l; positivity
  have hband := hcut A (hN.trans hla)
  have htime : t*lossBudget f m 4 ≤ (4-3)*A := by
    have hx := mul_le_mul (le_max_right (1:ℝ) t) hD
      (lossBudget_nn f m (by norm_num)) hr'.le
    exact hx.trans_eq (by change R*L = (4-3)*(L*R); ring)
  have hinit : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, horizontal 1 v → energy 1 x v ∈ shellBand A →
      exp 4*l ≤ f 0 x v := by
    filter_upwards [h₀] with x hx hx'
    filter_upwards [hx hx'] with v hv hhor he
    exact (hband _ he).2.trans (hv (by linarith only [horizontal_bound hhor]))
  obtain ⟨hlow,-⟩ := band_local (K := 4) (b := fun _ => l) hf ht hp ha hm hH hA
    ⟨zero_lt_one,hA⟩ (by norm_num) hl (fun _ => hl) measurable_const (Or.inl rfl)
    (fun _ _ => le_rfl) (fun e he => (hband e he).1) htime hinit
  obtain ⟨hpeak,hfin⟩ := local_peak_norm hf hp ht hm hq hqp hA hlow
  have heq : A^q*l = d*L^(-(p-q))*R^(-(p-q)) := by
    unfold l
    rw [mul_left_comm,← Real.rpow_add ha',show q + -p = -(p-q) by ring]
    rw [mul_assoc,← Real.mul_rpow hLp.le hr'.le]
  rw [heq] at hpeak
  refine ⟨?_,hfin⟩
  rw [div_mul_eq_mul_div,div_le_iff₀' (by norm_num : (0:ℝ) < 24)]
  exact hpeak

end
end Column.HTheorem
