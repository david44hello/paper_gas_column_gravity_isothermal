-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BounceError

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {f : Gas} {m α p P Q ε R T a y z d : ℝ}

def contacts (f : Gas) (m a : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, d => contacts f m a k (d-2*a) + fluxError f m d

theorem contacts_pos (f : Gas) (m a : ℝ) (k : ℕ) (d : ℝ) : 0 ≤ contacts f m a k d := by
  induction k generalizing d with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg (ih _) (abs_nonneg _)

def growth (f : Gas) (m a y z T ε d : ℝ) :=
  T ≤ d → ∀ r ∈ Icc (0:ℝ) (2*a),
    deviation f m a y z d r ≤ deviation f m a y z d 0 + ε

def good (f : Gas) (m α p P Q a y z T ε : ℝ) :=
  ∀ᵐ d : ℝ, onTrace f p P a y z d ∧ onTrace (equilibrium m 1 1) p Q a y z d ∧
    Wall f 1 1 α a y z d ∧ growth f m a y z T ε d

theorem starting (hf : Solution f 1 1 α p) (hp : onTrace f p P a y z d)
    (hd : 0 ≤ d) {u : ℝ} (hu : u ∈ Icc 0 (2*a)) :
    traceVal f 1 a y z d u ≤ P := by
  have h1 : 1 ≤ (1+2*shell a y z)^(p/2) := Real.one_le_rpow
    (le_add_of_nonneg_right (by unfold shell; positivity)) (by linarith [hf.power])
  exact (le_mul_of_one_le_left (hf.nonneg _ _ _) h1).trans (hp hd u hu)

theorem back (hf : Solution f 1 1 α p) (hm : 0 < m)
    (ha : 0 < a) (hT : 0 < T) (he : 0 < ε)
    (hg : good f m α p P Q a y z T ε) (k : ℕ) :
    ∀ᵐ d : ℝ, T+k*(2*a) ≤ d → ∀ u ∈ Icc 0 (2*a),
      deviation f m a y z d u ≤
        (1-α)^k*(P+Q) + (k:ℝ)*ε + contacts f m a k d := by
  have hM := equilibrium_solution one_pos one_pos hm hf.accommodation hf.power
  induction k with
  | zero =>
    filter_upwards [hg] with d hd h u hu
    have hd' : 0 ≤ d := (show 0 ≤ T+(0:ℕ)*(2*a) by positivity).trans h
    simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,one_mul,contacts]
    rw [deviation,← equilibrium_trace one_pos m 1 a y z d u]
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero,zero_sub,abs_neg]
    rw [abs_of_nonneg (show 0 ≤ traceVal f 1 a y z d u from hf.nonneg _ _ _),
      abs_of_nonneg (show 0 ≤ traceVal (equilibrium m 1 1) 1 a y z d u from
        hM.nonneg ((d+u)/1) (height 1 a u) (vel a y z u))]
    exact add_le_add (starting hf hd.1 hd' hu) (starting hM hd.2.1 hd' hu)
  | succ k ih =>
    filter_upwards [hg,(measurePreserving_sub_right volume (2*a)).quasiMeasurePreserving.ae ih]
      with d hd prev h u hu
    rw [Nat.cast_succ] at h ⊢
    have hTd : T ≤ d := by exact (le_add_of_nonneg_right (by positivity)).trans h
    have hprev := prev (by linarith) (2*a) ⟨by positivity,le_rfl⟩
    have hw := wall_error hf.accommodation hm (hT.trans_le hTd) hd.2.2.1
    refine (hd.2.2.2 hTd u hu).trans ((add_le_add_left hw ε).trans ?_)
    have hα := hf.accommodation.1
    have hh := mul_le_mul_of_nonneg_left hprev (sub_nonneg.mpr hf.accommodation.2)
    rw [contacts,pow_succ]
    linarith only [hh,mul_nonneg hα.le (contacts_pos f m a k (d-2*a)),
      mul_nonneg hα.le (show 0 ≤ (k:ℝ)*ε by positivity)]

theorem late_return (hf : Solution f 1 1 α p) (hm : 0 < m)
    (hP : ∀ t : ℝ, OnInterval t α p P f)
    (hQ : ∀ t : ℝ, OnInterval t α p Q (equilibrium m 1 1))
    (h : flightGrowth f m) (hR : 1 ≤ R) (hε : 0 < ε) (k : ℕ) :
    ∃ T : ℝ, 0 < T ∧
      ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, 1+2*shell a y z ≤ R^2 →
      ∀ᵐ d : ℝ, ∀ u ∈ Icc 0 (2*a), T ≤ d+u →
        deviation f m a y z d u ≤ (1-α)^k*(P+Q) + (k:ℝ)*ε + contacts f m a k d := by
  obtain ⟨T,hT,hg⟩ := h R hR ε hε
  have hR' : 0 < R := by linarith
  refine ⟨T+(k+1)*(2*R),by positivity,?_⟩
  filter_upwards [hg,hf.equation,all_traces hP,all_traces hQ] with a ha ha' haP haQ ha0
  filter_upwards [ha ha0,ha' ha0,haP ha0,haQ ha0] with y hy hy' hyP hyQ
  filter_upwards [hy,hy',hyP,hyQ] with z hz hz' hzP hzQ he
  have haR : a ≤ R := by
    unfold shell at he
    nlinarith [sq_nonneg y,sq_nonneg z]
  have hs : good f m α p P Q a y z T ε := by
    filter_upwards [hz he,hz',hzP,hzQ] with d h1 h2 h3 h4
    exact ⟨h3,h4,h2.2,h1⟩
  filter_upwards [back hf hm ha0 hT hε hs k] with d hd u hu ht
  exact hd (by nlinarith [hu.2,mul_le_mul_of_nonneg_left haR (Nat.cast_nonneg (α := ℝ) k)]) u hu

theorem contacts_bound (hf : Solution f 1 1 α p) (hm : 0 < m)
    (h : flightGrowth f m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ R : ℝ, 1 ≤ R → ∃ T : ℝ, 0 < T ∧
      ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, 1+2*shell a y z ≤ R^2 →
      ∀ᵐ d : ℝ, ∀ u ∈ Icc 0 (2*a), T ≤ d+u →
        deviation f m a y z d u ≤ δ + contacts f m a k d := by
  obtain ⟨P,_,hP⟩ := all_intervals hf
  obtain ⟨Q,_,hQ⟩ := all_intervals
    (equilibrium_solution one_pos one_pos hm hf.accommodation hf.power)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hf.accommodation.2)
    (sub_lt_self (1:ℝ) hf.accommodation.1)
  have hm' : Tendsto (fun k : ℕ => (1-α)^k*(P+Q)) atTop (𝓝 0) := by
    simpa using hp.mul_const (P+Q)
  obtain ⟨k,hk⟩ := (hm'.eventually (gt_mem_nhds (half_pos hδ))).exists
  refine ⟨k, fun R hR => ?_⟩
  let ε := δ/2/(k+1:ℝ)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨T,hT,hg⟩ := late_return hf hm hP hQ h hR he k
  have hsmall : (1-α)^k*(P+Q)+k*ε ≤ δ := by
    have hh : ε*((k:ℝ)+1) = δ/2 := div_mul_cancel₀ _ (by positivity)
    change (1-α)^k*(P+Q) < δ/2 at hk
    linarith only [he,hh,hk]
  refine ⟨T,hT,?_⟩
  filter_upwards [hg] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz hE
  filter_upwards [hz hE] with d hd u hu ht
  exact (hd u hu ht).trans (add_le_add_left hsmall _)

end
end Column.WallDecay
