-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LocalCauchy

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Versions

def alongAE (P : ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ, P a y z d

theorem alongAE.all {ι : Type} [Countable ι] {P : ι → ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∀ i, alongAE (P i)) : alongAE (fun a y z d => ∀ i, P i a y z d) := by
  unfold alongAE at *
  filter_upwards [ae_all_iff.mpr h] with a ha ha'
  filter_upwards [ae_all_iff.mpr fun i => ha i ha'] with y hy
  filter_upwards [ae_all_iff.mpr hy] with z hz
  exact ae_all_iff.mpr hz

theorem alongAE.tail {N : ℕ} {P : ℕ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∀ n ≥ N, alongAE (P n)) :
    alongAE (fun a y z d => ∀ n ≥ N, P n a y z d) := by
  have hall := alongAE.all (P := fun n : Set.Ici N => P n.val) (fun n => h _ n.property)
  filter_upwards [hall] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd n hn
  exact hd ⟨n,hn⟩

variable {U : ℕ → History} {w : History} {T K ε : ℝ}

/-- Work with the entire part of each flight between departure and
the terminal time, in a strip containing the departure in its interior. -/
theorem closed_ray (hm : Measurable (Function.uncurry w)) (hc : regularFlights w T)
    (h : openBound w T K ε) :
    alongAE (fun a y z d => d ∈ Ioo (-T) 0 → shell a y z ≤ K →
      ∀ s ∈ Icc (0:ℝ) (2*a), d+s ≤ 0 → |ray w a y z d s| ≤ ε) := by
  filter_upwards [sweep hm h,hc] with a ha ha' ha₀
  filter_upwards [ha ha₀,ha' ha₀] with y hy hy'
  filter_upwards [hy,hy'] with z hz hz'
  filter_upwards [hz,hz'] with d hd hd' ht hE
  let r := min (2*a) (-d)
  have hr : 0 < r := lt_min (by positivity) (neg_pos.mpr ht.2)
  have hr₁ : r ≤ 2*a := min_le_left _ _
  have hr₂ : r ≤ -d := min_le_right _ _
  have hc' := hd' 0 r le_rfl hr.le hr₁ (by linarith [ht.1]) (by linarith)
  have hb : ∀ᵐ s : ℝ, s ∈ Ioo 0 r → |ray w a y z d s| ≤ ε := by
    filter_upwards [hd] with s hs hi
    exact hs ⟨hi.1,hi.2.trans_le hr₁⟩ ⟨by linarith [hi.1,ht.1],by linarith [hi.2]⟩ hE
  intro s hs hs'
  exact closed_bound hr hc'.abs hb s ⟨hs.1,le_min hs.2 (by linarith)⟩

theorem stripCauchy.closed_pairs (h : stripCauchy U) (hr : SequenceRegular U)
    (hT : 0 < T) (hK : 0 < K) (hε : 0 < ε) :
    ∃ N : ℕ, alongAE (fun a y z d => ∀ i ≥ N, ∀ j ≥ N, d ∈ Ioo (-T) 0 →
      shell a y z ≤ K → ∀ s ∈ Icc (0:ℝ) (2*a), d+s ≤ 0 →
      |ray (U i) a y z d s - ray (U j) a y z d s| ≤ ε) := by
  obtain ⟨N,hN⟩ := h.pairs hr hT hK hε
  let P (i j : ℕ) (a y z d : ℝ) := d ∈ Ioo (-T) 0 → shell a y z ≤ K →
    ∀ s ∈ Icc (0:ℝ) (2*a), d+s ≤ 0 → |ray (U i) a y z d s - ray (U j) a y z d s| ≤ ε
  have each (i : ℕ) (hi : N ≤ i) (j : ℕ) (hj : N ≤ j) : alongAE (P i j) := by
    obtain ⟨hm,hc,hb⟩ := hN i hi j hj
    have hsub : ∀ a y z d s, ray (U i-U j) a y z d s =
        ray (U i) a y z d s - ray (U j) a y z d s := fun _ _ _ _ _ => rfl
    simpa only [hsub,P] using closed_ray hm hc hb
  exact ⟨N,alongAE.tail (N := N) (P := fun i a y z d => ∀ j ≥ N, P i j a y z d)
    fun i hi => alongAE.tail (P := P i) (each i hi)⟩

theorem pointLimit_of_cauchy {b : ℕ → ℝ} (h : CauchySeq b) :
    Tendsto b atTop (𝓝 (limsup b atTop)) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete h
  rwa [hx.limsup_eq]

theorem stripCauchy.flight_limit (h : stripCauchy U) (hr : SequenceRegular U) :
    alongAE (fun a y z d => d < 0 → ∀ s ∈ Icc (0:ℝ) (2*a), d+s ≤ 0 →
      Tendsto (fun n => ray (U n) a y z d s) atTop (𝓝 (ray (pointLimit U) a y z d s))) := by
  have hN (k : ℕ) := h.closed_pairs hr (show 0 < (k:ℝ)+1 by positivity)
    (show 0 < (k:ℝ)+1 by positivity) (show 0 < 1/((k:ℝ)+1) by positivity)
  choose N hN using hN
  filter_upwards [alongAE.all hN] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd hd' s hs hs'
  apply pointLimit_of_cauchy (b := fun n => ray (U n) a y z d s)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨j,hj⟩ := exists_nat_gt (max (-d) (shell a y z))
  obtain ⟨hl,hE⟩ := max_lt_iff.mp hj
  have hj' : (j:ℝ) ≤ ((k+j:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left j k
  refine ⟨N (k+j),fun i hi l hl' => ?_⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (hd _ i hi l hl' ⟨by linarith,hd'⟩ (by linarith) s hs hs') ?_
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (show (k:ℝ) ≤ ((k+j:ℕ):ℝ) by exact_mod_cast Nat.le_add_right k j) _)) hk

end
end Column.Ancient
