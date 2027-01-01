-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LowControl

@[expose] public section
namespace Column.Weights
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {f : Gas} {m q : ℝ} {W : Weight}

def finiteOn (f : Gas) (m : ℝ) (W : Weight) :=
  ∀ t : ℝ, 0 ≤ t → ∃ B : ℝ, 0 < B ∧ controls f m W t B

theorem controls.increase {B C s t : ℝ} (hc : controls f m W t B)
    (hst : s ≤ t) (hBC : B ≤ C) : controls f m W s C := by
  intro u hu
  filter_upwards [hc u ⟨hu.1,hu.2.trans hst⟩] with z hz
  exact hz.trans hBC

theorem contract (hh : high f m W) (hl : low f m q) (hw : slow W q)
    (hfin : finiteOn f m W) :
    ∃ ρ C : ℝ, ρ ∈ Ioo (0:ℝ) 1 ∧ 0 < C ∧
      ∀ t B : ℝ, 0 < B → controls f m W t B → controls f m W t (ρ*B+C) := by
  obtain ⟨R,r,c,hR,hr,hc,h⟩ := hh
  obtain ⟨T,hT⟩ := eventually_atTop.1 (contract_low hl hw hR)
  obtain ⟨M,hM,hm⟩ := hfin (max 0 T) (le_max_left _ _)
  let ρ := max r (1/2:ℝ)
  have hρ : ρ ∈ Ioo (0:ℝ) 1 :=
    ⟨hr.1.trans_le (le_max_left _ _),max_lt hr.2 (by norm_num)⟩
  refine ⟨ρ,c+M,hρ,by positivity,?_⟩
  intro t B hB hb s hs
  rcases le_total s T with he|he
  · have hh := mul_pos hρ.1 hB
    exact hm.increase (he.trans (le_max_right _ _)) (by linarith) s ⟨hs.1,le_rfl⟩
  have hb' := hb.increase hs.2 le_rfl
  filter_upwards [h s hs.1 B hB hb',hT s he B hB hb'] with z hhi hlo
  rcases le_total R (radius z) with hz|hz
  · exact (hhi hz).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hB.le)
      (le_add_of_nonneg_right hM.le))
  exact (hlo hz).trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le).trans
    (le_add_of_nonneg_right (by positivity)))

/-- Descend from any finite a priori bound in steps of one. This gives
a uniform constant without taking real values of unbounded suprema. -/
theorem uniform_weight (hh : high f m W) (hl : low f m q) (hw : slow W q)
    (hfin : finiteOn f m W) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ᵐ z ∂space, W t (radius z)*error f m t z ≤ K := by
  obtain ⟨ρ,C,hρ,hC,h⟩ := contract hh hl hw hfin
  let K := (C+1)/(1-ρ)
  have hρ' := sub_pos.mpr hρ.2
  have hK : 0 < K := by unfold K; positivity
  have he : K*(1-ρ) = C+1 := div_mul_cancel₀ _ hρ'.ne'
  refine ⟨K,hK,fun t ht => ?_⟩
  suffices ha : controls f m W t K from ha t ⟨ht,le_rfl⟩
  obtain ⟨B,_,hb⟩ := hfin t ht
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have hs : controls f m W t (K+n) := hb.increase le_rfl (by linarith)
  clear hn
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    apply ih
    have hi := h t _ (by positivity) hs
    apply hi.increase le_rfl
    rw [Nat.cast_succ]
    nlinarith only [he,mul_pos hρ' (show 0 < (n:ℝ)+1 by positivity)]

end
end Column.Weights
