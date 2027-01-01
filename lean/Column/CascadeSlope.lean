-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CascadeMeans

@[expose] public section
namespace Column.Cascade
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {X : Type} {S : Submodule ℝ (X → ℝ)} {P Z : X → ℝ}
  {B : ℕ → (X → ℝ) →ₗ[ℝ] ℝ} {u v : X → ℝ} {a b k r : ℝ}

/-- Shrink an upper comparison when the means fall short frequently.
The improvement from spread must be independent of the error coefficient. -/
theorem Estimates.high_means (h : Estimates S P Z B) (hu : u ∈ S)
    (hr : r < amplitude P Z u) : ∀ᶠ n in atTop, r < B n u := by
  by_contra hn
  have hf : ∃ᶠ n in atTop, ¬ r < B n u := not_eventually.mp hn
  obtain ⟨δ,hδ,hs⟩ := h.spread _ (sub_pos.mpr hr)
  obtain ⟨k,a,hk,ha,hx⟩ := h.approx hu (show amplitude P Z u < amplitude P Z u + δ by linarith)
  have hmin : amplitude P Z u ≤ k := csInf_le (h.lower hu) ⟨a,ha,hx⟩
  have hb : ∃ᶠ n in atTop, amplitude P Z u - r ≤ B n (k • P + a • Z - u) := by
    refine hf.mono (fun n he => ?_)
    have hz := mul_nonneg ha (h.error_mean n)
    simp only [map_sub,map_add,map_smul,h.normalized,smul_eq_mul,mul_one]
    linarith
  obtain ⟨b,hb',hb''⟩ := hs u hu k a ha hx hb
  have hm : amplitude P Z u ≤ k-δ := by
    refine csInf_le (h.lower hu) ⟨a+b,add_nonneg ha hb',fun x => ?_⟩
    have he := hb'' x
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
    linarith
  linarith

theorem Estimates.means (h : Estimates S P Z B) (hu : u ∈ S) :
    Tendsto (fun n => B n u) atTop (𝓝 (amplitude P Z u)) := by
  refine tendsto_order.mpr ⟨fun _ => h.high_means hu,?_⟩
  intro r hr
  obtain ⟨k,a,hk,_,ha⟩ := h.approx hu hr
  have hh := (tendsto_const_nhds (x := k)).add (h.thin.const_mul a)
  filter_upwards [hh.eventually (gt_mem_nhds (show k + a*0 < r by linarith))] with n hn
  exact (h.mean_bound n hu ha).trans_lt hn

theorem Estimates.linear (h : Estimates S P Z B) (hu : u ∈ S) (hv : v ∈ S) (k : ℝ) :
    amplitude P Z (u - k • v) = amplitude P Z u - k * amplitude P Z v := by
  apply tendsto_nhds_unique (h.means (S.sub_mem hu (S.smul_mem k hv)))
  simpa only [map_sub,map_smul,smul_eq_mul] using
    (h.means hu).sub ((h.means hv).const_mul k)

theorem Estimates.negative (h : Estimates S P Z B) (hu : u ∈ S) :
    amplitude P Z (-u) = -amplitude P Z u := by
  apply tendsto_nhds_unique (h.means (S.neg_mem hu))
  simpa only [map_neg] using (h.means hu).neg

end
end Column.Cascade
