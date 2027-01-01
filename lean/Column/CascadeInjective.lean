-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CascadeSlope

@[expose] public section
namespace Column.Cascade
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {X : Type} {S : Submodule ℝ (X → ℝ)} {P Z : X → ℝ}
  {B : ℕ → (X → ℝ) →ₗ[ℝ] ℝ} {u v : X → ℝ} {a b k r : ℝ}

theorem Estimates.enclose (h : Estimates S P Z B) (hu : u ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x, |u x - amplitude P Z u * P x| ≤ ε * P x + a * Z x := by
  obtain ⟨k,a,hk,ha,hku⟩ := h.approx hu
    (show amplitude P Z u < amplitude P Z u + ε by linarith)
  obtain ⟨l,b,hl,hb,hlv⟩ := h.approx (S.neg_mem hu)
    (show amplitude P Z (-u) < -amplitude P Z u + ε by rw [h.negative hu]; linarith)
  refine ⟨a+b,add_nonneg ha hb,fun x => abs_le.mpr ?_⟩
  have hp := h.main x
  have hz := h.error x
  have h₁ := hku x
  have h₂ := hlv x
  rw [Pi.neg_apply] at h₂
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl.le hp,mul_nonneg ha hz]
  · linarith [mul_le_mul_of_nonneg_right hk.le hp,mul_nonneg hb hz]

theorem Estimates.vanish (h : Estimates S P Z B) (hu : u ∈ S) (he : amplitude P Z u = 0) :
    u = 0 := by
  funext x
  apply abs_eq_zero.mp
  by_contra hn
  have hx : 0 < |u x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
  obtain ⟨C,hC,hc⟩ := h.control x
  obtain ⟨ε,hε,hsmall⟩ := exists_between (show 0 < |u x| / C by positivity)
  obtain ⟨a,ha,hb⟩ := h.enclose hu hε
  simp only [he,zero_mul,sub_zero] at hb
  have hs := hc (ε⁻¹ • u) (S.smul_mem _ hu) (ε⁻¹*a) (by positivity) (fun y => by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hε)]
    apply (mul_le_mul_of_nonneg_left (hb y) (inv_pos.mpr hε).le).trans_eq
    rw [mul_add,← mul_assoc,inv_mul_cancel₀ hε.ne',one_mul,mul_assoc])
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hε),inv_mul_le_iff₀ hε] at hs
  exact (not_lt_of_ge hs) ((lt_div_iff₀ hC).mp hsmall)

theorem Estimates.unique (h : Estimates S P Z B) (hu : u ∈ S) (hv : v ∈ S)
    (he : amplitude P Z u = amplitude P Z v) : u = v := by
  have he' : amplitude P Z (u - (1:ℝ) • v) = 0 := by
    rw [h.linear hu hv,one_mul,he,sub_self]
  have ht := h.vanish (S.sub_mem hu (S.smul_mem _ hv)) he'
  rwa [one_smul,sub_eq_zero] at ht

theorem Estimates.multiple (h : Estimates S P Z B) (hu : u ∈ S) (hv : v ∈ S)
    (he : amplitude P Z v = 1) : u = amplitude P Z u • v := by
  apply sub_eq_zero.mp
  apply h.vanish (S.sub_mem hu (S.smul_mem _ hv))
  rw [h.linear hu hv,he,mul_one,sub_self]

end
end Column.Cascade
