-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Majorants

@[expose] public section
namespace Column.Rates
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ m p Q k : ℝ}

theorem above (hg : 0 < g) (hθ : 0 < θ) (hs : Pointwise f g θ m p Q)
    (hk : 0 < k) (hk' : k < p-5) (hQ : Q < 5+k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      moment f g θ m t (momentWeight k) ≤ ENNReal.ofReal (C * t^(-(p-5-k))) := by
  obtain ⟨q,hq,hq'⟩ := exists_between
    (show max 5 Q < 5+k from max_lt (by linarith) hQ)
  have hqq := (le_max_left _ _).trans_lt hq
  obtain ⟨A,hA,ha⟩ := hs.single q hq (by linarith)
  obtain ⟨B,hB,hb⟩ := profile_integral hg hθ (by linarith : 0 ≤ q)
    (by linarith : 0 < p-q) (by linarith : 5+k-q < p-q)
  refine ⟨A*B,by positivity,fun t ht => ?_⟩
  have h := ((hb t ht).mul hA.le).bound_enn hg (ha t ht)
  rwa [scale,ite_eq_left (by linarith : 0 < 5+k-q),show 5+k-q-(p-q) = -(p-5-k) by ring,
    ← mul_assoc] at h

theorem light_mass (hg : 0 < g) (hθ : 0 < θ) (hp : 6 < p) (hs : Pointwise f g θ m p Q)
    (hQ : Q < 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      moment f g θ m t (momentWeight 0) ≤ ENNReal.ofReal (C * t^(-(p-5))) := by
  obtain ⟨q,hq,hq'⟩ := exists_between (show max 4 Q < 5 from max_lt (by norm_num) hQ)
  have hqq := (le_max_left _ _).trans_lt hq
  obtain ⟨s,h₁,h₂⟩ := exists_between (show 5 < p by linarith)
  obtain ⟨A,hA,ha⟩ := hs.light hQ q s hq hq' h₁ h₂
  obtain ⟨B,hB,hb⟩ := profile_integral hg hθ (by linarith : 0 ≤ q)
    (by linarith : 0 < p-q) (by linarith : 5+0-q < p-q)
  obtain ⟨D,hD,hd⟩ := profile_integral hg hθ (by linarith : 0 ≤ s)
    (by linarith : 0 < p-5) (by linarith : 5+0-s < p-5)
  refine ⟨A*(B+D),by positivity,fun t ht => ?_⟩
  have h := (((hb t ht).add hg (hd t ht)).mul hA.le).bound_enn hg (ha t ht)
  have h₃ : scale (5+0-q) (p-q) t = t^(-(p-5)) := by
    rw [scale,ite_eq_left (by linarith : 0 < 5+0-q)]
    congr 1
    ring
  have h₄ : scale (5+0-s) (p-5) t = t^(-(p-5)) := by
    rw [scale,ite_eq_right (by linarith : ¬ 0 < 5+0-s),ite_eq_right (by linarith : 5+0-s ≠ 0)]
  rwa [h₃,h₄,← add_mul,← mul_assoc] at h

theorem correction_bound (p : ℝ) (hk : 0 ≤ k) (hle : 5+k ≤ Q) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 2 ≤ t →
      0 < correction Q t ∧ correction Q t * t^(-(p-Q)) ≤ D * scale (5+k-Q) (p-Q) t := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  let D := 1/log 2 + 2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,fun t ht => ?_⟩
  have ht' : 0 < t := by linarith
  have hlog := log_le_log (by norm_num : (0:ℝ) < 2) ht
  have hbig : 1 ≤ 1/log 2 * log t := by
    calc
      (1:ℝ) = 1/log 2 * log 2 := (div_mul_cancel₀ _ hl.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hlog' : log (1+t) ≤ 2*log t := by
    have hlt := log_le_log (by positivity : 0 < 1+t) (by nlinarith : 1+t ≤ t^2)
    simpa [Real.log_pow] using hlt
  have hpos := log_pos (show 1 < 1+t by linarith)
  have hc : correction Q t ≤ D*log t := by
    unfold correction D
    rw [add_mul]
    split <;> linarith
  refine ⟨by unfold correction; split <;> positivity,?_⟩
  rw [scale,ite_eq_right (by linarith : ¬ 0 < 5+k-Q)]
  split
  · rw [mul_left_comm D, mul_comm (t^(-(p-Q)))]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · rename_i hn
    have hne : Q ≠ 5 := by intro e; apply hn; linarith
    rw [correction,ite_eq_right hne]
    exact mul_le_mul_of_nonneg_right (by unfold D; linarith [show 0 < 1/log 2 by positivity])
      (by positivity)

theorem heavy_moment (hg : 0 < g) (hθ : 0 < θ) (hs : Pointwise f g θ m p Q)
    (hk : 0 ≤ k) (hle : 5+k ≤ Q) (hQ : Q < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      moment f g θ m t (momentWeight k) ≤ ENNReal.ofReal (C * scale (5+k-Q) (p-Q) t) := by
  obtain ⟨q,hq,hq',A,hA,ha⟩ := hs.heavy (by linarith)
  obtain ⟨B,hB,hb⟩ := profile_integral hg hθ (by linarith : 0 ≤ Q)
    (sub_pos.mpr hQ) (by linarith : 5+k-Q < p-Q)
  obtain ⟨D,hD,hd⟩ := profile_integral hg hθ (by linarith : 0 ≤ q)
    (sub_pos.mpr hQ) (by linarith : 5+k-q < p-Q)
  obtain ⟨L,hL,hl⟩ := correction_bound p hk hle
  refine ⟨A*(B+D*L),by positivity,fun t ht => ?_⟩
  obtain ⟨hc,hc'⟩ := hl t ht
  have h := (((hb t ht).add hg ((hd t ht).mul hc.le)).mul hA.le).bound_enn hg (ha t ht)
  have he : scale (5+k-q) (p-Q) t = t^(-(p-Q)) := by
    rw [scale,ite_eq_right (by linarith : ¬ 0 < 5+k-q),ite_eq_right (by linarith : 5+k-q ≠ 0)]
  rw [he,mul_left_comm (correction Q t)] at h
  rw [mul_assoc,add_mul,mul_assoc D]
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc' hD.le)) hA.le))

end
end Column.Rates
