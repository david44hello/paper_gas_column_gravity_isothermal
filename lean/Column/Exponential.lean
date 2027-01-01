-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HotEstimates

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ α p S m : ℝ}

theorem exp_small {A K : ℝ} (hA : 0 < A) (hK : 0 < K) :
    ∀ᶠ U : ℝ in atTop, A * exp (-U) ≤ K/2 := by
  filter_upwards [eventually_ge_atTop (-log (K/2/A))] with U hU
  rw [mul_comm, ← le_div_iff₀ hA, ← Real.le_log_iff_exp_le (by positivity)]
  linarith

/-- A band with radius L times the speed scale admits the prescribed
number of contacts, and has enough volume to absorb a constant. -/
theorem volume_and_count {g H L R U t : ℝ} (hg : 0 < g) (hH : 0 < H)
    (hL : 1 ≤ L) (hR : 1 ≤ R) (hu : 1 ≤ U) (ht : U*R=t)
    (hvol : g/H^2 ≤ R) :
    1 ≤ (L*R)^3 * H^2 / g ∧ g*t-L*R ≤ (⌈g*U⌉₊:ℝ) * (4*(L*R)) := by
  have hR' : 0 < R := by linarith
  have hLR : R ≤ L*R := le_mul_of_one_le_left hR'.le hL
  have h₁ : 1 ≤ L*R := hR.trans hLR
  constructor
  · rw [one_le_div hg]
    apply (div_le_iff₀ (by positivity : 0 < H^2)).mp
    exact hvol.trans (hLR.trans (le_self_pow₀ h₁ (by decide : (3:ℕ) ≠ 0)))
  · refine le_trans (sub_le_self _ (by linarith : 0 ≤ L*R)) ?_
    rw [← ht, ← mul_assoc]
    exact mul_le_mul (Nat.le_ceil _) (by linarith) hR'.le (by positivity)

theorem hot_band {k β C D L R U c : ℝ} {W : ℝ → ℝ}
    (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    (hc : 0 < c) (hk : 0 < k) (hC : 0 < C)
    (hβ : β < 1/θ) (hL : D+1 ≤ (1/θ-β)*(2*L^2))
    (hU : 1 ≤ U) (hscale : U ≤ R^2) (hpow : (R^2)^(k/2) = U)
    (hs : (m*g/θ*(2*π*θ)^(-(3:ℝ)/2)) * exp (-U) ≤ survival g p S*c/2)
    (hb : exp (-D*U) ≤ bounce g α p S ^ ⌈g*U⌉₊)
    (E : ℝ) (hl : 2*(L*R)^2 ≤ E) (hu : E ≤ 6*(L*R)^2)
    (hW : W E ≤ β*E) (hW' : W E ≤ C*E^(k/2)) :
    survival g p S*c/2 * exp (-(D+C*(6*L^2)^(k/2))*U) ≤
      survival g p S * bounce g α p S ^ ⌈g*U⌉₊ * (c * exp (-W E)) -
        barometric m g θ E := by
  have hg := hf.gravity
  have hθ := hf.temp
  have hS : 0 < survival g p S := exp_pos _
  have he : 0 ≤ E := by nlinarith [sq_nonneg (L*R)]
  have h₁ : (D+1)*U ≤ (1/θ-β)*E := by
    calc
      _ ≤ (1/θ-β)*(2*L^2)*U := mul_le_mul_of_nonneg_right hL (by linarith)
      _ ≤ (1/θ-β)*(2*L^2)*R^2 :=
        mul_le_mul_of_nonneg_left hscale (mul_nonneg (by linarith) (by positivity))
      _ = (1/θ-β)*(2*(L*R)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by linarith)
  have h₂ : W E ≤ C*(6*L^2)^(k/2)*U := by
    calc
      _ ≤ C*E^(k/2) := hW'
      _ ≤ C*(6*L^2*R^2)^(k/2) := by
        exact mul_le_mul_of_nonneg_left
          (rpow_le_rpow he (by convert hu using 1; ring) (by positivity)) hC.le
      _ = _ := by rw [mul_rpow (by positivity) (by positivity), hpow, mul_assoc]
  unfold barometric
  refine le_trans (hot_gap (by positivity) (by positivity) hs h₁ hW h₂ hb) ?_
  exact le_of_eq (by ring)

theorem tail_lower (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    (ha : α < 1) {H c β C k : ℝ} (hH : 0 < H) (hc : 0 < c)
    (hβ : β < 1/θ) (hC : 0 < C) (hk : 0 < k) (hk' : k ≤ 2)
    {W : ℝ → ℝ} (hw : ∀ᶠ E : ℝ in atTop, W E ≤ β*E ∧ W E ≤ C*E^(k/2))
    (h₀ : BandFloor f g H (fun E => c * exp (-W E))) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ t : ℝ in atTop,
      ENNReal.ofReal (exp (-C' * t^(k/(1+k)))) ≤ distance f g θ m t := by
  have hg := hf.gravity
  have hθ := hf.temp
  have hS : 0 < survival g p S := exp_pos _
  have hK : 0 < survival g p S*c := mul_pos hS hc
  have hB : 0 < bounce g α p S := mul_pos hS (sub_pos.mpr ha)
  obtain ⟨D,hD,hb⟩ := budget ⟨hB, (bounce_range hf).2⟩ hg
  obtain ⟨L,hL,hgap⟩ := choose_scale hβ D
  obtain ⟨E₀,hE₀⟩ := eventually_atTop.1 hw
  let A := m*g/θ*(2*π*θ)^(-(3:ℝ)/2)
  have hA : 0 < A := by unfold A; positivity
  let J := C*(6*L^2)^(k/2)
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨D+J+1, by linarith, ?_⟩
  have hu := tendsto_rpow_atTop (show 0 < k/(1+k) by positivity)
  have hr := tendsto_rpow_atTop (show 0 < 1/(1+k) by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ), hr.eventually (eventually_ge_atTop H),
    hr.eventually (eventually_ge_atTop (g/H^2)), hr.eventually (eventually_ge_atTop E₀),
    hu.eventually (exp_small hA hK), hu.eventually (exp_small zero_lt_one hK)]
    with t ht hmin hvol hbig hM hs
  let R := t^(1/(1+k))
  let U := t^(k/(1+k))
  obtain ⟨hR, hU, htime, hscale, hpow⟩ := scales hk hk' ht
  have hLR : R ≤ L*R := le_mul_of_one_le_left (by unfold R; positivity) hL
  have hR' : 1 ≤ L*R := hR.trans hLR
  obtain ⟨hV,hn⟩ := volume_and_count hg hH hL hR hU htime hvol
  let B := survival g p S*c/2 * exp (-(D+J)*U)
  have hBp : 0 < B := by unfold B; positivity
  have hcmp : exp (-(D+J+1)*U) ≤ B*(L*R)^3*H^2/g := by
    calc
      _ = 1*exp (-U)*exp (-(D+J)*U) := by rw [one_mul, ← exp_add]; congr 1; ring
      _ ≤ B := mul_le_mul_of_nonneg_right hs (exp_pos _).le
      _ ≤ B*((L*R)^3*H^2/g) := le_mul_of_one_le_right hBp.le hV
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal hcmp).trans ?_
  apply band_lower hf h₀ (fun _ _ => by positivity) (by linarith) hR' hH
    (le_trans hmin hLR) hBp.le ⌈g*U⌉₊ hn
  intro E hl he
  have he₀ : E₀ ≤ E := by
    have hbig' : E₀ ≤ R := hbig
    nlinarith
  exact hot_band hf hm hc hk hC hβ hgap hU hscale hpow hM (hb U hU) E hl he
    (hE₀ E he₀).1 (hE₀ E he₀).2

end
end Column
