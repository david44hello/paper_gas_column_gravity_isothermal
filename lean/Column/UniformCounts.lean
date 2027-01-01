-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PartialCounts

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {I : Set ℝ} {f : Gas} {b : Factor} {g L C H κ : ℝ}

theorem Control.entropy_finite (h : Control I f b g L C H) :
    entropyLoss I f b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.entropy

theorem Control.crossing_finite (h : Control I f b g L C H) (hκ : κ ∈ Ioc (0:ℝ) 1) :
    passing I f g κ ≠ ⊤ := by
  have hv := change_finite h.toAdmissible g κ h.finite h.entropy_finite
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hv⟩)) (h.crossings κ hκ)

theorem Control.crossing_real (h : Control I f b g L C H)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hκ : κ ∈ Ioc (0:ℝ) 1) :
    (passing I f g κ).toReal ≤ C * (L / sqrt κ + (variation I f b g κ).toReal) := by
  have hv := change_finite h.toAdmissible g κ h.finite h.entropy_finite
  have ha := ENNReal.ofReal_ne_top (r := L / sqrt κ)
  have ht := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
    (ENNReal.add_ne_top.mpr ⟨ha,hv⟩)
  have hh := ENNReal.toReal_mono ht (h.crossings κ hκ)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_add ha hv,ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (div_nonneg hL (sqrt_nonneg _))] at hh

theorem quarter (hκ : κ ∈ Ioc (0:ℝ) 1) : κ/4 ∈ Ioc (0:ℝ) 1 :=
  ⟨by linarith [hκ.1], by linarith [hκ.2]⟩

def fraction : ℝ := (angular cap).toReal

theorem fraction_pos : 0 < fraction :=
  ENNReal.toReal_pos cap_pos.ne' (measure_ne_top _ _)

def multiplier (C : ℝ) := (8*C+2)/fraction + 1

theorem multiplier_pos (hC : 0 ≤ C) : 0 < multiplier C := by
  have := fraction_pos
  unfold multiplier
  positivity

private theorem combine {n a k v s d : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h₁ : n ≤ 2*a+k) (h₂ : fraction*a ≤ 2*v+k)
    (h₃ : v ≤ C*(2*s+d)) (hk : k ≤ d) :
    n ≤ multiplier C * (s+d) := by
  have hh : fraction*a ≤ (4*C+1)*(s+d) := by
    linarith only [h₂,h₃,hk,mul_nonneg hC hd,hs]
  have hu : 2*a ≤ ((8*C+2)/fraction)*(s+d) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ fraction_pos]
    linarith only [hh]
  unfold multiplier
  linarith only [hu,h₁,hk,hs]

theorem one_step (h : Control I f b g L C H) (hg : 0 < g)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hκ : κ ∈ Ioc (0:ℝ) 1) :
    (number I f b g κ).toReal ≤
      multiplier C * (L / sqrt κ + (variation I f b g (κ/4)).toReal) := by
  have h4 := quarter hκ
  have hcross := h.crossing_real hC hL h4
  have hscale : L / sqrt (κ/4) = 2*(L / sqrt κ) := by
    rw [Real.sqrt_div hκ.1.le,show sqrt 4 = 2 by norm_num]
    have hpos := Real.sqrt_pos.mpr hκ.1
    field_simp
  rw [hscale] at hcross
  exact combine hC (by positivity) ENNReal.toReal_nonneg
    (count_real h.toAdmissible g κ h.finite h.entropy_finite)
    (incoming_real h.toAdmissible hg h.finite h.entropy_finite (h.crossing_finite h4))
    hcross (ENNReal.toReal_mono
      (change_finite h.toAdmissible _ _ h.finite h.entropy_finite)
      (change_mono I f b g (show κ/4 ≤ κ by linarith [hκ.1])))

end
end Column.Mirror
