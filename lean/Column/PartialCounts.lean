-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Cone
public import Column.Dyadic

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {b : Factor} {g κ : ℝ} {I : Set ℝ}

theorem total_bound (I : Set ℝ) (f : Gas) (b : Factor) (g κ : ℝ) :
    number I f b g κ ≤ allRate I f b := by
  apply lintegral_mono
  intro z
  simp only [cut]
  split_ifs <;> simp

theorem total_before (I : Set ℝ) (f : Gas) (b : Factor) (g κ : ℝ) :
    before I f b g κ ≤ allRate I f b := by
  apply lintegral_mono
  intro z
  simp only [first,cut]
  split_ifs <;> simp

theorem change_mono (I : Set ℝ) (f : Gas) (b : Factor) (g : ℝ) {l r : ℝ} (h : l ≤ r) :
    variation I f b g r ≤ variation I f b g l := by
  apply lintegral_mono
  intro z
  simp only [cut]
  split_ifs with h' h''
  · exact le_rfl
  · exact (h'' (h.trans h')).elim
  all_goals exact zero_le

theorem change_finite (h : Admissible f b) (g κ : ℝ)
    (ht : allRate I f b ≠ ⊤) (hd : entropyLoss I f b ≠ ⊤) :
    variation I f b g κ ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ht (total_bound _ _ _ _ _)),
     ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd⟩)
    (change_le h I g κ zero_lt_one)

theorem change_real (h : Admissible f b) (g κ : ℝ)
    (ht : allRate I f b ≠ ⊤) (hd : entropyLoss I f b ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    (variation I f b g κ).toReal ≤ ε * (number I f b g κ).toReal +
      (1/log (1+ε)) * (entropyLoss I f b).toReal := by
  have hN := ne_top_of_le_ne_top ht (total_bound I f b g κ)
  have ha := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ε)) hN
  have hb := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1/log (1+ε))) hd
  have hlog : 0 < log (1+ε) := Real.log_pos (by linarith)
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha,hb⟩) (change_le h I g κ hε)
  rwa [ENNReal.toReal_add ha hb, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/log (1+ε))] at hh

theorem incoming_real (h : Admissible f b) (hg : 0 < g)
    (ht : allRate I f b ≠ ⊤) (hd : entropyLoss I f b ≠ ⊤)
    (hp : passing I f g (κ/4) ≠ ⊤) :
    (angular cap).toReal * (before I f b g κ).toReal ≤
      2 * (passing I f g (κ/4)).toReal + (variation I f b g κ).toReal := by
  have ha := ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hp
  have hb := change_finite h g κ ht hd
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha,hb⟩) (cone_bound h hg I κ)
  simpa only [ENNReal.toReal_add ha hb, ENNReal.toReal_mul, ENNReal.toReal_ofNat] using hh

theorem count_real (h : Admissible f b) (g κ : ℝ)
    (ht : allRate I f b ≠ ⊤) (hd : entropyLoss I f b ≠ ⊤) :
    (number I f b g κ).toReal ≤
      2*(before I f b g κ).toReal + (variation I f b g κ).toReal := by
  have ha := ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
    (ne_top_of_le_ne_top ht (total_before I f b g κ))
  have hb := change_finite h g κ ht hd
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha,hb⟩) (count_before h I g κ)
  simpa only [ENNReal.toReal_add ha hb, ENNReal.toReal_mul, ENNReal.toReal_ofNat] using hh

end
end Column.Mirror
