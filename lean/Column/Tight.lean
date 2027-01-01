-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SoftTail

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {g m e₀ : ℝ} {f : Gas}

theorem split_time {t : ℝ} {i : ℕ} (hi : (i:ℝ)+1 < t) :
    ∃ j : ℕ, i < j ∧ ∃ δ ∈ Ico (0:ℝ) 1, t = j + δ := by
  have ht : 0 ≤ t := by linarith [(Nat.cast_nonneg (α := ℝ) i)]
  have hlow := Nat.floor_le ht
  have hhigh := Nat.lt_floor_add_one t
  have hlt : (i:ℝ) < ⌊t⌋₊ := by linarith
  exact ⟨⌊t⌋₊,by exact_mod_cast hlt, t-⌊t⌋₊,⟨by linarith,by linarith⟩,by ring⟩

theorem tails_uniform (h : Data f g m e₀) (hg : 0 < g) (hp : propagation f g) :
    tight f g := by
  intro ε he
  obtain ⟨C,r,d,hC,hr,hd,hp⟩ := hp
  have hε : 0 < ε/3 := by positivity
  have hd' : Tendsto (fun i => C*d i) atTop (𝓝 0) := by simpa using hd.const_mul C
  obtain ⟨i,hi⟩ := (hd'.eventually (gt_mem_nhds hε)).exists
  have hT : (0:ℝ) ≤ (i:ℝ)+1 := by positivity
  have hh := soft_small h hg hT (div_pos hε hC)
  obtain ⟨R,⟨hR,hRC⟩,hRr,hsoft,hshort⟩ := (((eventually_ge_atTop (2:ℝ)).and
    (eventually_ge_atTop C)).and ((hr.eventually (gt_mem_nhds hε)).and
      (hh.and (short_tail h hT he)))).exists
  refine ⟨R,hR,?_⟩
  intro t ht
  rcases le_or_gt t ((i:ℝ)+1) with htime|htime
  · exact hshort _ ⟨ht,htime⟩
  obtain ⟨j,hj,δ,hδ,rfl⟩ := split_time htime
  have ht' : (i:ℝ)+δ ∈ Icc (0:ℝ) ((i:ℝ)+1) :=
    ⟨add_nonneg (Nat.cast_nonneg _) hδ.1,add_le_add_right hδ.2.le _⟩
  calc
    _ ≤ _ := hp i j hj δ hδ R hRC
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (ε/3/C) +
        ENNReal.ofReal (ε/3) + ENNReal.ofReal (ε/3) :=
      add_le_add (add_le_add (mul_le_mul_right (hsoft _ ht') _)
        (ENNReal.ofReal_le_ofReal hi.le)) (ENNReal.ofReal_le_ofReal hRr.le)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC.le, mul_div_cancel₀ _ hC.ne',
        ← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add (by positivity) hε.le]
      congr 1
      ring

end
end Column.Isolated
