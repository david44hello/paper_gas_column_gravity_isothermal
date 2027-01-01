-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearProblem

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {m α q : ℝ} {u v : History}

theorem zero_terms (M : V → ℝ) (v : V) : FiniteTerms M 0 v ∧ collision M 0 v = 0 := by
  constructor
  · have h₁ : mixed M 0 v = 0 := by funext p; simp [mixed]
    have h₂ : mixed 0 M v = 0 := by funext p; simp [mixed]
    constructor <;> simp [h₁,h₂]
  simp [collision,mixed,frequency]

theorem zero_linear (m α : ℝ) : Linear m α 0 := by
  refine ⟨measurable_const,?_⟩
  filter_upwards with a
  intro _
  filter_upwards with y
  filter_upwards with z
  filter_upwards with d
  constructor
  · intro _
    simp [fluxFinite,outgoing]
  intro l r _ _ _ _
  refine ⟨ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const,?_⟩
  filter_upwards with s
  intro _
  dsimp only
  obtain ⟨hf,he⟩ := zero_terms (background m (height 1 a s)) (vel a y z s)
  refine ⟨hf,?_⟩
  change HasDerivAt (fun _ : ℝ => (0:ℝ)) (collision _ 0 _) s
  rw [he]
  exact hasDerivAt_const _ _

theorem zero_member (m α q : ℝ) : Member m α q 0 := by
  refine ⟨zero_linear m α, ⟨0,le_rfl,?_⟩,?_⟩
  · simp
  simp [massLaw]

theorem decayBound.earlier (hu : decayBound q u) (s : Past) :
    decayBound q (earlier s u) := by
  obtain ⟨C,hC,h⟩ := hu
  exact ⟨C,hC,fun t ht => h _ (add_nonpos ht s.property)⟩

theorem decayBound.sum (hu : decayBound q u) (hv : decayBound q v) :
    decayBound q (u+v) := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨B,hB,h'⟩ := hv
  refine ⟨C+B,add_nonneg hC hB,fun t ht => ?_⟩
  filter_upwards [h t ht,h' t ht] with z hz hz'
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hz hz')

theorem decayBound.scale (hu : decayBound q u) (k : ℝ) :
    decayBound q (k • u) := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨|k| * C,by positivity,fun t ht => ?_⟩
  filter_upwards [h t ht] with z hz
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

theorem massLaw.earlier {b : ℝ} (hu : massLaw b u) (s : Past) :
    massLaw b (earlier s u) := by
  filter_upwards [(measurePreserving_add_right volume s.val).quasiMeasurePreserving.ae hu]
    with t ht
  exact fun h => ht (add_neg_of_neg_of_nonpos h s.property)

theorem massLaw.sum {b c : ℝ} (hu : massLaw b u) (hv : massLaw c v)
    (h₁ : Regular u) (h₂ : Regular v) : massLaw (b+c) (u+v) := by
  filter_upwards [hu,hv] with t ht ht'
  intro hn
  exact (integral_add' (h₁.slice t hn.le) (h₂.slice t hn.le)).trans
    (congrArg₂ (· + ·) (ht hn) (ht' hn))

theorem massLaw.scale {b : ℝ} (hu : massLaw b u) (k : ℝ) :
    massLaw (k*b) (k • u) := by
  filter_upwards [hu] with t ht
  intro hn
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,ht hn]

end
end Column.Ancient
