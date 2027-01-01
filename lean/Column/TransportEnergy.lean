-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Flux
public import Column.BoundaryLaws
public import Column.HeightContinuous

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {a m n : ℝ}

theorem transport_regular (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (F : C(Site,ℝ)) :
    Regular (transport a m F) :=
  ⟨transport_joint ha hm F,‖F‖,transport_bound ha hm F⟩

theorem flux_balance (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (F : C(Site,ℝ)) :
    m * (avg (sourceAt F) - avg (transport a m F)) = - flux (transport a m F 0) := by
  have hf := transport_regular ha hm F
  rw [← avg_sub (source_regular F) hf]
  have he := bulk_flux hf ((source_regular F).sub hf) fun w hw =>
    transport_increment hw (transport_cont ha hm F w) (sourceAt_cont F w) (transport_deriv ha hm F w hw)
  rw [he,flux_flip_zero hf 1 (fun w => (transport_top F w).symm),zero_sub]

theorem energy_balance (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (F : C(Site,ℝ)) :
    let f := transport a m F
    2*m*avg (f*(sourceAt F-f)) = -flux ((f*f) 0) := by
  intro f
  have hf := transport_regular ha hm F
  refine flux_square hf ((source_regular F).sub hf) (fun w => (transport_top F w).symm) ?_
  intro w hw
  have hd := transport_deriv ha hm F w hw
  have hc := transport_cont ha hm F w
  have hs := sourceAt_cont F w
  exact transport_product hw hc hs hc hs hd hd

theorem mixed_boundary (a m n : ℝ) (F G : C(Site,ℝ)) (x : ℝ) (hx : x = 0 ∨ x = 1)
    (w : Direction) :
    transport a m F x w * transport a n G x (reflected w) =
      transport a m F x (reflected w) * transport a n G x w := by
  rcases hx with rfl|rfl
  · rcases lt_trichotomy (w.val 0) 0 with hn|hz|hp
    · have h : 0 < (reflected w).val 0 := by rw [reflected_vertical]; linarith
      rw [transport_wall G h,transport_wall F h,reflected_twice]
      ring
    · have he : reflected w = w := by
        rw [← flip_spin]
        exact Subtype.ext (show flipVertical w.val = w.val by simp [flip_form,hz])
      rw [he]
    · rw [transport_wall F hp,transport_wall G hp]
      ring
  · rw [← transport_top F w,← transport_top G w]

theorem mixed_balance (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hn : 0 < n)
    (F G : C(Site,ℝ)) :
    let f := transport a m F
    let g := transport a n G
    m*avg ((turn (sourceAt F)-turn f)*g) = n*avg (turn f*(sourceAt G-g)) := by
  intro f g
  have hf := (transport_regular ha hm F).flip
  have hg := transport_regular ha hn G
  have hz (x : ℝ) (hx : x = 0 ∨ x = 1) : flux ((turn f*g) x) = 0 := by
    apply flux_flip_zero (hf.mul hg)
    intro w
    simp only [Pi.mul_apply,turn,reflected_twice]
    exact mixed_boundary a m n F G x hx w
  have he : -m*avg ((turn (sourceAt F)-turn f)*g)+n*avg (turn f*(sourceAt G-g)) =
      flux ((turn f*g) 1)-flux ((turn f*g) 0) := by
    refine bulk_pair (((source_regular F).flip.sub hf).mul hg)
      (hf.mul ((source_regular G).sub hg)) (hf.mul hg) ?_
    intro w hw
    have hnz : (reflected w).val 0 ≠ 0 := by simpa using hw
    have hd := transport_deriv ha hm F (reflected w) hnz
    simp only [reflected_vertical,div_neg,← neg_div,← neg_mul] at hd
    exact transport_product hw (transport_cont ha hm F (reflected w)) (sourceAt_cont F (reflected w))
      (transport_cont ha hn G w) (sourceAt_cont G w) hd (transport_deriv ha hn G w hw)
  rw [hz 1 (Or.inr rfl),hz 0 (Or.inl rfl)] at he
  linarith

end
end Column.Slab
