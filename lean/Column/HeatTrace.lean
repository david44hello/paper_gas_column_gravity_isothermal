-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HeatWallInt
public import Column.HeatAggregate

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

variable {T α p P δ : ℝ} {f : Gas}

theorem heat_edges (hf : OnInterval T α p P f) (hT : 0 < T) (hp : 6 < p) (hP : 0 ≤ P)
    (ha : α ∈ Ioc (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1) :
    Integrable (edge (ent δ f) (fun _ => 0)) ((times T).prod rays) ∧
    Integrable (edge (ent δ f) duration) ((times T).prod rays) ∧
    (∫ p, edge (ent δ f) (fun _ => 0) p ∂(times T).prod rays) ≤
      ∫ p, edge (ent δ f) duration p ∂(times T).prod rays := by
  have he : edge (ent δ f) (fun _ => 0) =
      fun z : ℝ × Ray => wallHeat δ plus (f z.1 0) z.2 := by
    funext z
    simp [wallHeat,edge,along,ent,val,point,height,plus,wallSpeed]
  have hh : edge (ent δ f) duration =
      fun z : ℝ × Ray => wallHeat δ minus (f z.1 0) z.2 := by
    funext z
    simp [wallHeat,edge,along,ent,val,point,height,minus,wallSpeed,duration]
  have h₁ : Integrable (edge (ent δ f) (fun _ => 0)) ((times T).prod rays) :=
    he.symm ▸ (heat_edge_integrable hf hT hp hP hd (Or.inl rfl) :
      Integrable (fun z : ℝ × Ray => wallHeat δ plus (f z.1 0) z.2) _)
  have h₂ : Integrable (edge (ent δ f) duration) ((times T).prod rays) :=
    hh.symm ▸ (heat_edge_integrable hf hT hp hP hd (Or.inr rfl) :
      Integrable (fun z : ℝ × Ray => wallHeat δ minus (f z.1 0) z.2) _)
  refine ⟨h₁,h₂,?_⟩
  rw [integral_prod _ h₁,integral_prod _ h₂]
  apply integral_mono_ae h₁.integral_prod_left h₂.integral_prod_left
  rw [he] at h₁
  rw [hh] at h₂
  rw [he,hh]
  filter_upwards [hf.wall,(trace_int hf hT hp hP (Or.inr rfl)).prod_right_ae,
    h₁.prod_right_ae,h₂.prod_right_ae] with t hw hi hplus hminus
  exact wall_heat_mono hd.1 ha (hf.nonneg t 0) hw hi hplus hminus

end
end Column.HTheorem
