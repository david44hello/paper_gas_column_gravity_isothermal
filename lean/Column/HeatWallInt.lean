-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HeatBounds

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

private lemma wall_weight_eq (w : V) (r : ℝ) :
    ang w ^ r = (1 + ‖w‖^2)^(r/2) := by
  have ha : ang w = Real.sqrt (1 + ‖w‖^2) := by rfl
  rw [ha, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (show 0 ≤ 1 + ‖w‖^2 by positivity),
    show (1/2:ℝ)*r = r/2 by ring]

private lemma wall_reference_bound {p : ℝ} (hp : 6 < p) :
    ∃ C : ℝ, ∀ r : ℝ, reference (r^2/2) ≤ C*(1+r^2)^(-p/2) := by
  obtain ⟨C, _, hC⟩ := gaussian_weight (A := 1) (β := 1) (p := p)
    zero_lt_one zero_lt_one (by linarith)
  refine ⟨C, fun r => ?_⟩
  have h := hC (r^2/2) (by positivity)
  simpa only [reference, neg_mul, one_mul, show 2*(r^2/2) = r^2 by ring] using h

private lemma wall_speed_abs (q : Ray) : |q.1| ≤ ‖plus q‖ := by
  have hs : q.1^2 ≤ ‖plus q‖^2 := by
    rw [plus_norm]
    unfold shell
    linarith [sq_nonneg q.2.1, sq_nonneg q.2.2]
  simpa only [abs_of_nonneg (norm_nonneg (plus q))] using (sq_le_sq.mp hs)

private lemma wall_heat_estimate {δ P p C r a y : ℝ}
    (hp : 6 < p) (hP : 0 ≤ P) (hd : δ ∈ Ioc (0:ℝ) 1)
    (ha : |a| ≤ r) (hy : 0 ≤ y)
    (hb : y ≤ P*(1+r^2)^(-p/2))
    (hg : reference (r^2/2) ≤ C*(1+r^2)^(-p/2)) :
    ‖a * heat δ (r^2/2) y‖ ≤
      ((dom P δ + 1)*(P+C)) * ((1+r)^3*(1+r^2)^(-p/2)) := by
  have hr : 0 ≤ r := (abs_nonneg _).trans ha
  have hE : 0 ≤ r^2/2 := by positivity
  have hw : (1+r^2)^(-p/2) ≤ 1 := by
    have hbase : 1 ≤ 1+r^2 := by linarith [sq_nonneg r]
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hbase (show -p/2 ≤ 0 by linarith)
  have hyP : y ≤ P := by
    exact hb.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hw hP)
  have hD : 0 ≤ dom P δ := by
    unfold dom
    positivity
  have hpoly : dom P δ + r^2/2 + 1 ≤ (dom P δ + 1)*(1+r)^2 := by
    nlinarith only [hr, sq_nonneg r,
      mul_nonneg hD (show 0 ≤ 2*r+r^2 by positivity)]
  have hsum : y + reference (r^2/2) ≤ (P+C)*(1+r^2)^(-p/2) := by
    rw [add_mul]
    exact add_le_add hb hg
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heat_pos hd.1 hy _)]
  calc
    _ ≤ (1+r) * ((dom P δ + 1)*(1+r)^2 * ((P+C)*(1+r^2)^(-p/2))) := by
      refine mul_le_mul (by linarith only [ha]) ?_ (heat_pos hd.1 hy _) (by positivity)
      exact (heat_upper hd hy hyP hE).trans
        (mul_le_mul hpoly hsum (add_nonneg hy (ref_pos _).le) (by positivity))
    _ = _ := by ring

private lemma wall_majorant_integrable {T p : ℝ} (hp : 6 < p) :
    Integrable (fun z : ℝ × Ray =>
      (1+‖plus z.2‖)^3*(1+‖plus z.2‖^2)^(-p/2)) ((times T).prod rays) := by
  have ht : Integrable (fun _ : ℝ => (1 : ℝ)) (times T) := by
    unfold times
    exact integrable_const _
  have hi : Integrable (fun z : ℝ × Ray =>
      (1 : ℝ) * ((1+‖plus z.2‖)^3*ang (plus z.2)^(-p)))
      ((times T).prod rays) :=
    ht.mul_prod (ray_dom_int hp)
  simpa only [one_mul, wall_weight_eq] using hi

private lemma wall_heat_meas {T α p P δ : ℝ} {f : Gas}
    (hf : OnInterval T α p P f) {v : Ray → V} (hv : v = plus ∨ v = minus) :
    Measurable (fun z : ℝ × Ray =>
      z.2.1 * heat δ (energy 1 0 (v z.2)) (f z.1 0 (v z.2))) := by
  have hv' : Measurable v := by
    rcases hv with rfl | rfl
    · exact plus_meas
    · exact minus_meas
  have ht : Measurable (fun z : ℝ × Ray => f z.1 0 (v z.2)) := by
    exact hf.measurable.comp
      (show Measurable (fun z : ℝ × Ray => ((z.1, (0:ℝ)), v z.2)) by fun_prop)
  have he : Measurable (fun z : ℝ × Ray => energy 1 0 (v z.2)) := by
    unfold energy
    fun_prop
  have harg : Measurable (fun z : ℝ × Ray =>
      (δ, energy 1 0 (v z.2), f z.1 0 (v z.2))) :=
    measurable_const.prodMk (he.prodMk ht)
  have ha : Measurable (fun z : ℝ × Ray => z.2.1) := by fun_prop
  exact ha.mul (heat_meas.comp harg)

theorem heat_edge_integrable {T α p P δ : ℝ} {f : Gas} (hf : OnInterval T α p P f)
    (hT : 0 < T) (hp : 6 < p) (hP : 0 ≤ P) (hd : δ ∈ Ioc (0:ℝ) 1)
    {v : Ray → V} (hv : v = plus ∨ v = minus) :
    Integrable (fun z : ℝ × Ray => z.2.1 * heat δ (energy 1 0 (v z.2)) (f z.1 0 (v z.2)))
      ((times T).prod rays) := by
  obtain ⟨C, hC⟩ := wall_reference_bound hp
  have hi := wall_majorant_integrable (T := T) hp
  refine (hi.const_mul ((dom P δ + 1)*(P+C))).mono'
    (wall_heat_meas (δ := δ) hf hv).aestronglyMeasurable ?_
  filter_upwards [bounded_trace hf hT hP hv] with z hz
  have he : energy 1 0 (v z.2) = ‖plus z.2‖^2/2 := by
    rcases hv with rfl | rfl <;> simp [energy, Stability.norm_eq]
  rw [wall_weight_eq] at hz
  simp only [he]
  exact wall_heat_estimate hp hP hd (wall_speed_abs z.2)
    (hf.nonneg z.1 0 (v z.2)) hz (hC _)

end
end Column.HTheorem
