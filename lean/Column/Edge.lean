-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Reflection

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- Space and time damping for the stability estimate. -/
def damping (L r t x : ℝ) := exp (-L*t-x/r)
def field (f g : Gas) (E L r t : ℝ) (z : Point) :=
  damping L r t z.1 * psi E z.2 * diff f g t z

variable {f g : Gas} {T α p P E L r : ℝ}

theorem field_meas (hf : OnInterval T α p P f) (hg : OnInterval T α p P g)
    (E L r : ℝ) : Measurable (Function.uncurry (field f g E L r)) := by
  unfold Function.uncurry field diff damping
  exact ((by fun_prop : Measurable (fun z : ℝ × Point => exp (-L*z.1-z.2.1/r))).mul
    ((psi_meas E).comp measurable_snd.snd)).mul (continuous_abs.measurable.comp (hf.meas.sub hg.meas))

theorem bounded_trace (hf : OnInterval T α p P f) (hT : 0 < T) (hP : 0 ≤ P)
    {v : Ray → V} (hv : v = plus ∨ v = minus) :
    ∀ᵐ z ∂(times T).prod rays, f z.1 0 (v z.2) ≤ P*ang (plus z.2)^(-p) := by
  rcases hv with rfl|rfl
  · filter_upwards [hf.bound_at_wall hT (u := fun _ => 0) measurable_const
      (fun _ => Or.inl rfl)] with z hz
    rw [(weight_angles p _).1] at hz
    simpa only [abs_of_nonneg hP, traceAt,plus,minus] using uq_decay hz
  · filter_upwards [hf.bound_at_wall hT (u := duration)
      (by unfold duration; fun_prop) (fun _ => Or.inr rfl)] with z hz
    rw [(weight_angles p _).1] at hz
    simpa only [abs_of_nonneg hP, traceAt,plus,minus] using uq_decay hz

theorem trace_int (hf : OnInterval T α p P f) (hT : 0 < T) (hp : 6 < p)
    (hP : 0 ≤ P) {v : Ray → V} (hv : v = plus ∨ v = minus) :
    Integrable (fun z : ℝ × Ray => z.2.1 * f z.1 0 (v z.2)) ((times T).prod rays) := by
  have ht : Integrable (fun _ : ℝ => P) (times T) := by unfold times; exact integrable_const _
  refine (ht.mul_prod (ray_dom_int hp)).mono' ?_ ?_
  · have hv' : Measurable v := hv.elim (fun h => h.symm ▸ plus_meas) (fun h => h.symm ▸ minus_meas)
    exact (measurable_snd.fst.mul
      (hf.measurable.comp ((measurable_fst.prodMk measurable_const).prodMk
        (hv'.comp measurable_snd)))).aestronglyMeasurable
  filter_upwards [bounded_trace hf hT hP hv,Measure.quasiMeasurePreserving_snd.ae a_pos] with z hz hq
  rw [Real.norm_of_nonneg (mul_nonneg hq.le (hf.nonneg _ _ _))]
  have hh : z.2.1 ≤ (1+‖plus z.2‖)^3 :=
    (speed_le _).trans ((uq_norm_le _).trans (uq_A_three _))
  exact (mul_le_mul hh hz (hf.nonneg _ _ _) (by positivity)).trans
    (le_of_eq (by ring))

theorem face_meas (hf : OnInterval T α p P f) (hg : OnInterval T α p P g)
    (E : ℝ) {v : Ray → V} (hv : Measurable v) :
    Measurable (fun z : ℝ × Ray => face E v (f z.1 0) (g z.1 0) z.2) := by
  have aux (k : Gas) (hk : OnInterval T α p P k) :
      Measurable (fun z : ℝ × Ray => k z.1 0 (v z.2)) :=
    hk.measurable.comp ((measurable_fst.prodMk measurable_const).prodMk (hv.comp measurable_snd))
  exact (measurable_snd.fst.mul ((psi_meas E).comp (hv.comp measurable_snd))).mul
    (continuous_abs.measurable.comp ((aux f hf).sub (aux g hg)))

theorem face_int (hf : OnInterval T α p P f) (hg : OnInterval T α p P g) (hT : 0 < T)
    (hp : 6 < p) (hP : 0 ≤ P) (hE : 0 ≤ E) {v : Ray → V} (hv : v = plus ∨ v = minus) :
    Integrable (fun z : ℝ × Ray => face E v (f z.1 0) (g z.1 0) z.2) ((times T).prod rays) := by
  have ht : Integrable (fun _ : ℝ => (1+E)*(P+P)) (times T) := by
    unfold times
    exact integrable_const _
  have hv' : Measurable v := by rcases hv with rfl|rfl; exact plus_meas; exact minus_meas
  refine (ht.mul_prod (ray_dom_int hp)).mono' (face_meas hf hg E hv').aestronglyMeasurable ?_
  filter_upwards [bounded_trace hf hT hP hv,bounded_trace hg hT hP hv,
    Measure.quasiMeasurePreserving_snd.ae a_pos] with z h₁ h₂ ha
  have heq : uqA (v z.2) = uqA (plus z.2) := by
    rcases hv with rfl|rfl
    · rfl
    · unfold uqA; rw [norm_eq]
  have hψ : z.2.1 * psi E (v z.2) ≤ (1+E)*(1+‖plus z.2‖)^3 := by
    have hh := (psi_bounds hE (v z.2)).2
    rw [heq] at hh
    have h₃ := hh.trans (mul_le_mul_of_nonneg_left (uq_A_le _) (by positivity))
    have h₄ := (speed_le z.2).trans (le_add_of_nonneg_left zero_le_one)
    exact (mul_le_mul h₄ h₃ (psi_pos hE _).le (by positivity)).trans (le_of_eq (by ring))
  have hD : |f z.1 0 (v z.2) - g z.1 0 (v z.2)| ≤
      (P+P)*ang (plus z.2)^(-p) := by
    rw [add_mul]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hf.nonneg _ _ _),
      abs_of_nonneg (hg.nonneg _ _ _)]; exact add_le_add h₁ h₂)
  unfold face
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ha.le (psi_pos hE _).le) (abs_nonneg _))]
  exact (mul_le_mul hψ hD (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

end
end Column.Stability
