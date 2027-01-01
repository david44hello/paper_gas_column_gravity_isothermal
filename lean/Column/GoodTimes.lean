-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Arrival

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {f : Gas} {m α p P a : ℝ} {t : ℕ → ℝ}

def typical (f : Gas) (m p P : ℝ) (k : ℕ → ℕ) (T : ℕ → ℝ) (s : ℝ) :=
  ∀ᵐ q ∂rays, f s 0 (minus q) ≤ P*ang (plus q)^(-p) ∧
    ∀ j : ℕ, arrives f m (1/((j:ℝ)+1)) (j+1) (T j) (k j) s q

theorem ordinary (hf : Solution f 1 1 α p) (hm : 0 < m) (h : flightGrowth f m) :
    ∃ (P : ℝ) (k : ℕ → ℕ) (T : ℕ → ℝ), 0 < P ∧
      ∀ᵐ s : ℝ, 0 < s → typical f m p P k T s := by
  obtain ⟨P,hP,hI⟩ := all_intervals hf
  choose k T har using fun j : ℕ =>
    arrivals hf hm h (show 0 < 1/((j:ℝ)+1) by positivity)
      (show (1:ℝ) ≤ j+1 from le_add_of_nonneg_left (by positivity))
  have hb (n : ℕ) : ∀ᵐ s : ℝ, s ∈ Ioc (0:ℝ) (n+1) →
      ∀ᵐ q ∂rays, f s 0 (minus q) ≤ P*ang (plus q)^(-p) := by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    exact Measure.ae_ae_of_ae_prod
      (bounded_trace (hI (n+1)) (by positivity) hP.le (Or.inr rfl))
  refine ⟨P,k,T,hP,?_⟩
  filter_upwards [ae_all_iff.mpr hb,ae_all_iff.mpr har] with s hs hs' hs0
  obtain ⟨n,hn⟩ := exists_nat_gt s
  exact (hs n ⟨hs0,by linarith⟩).and (ae_all_iff.mpr hs')

def delayed (f : Gas) (m : ℝ) (t : ℕ → ℝ) (a : ℝ) :=
  ∀ i : ℕ, Tendsto (fun n => fluxError f m (t n-((i:ℝ)+1)*(2*a))) atTop (𝓝 0)

theorem speed_delays (h : ∀ᵐ s : ℝ, 0 < s →
    Tendsto (fun n => fluxError f m (t n-s)) atTop (𝓝 0)) :
    ∀ᵐ q ∂rays, delayed f m t q.1 := by
  apply ae_all_iff.mpr
  intro i
  have h' := ae_affine h (show (((i:ℝ)+1)*2) ≠ 0 by positivity) 0
  filter_upwards [a_pos,Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae h')]
    with q hq hh
  simpa only [add_zero,mul_assoc] using hh (by positivity)

theorem small_contacts (h : delayed f m t a) (k i : ℕ) :
    Tendsto (fun n => contacts f m a k (t n-((i:ℝ)+1)*(2*a))) atTop (𝓝 0) := by
  induction k generalizing i with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    have hg := (ih (i+1)).add (h i)
    rw [add_zero] at hg
    refine hg.congr' (Eventually.of_forall fun n => ?_)
    simp only [contacts,Nat.cast_succ,show t n-((i:ℝ)+1)*(2*a)-2*a =
      t n-(i+1+1:ℝ)*(2*a) by ring]

theorem converge_at_wall (ht : Tendsto t atTop atTop)
    {q : Ray} (h : delayed f m t q.1) {k : ℕ → ℕ} {T : ℕ → ℝ}
    (ha : ∀ n j : ℕ, arrives f m (1/((j:ℝ)+1)) (j+1) (T j) (k j) (t n) q) :
    Tendsto (fun n => f (t n) 0 (minus q)) atTop (𝓝 (equilibrium m 1 1 0 0 (minus q))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt (max (1+2*shell q.1 q.2.1 q.2.2) (2/ε))
  obtain ⟨hj1,hj2⟩ := max_lt_iff.mp hj
  have hE : 1+2*shell q.1 q.2.1 q.2.2 ≤ ((j:ℝ)+1)^2 := by nlinarith
  have hsmall : 1/((j:ℝ)+1) < ε/2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hj2
    linarith
  have hc : Tendsto (fun n => contacts f m q.1 (k j) (t n-2*q.1)) atTop (𝓝 0) := by
    simpa using small_contacts h (k j) 0
  filter_upwards [ht.eventually (eventually_ge_atTop (T j)),
    hc.eventually (gt_mem_nhds (half_pos hε))] with n hn hn'
  rw [Real.dist_eq]
  exact (ha n j hE hn).trans_lt ((add_lt_add hsmall hn').trans_eq (add_halves _))

theorem flux_limit (hf : Solution f 1 1 α p)
    {k : ℕ → ℕ} {T : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hs : ∀ n, typical f m p P k T (t n))
    (hd : ∀ᵐ q ∂rays, delayed f m t q.1) :
    Tendsto (fun n => fluxError f m (t n)) atTop (𝓝 0) := by
  let M := equilibrium m 1 1
  have hM : Measurable (M 0 0) := by unfold M equilibrium barometric energy; fun_prop
  have hmf (s : ℝ) : Measurable (f s 0) :=
    hf.measurable.comp ((measurable_const (a := (s,(0:ℝ)))).prodMk measurable_id)
  let F (n : ℕ) (q : Ray) := q.1 * f (t n) 0 (minus q)
  let G (q : Ray) := q.1 * M 0 0 (minus q)
  have hint : Tendsto (fun n => ∫ q, F n q ∂rays) atTop (𝓝 (∫ q, G q ∂rays)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun q => P*((1+‖plus q‖)^3*ang (plus q)^(-p))) ?_
      ((ray_dom_int hf.power).const_mul P) ?_ ?_
    · exact fun n => (measurable_fst.mul ((hmf (t n)).comp minus_meas)).aestronglyMeasurable
    · intro n
      filter_upwards [a_pos,hs n] with q hq hh
      have he : q.1 ≤ (1+‖plus q‖)^3 :=
        (speed_le _).trans ((uq_norm_le _).trans (uq_A_three _))
      unfold F
      rw [Real.norm_of_nonneg (mul_nonneg hq.le (hf.nonneg _ _ _))]
      exact (mul_le_mul he hh.1 (hf.nonneg _ _ _) (by positivity)).trans_eq (by ring)
    filter_upwards [hd,ae_all_iff.mpr hs] with q hh ha
    exact (converge_at_wall ht hh (fun n => (ha n).2)).const_mul q.1
  have hJ : Tendsto (fun n => incoming f (t n)) atTop (𝓝 (incoming M 0)) := by
    have he : ∀ n, incoming f (t n) = ∫ q, F n q ∂rays :=
      fun n => incoming_flux (hmf _)
    simp_rw [he,show incoming M 0 = ∫ q, G q ∂rays from incoming_flux hM]
    exact hint
  have h0 := (hJ.sub_const (incoming M 0)).abs
  rw [sub_self,abs_zero] at h0
  exact h0

end
end Column.WallDecay
