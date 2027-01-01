-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Edge

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {T α p P L E r : ℝ} {f g : Gas}

theorem edge_plus (f g : Gas) (E L r : ℝ) (t : ℝ) (q : Ray) :
    edge (field f g E L r) (fun _ => 0) (t,q) =
    exp (-L*t) * face E plus (f t 0) (g t 0) q := by
  simp only [edge,along,field,damping,diff,val,point,height,zero_mul,zero_div,sub_zero,
    face,plus,wallSpeed]
  ring

theorem edge_minus (f g : Gas) (E L r : ℝ) (t : ℝ) (q : Ray) :
    edge (field f g E L r) duration (t,q) =
    exp (-L*t) * face E minus (f t 0) (g t 0) q := by
  simp only [edge,along,field,damping,diff,val,point,height,duration,sub_self,mul_zero,
    zero_div,sub_zero,face,minus,wallSpeed]
  ring

theorem damping_int {A : ℝ × Ray → ℝ} (hm : Measurable A)
    (hi : Integrable A ((times T).prod rays)) (hL : 0 ≤ L) :
    Integrable (fun z => exp (-L*z.1)*A z) ((times T).prod rays) := by
  apply hi.norm.mono' (by fun_prop)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := T)))] with z hz
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) hz.1.le))

theorem edge_integrals (hf : OnInterval T α p P f) (hg : OnInterval T α p P g)
    (hT : 0 < T) (hp : 6 < p) (hP : 0 ≤ P) (hE : 0 ≤ E) (hL : 0 ≤ L) (r : ℝ) :
    Integrable (edge (field f g E L r) (fun _ => 0)) ((times T).prod rays) ∧
    Integrable (edge (field f g E L r) duration) ((times T).prod rays) := by
  constructor
  · refine (damping_int (face_meas hf hg E plus_meas)
      (face_int hf hg hT hp hP hE (Or.inl rfl)) hL).congr ?_
    exact Eventually.of_forall fun z => (edge_plus f g E L r z.1 z.2).symm
  · refine (damping_int (face_meas hf hg E minus_meas)
      (face_int hf hg hT hp hP hE (Or.inr rfl)) hL).congr ?_
    exact Eventually.of_forall fun z => (edge_minus f g E L r z.1 z.2).symm

theorem boundary (hf : OnInterval T α p P f) (hg : OnInterval T α p P g)
    (hT : 0 < T) (hp : 6 < p) (hP : 0 ≤ P) (hE : 0 ≤ E) (hL : 0 ≤ L) (r : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1)
    (hemit : Integrable (fun q => rate q * psi E (plus q)) rays)
    (havg : (∫ q, rate q * psi E (plus q) ∂rays) ≤ 1+E/2) :
    (∫ t, ∫ q, edge (field f g E L r) (fun _ => 0) (t,q) ∂rays ∂times T) ≤
    ∫ t, ∫ q, edge (field f g E L r) duration (t,q) ∂rays ∂times T := by
  obtain ⟨hi,hj⟩ := edge_integrals hf hg hT hp hP hE hL r
  apply integral_mono_ae hi.integral_prod_left hj.integral_prod_left
  filter_upwards [hf.wall,hg.wall,(trace_int hf hT hp hP (Or.inr rfl)).prod_right_ae,
    (trace_int hg hT hp hP (Or.inr rfl)).prod_right_ae,
    (face_int hf hg hT hp hP hE (Or.inl rfl)).prod_right_ae,
    (face_int hf hg hT hp hP hE (Or.inr rfl)).prod_right_ae] with t hwf hwg hif hig hi' hj'
  have he := reflection hE hα hemit havg hwf hwg hif hig hi' hj'
  simp only [edge_plus,edge_minus,integral_const_mul]
  exact mul_le_mul_of_nonneg_left he (exp_pos _).le

end
end Column.Stability
