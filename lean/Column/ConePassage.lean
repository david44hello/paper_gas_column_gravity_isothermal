-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FarCone
public import Column.ConeTransfer

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Versions Shape ConeRate Rates
variable {f : Gas} {m α p q : ℝ}

private theorem measurable_imp {P Q : Point → Prop}
    (hp : MeasurableSet {z | P z}) (hq : MeasurableSet {z | Q z}) :
    MeasurableSet {z | P z → Q z} := by
  simpa only [Set.compl_ofPred,Set.ofPred_or,imp_iff_not_or] using hp.compl.union hq

theorem product_cone (hf : Global f 1 1 α p) (hq : 5 < q)
    (hc : incoming_cone f 1 1 m p q) :
    ∃ c A δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ᶠ t : ℝ in atTop, ∀ᵐ z ∂space,
        z.2 0 < 0 → 1 + 2*energy 1 z.1 z.2 ≤ 4*((z.2 0)^2 + 2*z.1) →
        A ≤ radius z → radius z ≤ δ*t →
        c*(radius z)^(-q)*t^(-(p-q)) ≤ errorAt f m 1 1 t z := by
  obtain ⟨c,A,δ,σ,hc',_,hδ,_,hl⟩ := hc
  obtain ⟨F,hF,he⟩ := hf.borel
  refine ⟨c,A,δ,hc',hδ,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),hl] with t ht hlt
  have hh := he t ht
  have hprod : ∀ᵐ z ∂space,
      z.2 0 < 0 → 1 + 2*energy 1 z.1 z.2 ≤ 4*((z.2 0)^2 + 2*z.1) →
      A ≤ radius z → radius z ≤ δ*t →
      c*(radius z)^(-q)*t^(-(p-q)) ≤ val F t z - barometric m 1 1 (energy 1 z.1 z.2) := by
    have hm : MeasurableSet {z : Point |
        z.2 0 < 0 → 1 + 2*energy 1 z.1 z.2 ≤ 4*((z.2 0)^2 + 2*z.1) →
        A ≤ radius z → radius z ≤ δ*t →
        c*(radius z)^(-q)*t^(-(p-q)) ≤ val F t z - barometric m 1 1 (energy 1 z.1 z.2)} := by
      have hr : Measurable radius := by unfold radius ConeRate.speed energy; fun_prop
      have hE : Measurable (fun z : Point => energy 1 z.1 z.2) := by unfold energy; fun_prop
      have hv := solution_at hF t
      apply measurable_imp (measurableSet_lt (by fun_prop) measurable_const)
      apply measurable_imp (measurableSet_le (by fun_prop) (by fun_prop))
      apply measurable_imp (measurableSet_le measurable_const hr)
      apply measurable_imp (measurableSet_le hr measurable_const)
      apply measurableSet_le (by fun_prop)
      exact hv.sub (by unfold barometric; fun_prop)
    unfold space
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [pointwise_ae hh,hlt] with x hx htx hpos
    filter_upwards [hx hpos,htx hpos] with v hv htv
    simpa only [val,hv,radius,correction,ite_eq_right (ne_of_gt hq),
      Real.one_rpow,mul_one] using htv
  filter_upwards [hh,hprod] with z hz hv
  rw [hz] at hv
  simpa only [errorAt,val,cloud,sub_zero] using hv

theorem limit_falls (hf : Global f 1 1 α p) (hq : 5 < q)
    (hc : incoming_cone f 1 1 m p q) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {D : State} (hl : onCompacts atTop
      (fun n z => errorAt f m 1 1 (t n) z / massScale p q (t n)) D) :
    falling q D := by
  obtain ⟨c,A,δ,hc',hδ,lo⟩ := product_cone hf hq hc
  exact ⟨c,A,hc',falling_transfer hq hδ lo ht hl⟩

end
end Column.Ancient
