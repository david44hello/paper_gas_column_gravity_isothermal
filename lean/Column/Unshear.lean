-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Weak

@[expose] public section
namespace Column.Falling
open MeasureTheory Filter Set Real
open scoped ENNReal Topology ContDiff
noncomputable section

private theorem unshear_swap {α β : Type} [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    (p : α → β → Prop)
    (hp : MeasurableSet {z : α × β | p z.1 z.2})
    (h : ∀ᵐ a : α, ∀ᵐ b : β, p a b) :
    ∀ᵐ b : β, ∀ᵐ a : α, p a b := by
  have he : (∀ᵐ a : α, ∀ᵐ b : β, p a b) ↔
      (∀ᵐ b : β, ∀ᵐ a : α, p a b) :=
    Measure.ae_ae_comm hp
  exact he.mp h

private theorem unshear_coordinate :
    Measurable (fun v : V => v 0) := by
  have hc : Continuous (fun v : V => v 0) := by fun_prop
  exact hc.measurable

private theorem unshear_meas {F : ℝ → ℝ → Cell} (hm : frameMeas F)
    {G : Label → ℝ} (hg : Measurable G) :
    MeasurableSet {z : Label × ℝ | active z.2 z.1 →
      value (F z.2 (z.1.1 + z.2 * z.1.2 0)) z.1.2 = G z.1} := by
  unfold frameMeas at hm
  have hv : Measurable (fun z : Label × ℝ => z.1.2) :=
    measurable_fst.snd
  have hx : Measurable (fun z : Label × ℝ => z.1.1 + z.2 * z.1.2 0) :=
    measurable_fst.fst.add (measurable_snd.mul (unshear_coordinate.comp hv))
  have ht : MeasurableSet {z : Label × ℝ | z.2 ∈ Ioo (0 : ℝ) 1} :=
    measurable_snd measurableSet_Ioo
  have hb : Measurable (fun z : Label × ℝ => z.2 ^ 2 / 2) := by
    fun_prop
  have ha : MeasurableSet {z : Label × ℝ | active z.2 z.1} :=
    ht.inter (measurableSet_lt hb hx)
  have hf : Measurable (fun z : Label × ℝ =>
      value (F z.2 (z.1.1 + z.2 * z.1.2 0)) z.1.2) :=
    hm.comp (measurable_snd.prodMk (hx.prodMk hv))
  have hg' : Measurable (fun z : Label × ℝ => G z.1) :=
    hg.comp measurable_fst
  simp only [imp_iff_not_or]
  exact ha.compl.union (measurableSet_eq_fun hf hg')

private theorem unshear_translate {P : ℝ → Prop}
    (h : ∀ᵐ b : ℝ, P b) (c : ℝ) :
    ∀ᵐ x : ℝ, P (x - c) := by
  have hm : MeasurePreserving (fun x : ℝ => x - c) volume volume :=
    measurePreserving_sub_right _ _
  exact hm.quasiMeasurePreserving.ae h

theorem unshear {F : ℝ → ℝ → Cell} (hm : frameMeas F)
    {G : Label → ℝ} (hg : Measurable G)
    (h : ∀ᵐ q : Label, ∀ᵐ t : ℝ, active t q → raysValue F (t,q) = G q) :
    freeFlow F := by
  let P : Label → ℝ → Prop := fun q t =>
    active t q → value (F t (q.1 + t * q.2 0)) q.2 = G q
  have hmp : MeasurableSet {z : Label × ℝ | P z.1 z.2} :=
    unshear_meas hm hg
  have hp : ∀ᵐ q : Label, ∀ᵐ t : ℝ, P q t := by
    filter_upwards [h] with q hq
    filter_upwards [hq] with t ht
    intro ha
    have he := ht ha
    unfold active at ha
    simpa only [raysValue, ite_eq_left ha] using he
  have htime : ∀ᵐ t : ℝ, ∀ᵐ q : Label, P q t :=
    unshear_swap P hmp hp
  refine ⟨G, hg, ?_⟩
  rw [clock, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [htime] with t ht
  intro htI
  constructor
  · unfold frameMeas at hm
    unfold cellMeas
    exact hm.comp (show Measurable (fun q : Label => (t, q)) from
      measurable_const.prodMk measurable_id)
  · have hprod : ∀ᵐ q ∂(volume : Measure ℝ).prod (volume : Measure V),
        P q t := ht
    have hbv : ∀ᵐ b : ℝ, ∀ᵐ v : V, P (b, v) t :=
      Measure.ae_ae_of_ae_prod hprod
    have hslice : Measurable (fun q : Label => (q, t)) :=
      measurable_id.prodMk measurable_const
    have hvb : ∀ᵐ v : V, ∀ᵐ b : ℝ, P (b, v) t :=
      unshear_swap (fun (b : ℝ) (v : V) => P (b, v) t)
        (hmp.preimage hslice) hbv
    have hvx : ∀ᵐ v : V, ∀ᵐ x : ℝ, P (x - t * v 0, v) t := by
      filter_upwards [hvb] with v hv
      exact unshear_translate (P := fun b => P (b, v) t) hv (t * v 0)
    have hshift : Measurable (fun z : V × ℝ =>
        ((z.2 - t * z.1 0, z.1), t)) := by
      have hu : Measurable (fun z : V × ℝ => z.1 0) :=
        unshear_coordinate.comp measurable_fst
      have hx : Measurable (fun z : V × ℝ => z.2 - t * z.1 0) :=
        measurable_snd.sub (measurable_const.mul hu)
      exact (hx.prodMk measurable_fst).prodMk measurable_const
    have hxv : ∀ᵐ x : ℝ, ∀ᵐ v : V, P (x - t * v 0, v) t :=
      unshear_swap (fun (v : V) (x : ℝ) => P (x - t * v 0, v) t)
        (hmp.preimage hshift) hvx
    unfold onLines inAir domain
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hxv] with x hx
    intro hxI
    filter_upwards [hx] with v hv
    have ha : active t (x - t * v 0, v) := by
      refine ⟨htI, ?_⟩
      change t ^ 2 / 2 < x - t * v 0 + t * v 0
      rw [sub_add_cancel]
      exact hxI
    have he := hv ha
    change value (F t (x - t * v 0 + t * v 0)) v =
      G (x - t * v 0, v) at he
    rw [sub_add_cancel] at he
    exact he

end
end Column.Falling
