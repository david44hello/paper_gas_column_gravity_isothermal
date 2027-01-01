-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ConePassage
public import Column.ThermalPast
public import Column.ShapeResult

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape

variable {m α p q r b s : ℝ} {D u : History} {t : ℕ → ℝ}

theorem tracks.terminal (h : tracks u p q t D) :
    onCompacts atTop (fun n z => u (t n) z / massScale p q (t n)) (D 0) := by
  simpa only [add_zero] using h 0 le_rfl

theorem tracks.congr_end (h : tracks u p q t D) {v : State} (hv : D 0 =ᵐ[space] v) :
    onCompacts atTop (fun n z => u (t n) z / massScale p q (t n)) v := by
  intro R ε hε
  filter_upwards [h.terminal R ε hε] with n hn
  filter_upwards [hn,hv] with z hz he
  rwa [← he]

theorem subtract_mass (hm : 0 < m) (hr : 5 < r) (hu : Linear m α u)
    (hd : decayBound r u) (hb : massLaw b u) :
    Member m α r (u + (-(b/m)) • fixed (cloud m 1 1 0)) := by
  have hv := thermal_linear hm α
  have he := thermal_decay hm (by linarith : 0 < r)
  let k := -(b/m)
  refine ⟨hu.sum (hv.scale k),hd.sum (he.scale k),?_⟩
  have h := hb.sum ((thermal_mass hm).scale k) (hu.regular hr hd)
    ((hv.regular hr he).scale k)
  rw [show b+k*m = 0 by unfold k; field_simp; ring] at h
  exact h

theorem scalar_light (hm : 0 < m) (hq : q ≤ 5) (hr : 5 < r) (hu : Linear m α u)
    (hd : decayBound r u) (hc : conserves m α) (hR : rigid m α q) :
    ∃ k : ℝ, pastEq u (k • fixed (cloud m 1 1 0)) := by
  obtain ⟨b,hb⟩ := hc u hu r hr hd
  have hz := hR r (max_lt hr (hq.trans_lt hr)) _ (subtract_mass hm hr hu hd hb)
  refine ⟨b/m,fun s hs => ?_⟩
  filter_upwards [hz s hs] with z he
  simpa only [neg_smul,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,← sub_eq_add_neg,
    sub_eq_zero] using he

theorem late_shift (ht : Tendsto t atTop atTop) (s : ℝ) :
    ∀ᶠ n in atTop, 4 ≤ t n ∧ -(t n/2) ≤ s := by
  filter_upwards [ht.eventually (eventually_ge_atTop (max 4 (-2*s)))] with n hn
  exact ⟨(le_max_left _ _).trans hn,by linarith [(le_max_right _ _).trans hn]⟩

end
end Column.Ancient
