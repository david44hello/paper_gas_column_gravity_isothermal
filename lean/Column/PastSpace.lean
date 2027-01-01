-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PastZero
public import Column.MixedSum
public import Column.PastWall
public import Column.PastShift
public import Column.TestFinite

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {m α q a y z d : ℝ} {u v : History}

theorem onFlight.sum (hu : onFlight m u a y z d) (hv : onFlight m v a y z d) :
    onFlight m (u+v) a y z d := by
  intro l r hl hlr hr ht
  obtain ⟨au,du⟩ := hu l r hl hlr hr ht
  obtain ⟨av,dv⟩ := hv l r hl hlr hr ht
  refine ⟨au.add av,?_⟩
  filter_upwards [du,dv] with s hs hs'
  intro h
  obtain ⟨fu,hu'⟩ := hs h
  obtain ⟨fv,hv'⟩ := hs' h
  obtain ⟨hf,he⟩ := collision_add fu fv
  refine ⟨hf,?_⟩
  have hh := hu'.add hv'
  rw [← he] at hh
  exact hh

theorem onFlight.scale (hu : onFlight m u a y z d) (k : ℝ) :
    onFlight m (k • u) a y z d := by
  intro l r hl hlr hr ht
  obtain ⟨au,du⟩ := hu l r hl hlr hr ht
  refine ⟨au.const_mul k,?_⟩
  filter_upwards [du] with s hs
  intro h
  obtain ⟨fu,hu'⟩ := hs h
  obtain ⟨hf,he⟩ := collision_scale fu k
  refine ⟨hf,?_⟩
  have hh := hu'.const_mul k
  rw [← he] at hh
  exact hh

theorem Linear.sum (hu : Linear m α u) (hv : Linear m α v) :
    Linear m α (u+v) := by
  refine ⟨hu.measurable.add hv.measurable,?_⟩
  filter_upwards [hu.paths,hv.paths] with a ha ha'
  intro h
  filter_upwards [ha h,ha' h] with y hy hy'
  filter_upwards [hy,hy'] with z hz hz'
  filter_upwards [hz,hz'] with d hd hd'
  exact ⟨reflection_add hd.1 hd'.1,hd.2.sum hd'.2⟩

theorem Linear.scale (hu : Linear m α u) (k : ℝ) :
    Linear m α (k • u) := by
  refine ⟨measurable_const.mul hu.measurable,?_⟩
  filter_upwards [hu.paths] with a ha
  intro h
  filter_upwards [ha h] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd
  exact ⟨reflection_scale hd.1 k,hd.2.scale k⟩

theorem Member.regular (hu : Member m α q u) (hq : 5 < q) : Regular u :=
  hu.toLinear.regular hq hu.decay

theorem Member.sum (hu : Member m α q u) (hv : Member m α q v) (hq : 5 < q) :
    Member m α q (u+v) := by
  refine ⟨hu.toLinear.sum hv.toLinear,hu.decay.sum hv.decay,?_⟩
  simpa only [zero_add] using hu.nullMass.sum hv.nullMass (hu.regular hq) (hv.regular hq)

theorem Member.scale (hu : Member m α q u) (k : ℝ) : Member m α q (k • u) := by
  refine ⟨hu.toLinear.scale k,hu.decay.scale k,?_⟩
  simpa only [mul_zero] using hu.nullMass.scale k

theorem Member.translate (hu : Member m α q u) (s : Past) :
    Member m α q (earlier s u) :=
  ⟨hu.toLinear.translate s,hu.decay.earlier s,hu.nullMass.earlier s⟩

/-- Observations identify histories which agree almost everywhere in
space at each nonpositive time. No choice of representatives in an
uncountable intersection is needed. -/
def solutions (m α q : ℝ) (hq : 5 < q) : Submodule ℝ (Window → ℝ) where
  carrier := {w | ∃ u, Member m α q u ∧ observe u = w}
  zero_mem' := ⟨0,zero_member m α q,observe_zero⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨_,hu.sum hv hq,observe_add (hu.regular hq) (hv.regular hq)⟩
  smul_mem' := by
    rintro k _ ⟨u,hu,rfl⟩
    exact ⟨_,hu.scale k,observe_scale u k⟩

theorem shift_closed {hq : 5 < q} (s : Past) (w : Window → ℝ)
    (hw : w ∈ solutions m α q hq) : w ∘ back s ∈ solutions m α q hq := by
  obtain ⟨u,hu,rfl⟩ := hw
  exact ⟨_,hu.translate s,observe_earlier s u⟩

end
end Column.Ancient
