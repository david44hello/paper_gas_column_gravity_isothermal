-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ScaleAC
public import Column.ScaleCollisions
public import Column.ScaleFlux

@[expose] public section
namespace Column.Units
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Versions
variable {f : Gas} {g b α : ℝ}

theorem slice_scale (f : Gas) (g b a d u : ℝ) :
    slice (convertGas g b f) 1 a d u =
      velocity b (b^5/g) (slice f g (b*a) (b*d) (b*u)) := by
  unfold slice convertGas
  rw [height_scale,div_one,show b/g*(d+u)=(b*d+b*u)/g by ring]

theorem wall_scale (hb : 0 < b) {a y z d : ℝ}
    (h : Wall f g (b^2) α (b*a) (b*y) (b*z) (b*d)) :
    Wall (convertGas g b f) 1 1 α a y z d := by
  intro hd
  have hout : convertGas g b f (d/1) 0 = velocity b (b^5/g) (f (b*d/g) 0) := by
    unfold convertGas
    rw [div_one,mul_zero,show b/g*d=b*d/g by ring]
  rw [trace_scale,trace_scale,hout,outgoing_scale hb,vel_scale,
    mul_zero,show b*(2*a) = 2*(b*a) by ring,show b*(d-2*a)=b*d-2*(b*a) by ring,
    h (mul_pos hb hd)]
  ring

theorem source_scale (hg : 0 < g) (hb : 0 < b) (f : Gas) (a y z d u : ℝ) :
    (gain (slice (convertGas g b f) 1 a d u) (vel a y z u) -
      loss (convertGas g b f) 1 a y z d u * traceVal (convertGas g b f) 1 a y z d u)/1 =
    b^5/g * (((gain (slice f g (b*a) (b*d) (b*u)) (vel (b*a) (b*y) (b*z) (b*u)) -
      loss f g (b*a) (b*y) (b*z) (b*d) (b*u) *
        traceVal f g (b*a) (b*y) (b*z) (b*d) (b*u))/g)*b) := by
  unfold loss
  rw [trace_scale,slice_scale,gain_scale hb,freq_scale hb,vel_scale]
  field_simp

theorem segment_scale (hg : 0 < g) (hb : 0 < b) (q : Launch) {l r : ℝ} (hlr : l ≤ r)
    (h : Versions.segment f g (convertLabel b q) (b*l) (b*r)) :
    Versions.segment (convertGas g b f) 1 q l r := by
  rcases q with ⟨⟨a,y,z⟩,d⟩
  simp only [Versions.segment,convertLabel] at h ⊢
  have he : traceVal (convertGas g b f) 1 a y z d =
      (fun u => b^5/g * traceVal f g (b*a) (b*y) (b*z) (b*d) (b*u)) :=
    funext (trace_scale f g b a y z d)
  constructor
  · rw [he]
    exact ac_scale hb h.1 _
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume hb.ne').ae h.2] with u hu hmem
  rw [uIcc_of_le hlr] at hmem
  have hi : b*u ∈ uIcc (b*l) (b*r) := by
    rw [uIcc_of_le (mul_le_mul_of_nonneg_left hlr hb.le)]
    exact ⟨mul_le_mul_of_nonneg_left hmem.1 hb.le,mul_le_mul_of_nonneg_left hmem.2 hb.le⟩
  have hd := hu hi
  have hd' : HasDerivAt (fun x : ℝ => b*x) b u := by
    simpa using (hasDerivAt_id' u).const_mul b
  rw [source_scale hg hb,he]
  exact (hd.comp u hd').const_mul (b^5/g)

theorem paths_scale (hg : 0 < g) (hb : 0 < b) {T : ℝ}
    (hf : Flow f g (b^2) α (Icc 0 (g*T))) :
    ∀ᵐ q : Launch, pathLaw (convertGas g b f) 1 1 α (Icc 0 (g*T/b)) q := by
  have hreal := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hb.ne'
  have hmap : QuasiMeasurePreserving (convertLabel b) volume volume :=
    (hreal.prodMap (hreal.prodMap hreal)).prodMap hreal
  have hq : ∀ᵐ q : Launch, pathLaw f g (b^2) α (Icc 0 (g*T)) (convertLabel b q) :=
    hmap.ae hf.paths
  have htime (s : ℝ) (hs : s ∈ Icc 0 (g*T/b)) : b*s ∈ Icc 0 (g*T) :=
    ⟨mul_nonneg hb.le hs.1,(mul_comm b s).le.trans ((le_div_iff₀ hb).mp hs.2)⟩
  filter_upwards [hq] with q hh ha
  obtain ⟨hw,hac⟩ := hh (mul_pos hb ha)
  refine ⟨fun hd => wall_scale hb (hw (htime _ hd)),?_⟩
  intro l r hl hlr hr ht hs
  refine segment_scale hg hb q hlr (hac _ _ (mul_nonneg hb.le hl)
    (mul_le_mul_of_nonneg_left hlr hb.le) ?_ ?_ ?_)
  · change b*r ≤ 2*(b*q.1.1)
    nlinarith
  · simpa only [convertLabel,mul_add] using htime _ ht
  · simpa only [convertLabel,mul_add] using htime _ hs

end
end Column.Units
