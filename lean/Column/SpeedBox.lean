-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

def speedBox (a b H : ℝ) := {v : V | v 0 ∈ Ioc a b ∧ horizontal H v}

theorem speedBox_meas (a b H : ℝ) : MeasurableSet (speedBox a b H) := by
  have hm (i : Fin 3) : Measurable (fun v : V => v i) := by fun_prop
  exact (hm 0 measurableSet_Ioc).inter
    ((hm 1 measurableSet_Ioc).inter (hm 2 measurableSet_Ioc))

theorem box_volume (a b H : ℝ) :
    volume (speedBox a b H) = ENNReal.ofReal (b-a) * (ENNReal.ofReal H)^2 := by
  have he : plus ⁻¹' speedBox a b H =
      Ioc a b ×ˢ (Ioc (-H/2) (H/2) ×ˢ Ioc (-H/2) (H/2)) := by
    ext q
    simp [plus_cart,speedBox,horizontal]
  rw [← full_plus.map_eq,Measure.map_apply plus_meas (speedBox_meas _ _ _),he]
  change ((volume : Measure ℝ).prod (volume.prod volume)) _ = _
  rw [Measure.prod_prod,Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc,
    show H/2- -H/2=H by ring,sq]

theorem box_finite (a b H : ℝ) : volume (speedBox a b H) < ⊤ := by
  rw [box_volume]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

theorem box_real {a b H : ℝ} (hab : a ≤ b) (hH : 0 ≤ H) :
    volume.real (speedBox a b H) = (b-a)*H^2 := by
  rw [measureReal_def,box_volume,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab),ENNReal.toReal_ofReal hH]

theorem in_speedBox {A H x : ℝ} {v : V} (hA : 1 ≤ A) (hx : 0 ≤ x)
    (hv : (x,v) ∈ strip A H) : v ∈ speedBox (-3*A) (3*A) H ∧ ‖v‖ ≤ 3*A := by
  have hu : ‖v‖^2/2 + 1*x ≤ 4*A^2 := hv.1.2
  have hs : ‖v‖ < 3*A := by nlinarith
  have h := abs_lt.mp ((uq_first v).trans_lt hs)
  exact ⟨⟨⟨by linarith [h.1],h.2.le⟩,hv.2⟩,hs.le⟩

end
end Column.HTheorem
