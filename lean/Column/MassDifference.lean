-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ModeFlux

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {a m n q r : ℝ} {F G : C(Site,ℝ)}

def partner (a m : ℝ) (F G : C(Site,ℝ)) :=
  avg (turn (transport a m F)*sourceAt G)

def defect (a m n : ℝ) (F G : C(Site,ℝ)) :=
  avg (turn (transport a m F)*(sourceAt G-transport a n G))

theorem partner_nonneg (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hF : mode a m q 1 F) (hG : mode a n q r G) : 0 ≤ partner a m F G :=
  avg_nonneg fun x w =>
    mul_nonneg (transport_nonneg ha hm hF.2.1 x (reflected w)) (hG.2.1 _)

theorem gain_pair (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hn : 0 < n) (hq : 5 ≤ q)
    (hF : mode a m q 1 F) (hG : mode a n q r G) :
    avg (turn (sourceAt F)*transport a n G) = r*partner a m F G := by
  have hq' : 2 < q := by linarith
  have hf := (transport_regular ha hm F).flip
  have hg := transport_regular ha hn G
  unfold partner
  rw [((source_regular F).flip.mul hg).avg_height,(hf.mul (source_regular G)).avg_height,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have h := gain_symmetry hq (hf.slice_meas x) (hg.slice_meas x)
    (fun w => hF.transport_unit ha hm x (reflected w)) (hG.transport_unit ha hn x)
  have hs (w : Direction) :
      angularGain q (turn (transport a m F) x) w = sourceAt F x (reflected w) := by
    exact (gain_flip hq (transport_meas_direction ha hm F x) (hF.transport_unit ha hm x) w).trans
      ((hF.gain ha hm hq' x _).trans (one_mul _))
  simp only [hs,hG.gain ha hn hq'] at h
  refine h.trans ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  exact mul_left_comm _ _ _

/-- Compare a critical mode at mass m with any positive-radius mode at n.
The boundary terms cancel since both modes use the same accommodation. -/
theorem mass_difference (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hn : 0 < n) (hq : 5 ≤ q)
    (hF : mode a m q 1 F) (hG : mode a n q r G) :
    m*(r-1)*partner a m F G = (n-m)*defect a m n F G := by
  have hf := (transport_regular ha hm F).flip
  have hg := transport_regular ha hn G
  have he : m*avg ((turn (sourceAt F)-turn (transport a m F))*transport a n G) =
      n*defect a m n F G := mixed_balance ha hm hn F G
  have hb : defect a m n F G = partner a m F G - avg (turn (transport a m F)*transport a n G) := by
    rw [defect,mul_sub,avg_sub (hf.mul (source_regular G)) (hf.mul hg),partner]
  rw [sub_mul,avg_sub ((source_regular F).flip.mul hg) (hf.mul hg),gain_pair ha hm hn hq hF hG] at he
  linear_combination he + m*hb

theorem mass_sign (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hn : 0 < n) (hq : 5 ≤ q)
    (hF : mode a m q 1 F) (hG : mode a n q r G) (hd : 0 < defect a m n F G)
    (hne : n ≠ m) : 0 < (n-m)*(r-1) := by
  have hp := partner_nonneg ha hm hF hG
  have he := mass_difference ha hm hn hq hF hG
  have ht : 0 < (n-m)^2*defect a m n F G :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hd
  apply pos_of_mul_pos_right (a := m*partner a m F G) _ (mul_nonneg hm.le hp)
  rw [show m*partner a m F G*((n-m)*(r-1)) = (n-m)*(m*(r-1)*partner a m F G) by ring,he]
  exact (show (n-m)*((n-m)*defect a m n F G) = (n-m)^2*defect a m n F G by ring).symm ▸ ht

end
end Column.Slab
