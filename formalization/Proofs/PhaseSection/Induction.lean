module
public import Proofs.PhaseSection.Rotate

/-! Each use of the transport equation gains one power of the small parameter. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseBuild PhaseInterior PhaseBracket PhaseLine PhaseBound
open PhaseDecay hiding wave
open PhaseFlux PhaseUpper PhaseAverage

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y ρ : ℝ} {x : WPoint} {q p : Point} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v w : Data} {F G : ℝ → Data} {f : Profile}

variable (d : Built g c A I)

lemma slow_derivative (h : Bounded (bandD I) n (form d + 1)) :
    Bounded (bandD I) (n+1) ((fun t _ => t) * PhaseBound.diff slow (form d)) := by
  have he : PhaseBound.diff slow (form d + 1) = PhaseBound.diff slow (form d) := by
    funext t p
    change fderiv ℝ (fun q => form d t q + 1) p slow = _
    rw [fderiv_add_const]
    rfl
  have hh := h.next slow
  rw [he] at hh
  have ht : Bounded (bandD I) 1 (fun t _ => t) := by simpa only [pow_one] using powers (bandD I) 1
  rw [add_comm]
  exact ht.mul hh

lemma angular (h : Bounded (bandD I) n (form d + 1)) :
    Bounded (bandD I) (n+1) (fun t => turn (form d t)) := by
  have hh := (reciprocal d).mul ((transport d (n+1)).sub (slow_derivative d h))
  rw [zero_add] at hh
  refine hh.congr ?_
  filter_upwards [d.valid,positive d] with t ht hh p hp
  have hc := (invariant d ht).smooth p (zone_patch d hp)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (hh p hp))] with y hy
  simp only [Pi.mul_apply,Pi.inv_apply,Pi.sub_apply,driven,direction,PhaseBracket.speed,
    turn,PhaseBound.diff,map_add,map_smul,smul_eq_mul,add_sub_cancel_left]
  exact inv_mul_cancel_left₀ hy.ne' _

lemma improve (h : Bounded (bandD I) n (fun t => turn (form d t))) :
    Bounded (bandD I) n (form d + 1) := by
  have ho := opened d.geo c
  have hs := stable_patch g c
  have hh := PhaseAverage.bounded (F:=fun t => turn (form d t))
    (D:=bandD I) (sweep_motion ho hs) (fun _ => zone_patch d) (fun _ r _ _ hp => in_zone hp r)
    continuous_kernel (d.valid.mono (fun _ ht => smooth_turn ho (smooth d ht))) h
  refine ((average d n).add hh).congr ?_
  filter_upwards [d.valid] with t ht p hp
  filter_upwards [ho.mem_nhds (zone_patch d hp)] with y hy
  change rotationAverage (form d t) y + 1 + avg tau sweepL kernel (turn (form d t)) y =
    form d t y + 1
  rw [add_right_comm,recover ho hs (smooth d ht) hy]

theorem flat_area (n : ℕ) : Bounded (bandD I) n (form d + 1) := by
  induction n with
  | zero => exact (bounded d).add (const _ 1)
  | succ n ih => exact improve d (angular d ih)

end Tangential.PhaseSection
