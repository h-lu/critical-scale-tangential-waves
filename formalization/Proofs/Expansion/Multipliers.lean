module
public import Proofs.Expansion.Laurent

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

open Rates
variable {δ T : ℝ} {u : Line}

lemma higher_const {k : ℝ → ℝ} (hk : Laurent δ (fun t _ => k t)) (n : ℕ) :
    Higher (Laurent δ) n (fun t _ => k t) := by
  induction n generalizing k with
  | zero => exact ⟨fun _ => contDiff_const,hk⟩
  | succ n ih =>
    have h0 := ih (k:=fun _ => 0) Series.zero.laurent
    have hx (t : ℝ) : dx (fun _ => k t) = 0 := by funext p; simp [dx]
    have hy (t : ℝ) : dy (fun _ => k t) = 0 := by funext p; simp [dy]
    refine ⟨ih hk,?_,?_⟩ <;> simp only [hx,hy] <;> exact h0

def sCoord : Data := fun _ p => p.2
def coeffY (u : Line) : Data := fun _ p => u p.1

lemma higher_y (δ : ℝ) (n : ℕ) (hu : ContDiff ℝ ∞ u) (hp : Function.Periodic u T) (ht : 0 < T) :
    Higher (Laurent δ) n (coeffY u) := by
  induction n generalizing u with
  | zero =>
    have hk : IsCompact (range u) := by
      rw [← hp.image_Icc ht 0]
      exact isCompact_Icc.image hu.continuous
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn continuousOn_id
    have hf : Nice (plain (liftLine u)) := by
      refine ⟨fun y => contDiff_const (c:=u y),|B|+1,by positivity,0,fun y z => ?_⟩
      have he : |u y| ≤ B := hB _ (mem_range_self _)
      simp only [plain,liftLine,pow_zero,mul_one]
      exact he.trans (by linarith [le_abs_self B])
    exact ⟨fun _ => hu.comp contDiff_fst,Series.laurent fun _ => Expands.constant hf⟩
  | succ n ih =>
    refine ⟨ih hu hp,ih (contDiff_infty_iff_deriv.mp hu).2 hp.deriv,?_⟩
    have he : (fun i => dy (coeffY u i)) = 0 := by funext t p; simp [dy,coeffY]
    rw [he]
    exact higher_const (k:=fun _ => 0) Series.zero.laurent _

lemma higher_s (δ : ℝ) (n : ℕ) : Higher (Laurent δ) n sCoord := by
  induction n with
  | zero =>
    have hf : Nice (plain Prod.snd) := by
      refine ⟨fun _ => contDiff_fst,1,one_pos,1,fun y z => ?_⟩
      rw [pow_one,one_mul]
      exact (show |z.1| ≤ ‖z‖ from norm_fst_le z).trans (Jet.norm_le _)
    exact ⟨fun _ => contDiff_snd,Series.laurent fun _ => Expands.constant hf⟩
  | succ n ih =>
    have hx : (fun i => dx (sCoord i)) = 0 := by funext t p; simp [dx,sCoord]
    have hy : (fun i => dy (sCoord i)) = 1 := by funext t p; simp [dy,sCoord]
    have h1 : Nice (1:Sheet) := ⟨fun _ => contDiff_const,1,one_pos,0,by simp [Major]⟩
    refine ⟨ih,?_,?_⟩
    · rw [hx]
      exact higher_const (k:=fun _ => 0) Series.zero.laurent _
    rw [hy]
    exact higher_const (k:=fun _ => 1) (Series.laurent fun _ => Expands.constant h1) _

end Tangential.Wall.Expansion
