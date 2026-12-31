module
public import Proofs.Jet.Bootstrap

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {p : Field} {δ : ℝ}

lemma scale_depth (n : ℕ) : Depth δ n scale := by
  induction n with
  | zero => exact ⟨Eventually.of_forall (fun _ _ => contDiff_const),fun _ _ _ _ => expands_scale _⟩
  | succ n ih =>
    have hx : X scale = 0 := by funext t y z; simp [X,dx,scale]
    have hy : Y scale = 0 := by funext t y z; simp [Y,dy,scale]
    exact ⟨ih,hx.symm ▸ Depth.zero _ _,hy.symm ▸ Depth.zero _ _⟩

lemma read_x (hp : ContDiff ℝ ∞ p) (g : Geometry) : X (read g p) = scale * read g (dx p) := by
  funext t y
  exact Blowup.lens_x (hp.differentiable (by simp)) (g.γ y) t

lemma read_y (hp : ContDiff ℝ ∞ p) (g : Geometry) : Y (read g p) = scale * read g (dy p) := by
  funext t y
  exact Blowup.lens_y (hp.differentiable (by simp)) (g.γ y) t

lemma read_reg (hp : ContDiff ℝ ∞ p) (g : Geometry) : Reg (read g p) :=
  Eventually.of_forall fun h y => Blowup.lens_smooth hp (g.γ y) h

namespace Chart
variable (b : Chart g)

lemma read_depth (hp : ContDiff ℝ ∞ p) (n : ℕ) : Depth b.δ n (read g p) := by
  induction n generalizing p with
  | zero => exact ⟨read_reg hp g,fun _ _ hd _ => (b.expands hp _).shrink hd.le⟩
  | succ n ih =>
    refine ⟨ih hp,?_,?_⟩
    · rw [read_x hp]
      exact (scale_depth _).mul (ih (dx_smooth hp))
    rw [read_y hp]
    exact (scale_depth _).mul (ih (dy_smooth hp))

lemma Q_reg : Reg b.Q :=
  (read_reg b.q_reg g).mono fun t ht y => ((ht y).sub contDiff_const).const_smul t⁻¹

lemma Q_depth (n : ℕ) : Depth b.δ n b.Q := by
  induction n with
  | zero => exact ⟨b.Q_reg,fun _ _ hd _ => (b.Q_series _).shrink hd.le⟩
  | succ n ih =>
    refine ⟨ih,(b.read_depth (dx_smooth b.q_reg) _).of_same b.Q_reg.x (Same.of_eq ?_),
      (b.read_depth (dy_smooth b.q_reg) _).of_same b.Q_reg.y (Same.of_eq ?_)⟩
    · filter_upwards [small_one] with h hh y
      change dx (h⁻¹ • (read g b.q h y - 0)) = _
      rw [sub_zero,dx_smul]
      change h⁻¹ • X (read g b.q) h y = _
      rw [read_x b.q_reg]
      exact inv_smul_smul₀ hh.1.ne' _
    filter_upwards [small_one] with h hh y
    change dy (h⁻¹ • (read g b.q h y - 0)) = _
    rw [sub_zero,dy_smul]
    change h⁻¹ • Y (read g b.q) h y = _
    rw [read_y b.q_reg]
    exact inv_smul_smul₀ hh.1.ne' _

lemma forcing_depth (n : ℕ) : Depth b.δ n b.forcing := by
  rw [forcing,← zero_sub]
  exact ((Depth.zero _ _).sub ((b.Q_depth n).mul (b.Q_depth n))).sub
    ((scale_depth n).mul (b.read_depth b.p_reg n))

end Chart

end Tangential.Wall.Jet
