module
public import Proofs.Floquet.Test

/-! Passage from a graph eigenvector to a classical solution on the cover. -/
@[expose] public noncomputable section
namespace Tangential.Floquet
open Set Filter Galerkin MeasureTheory
open scoped Topology ContDiff
variable {c : Cells} {T k a : ℝ} {b : Frame c T} {w : D T} {x : Space T}

lemma row_limit {f g : ℕ → D T}
    (h : Tendsto (fun n => row b (b.input w) k a (b.input (f n)) (b.input (g n)))
      atTop (𝓝 0)) :
    LocalLimit (fun n => coordOp c w.val k a (f n).val (g n).val) 0 := by
  choose v he hv using fun n => row_input b w (f n) (g n) k a
  simp_rw [← hv]
  apply LocalLimit.of_mass b.pos _ (Core.zero T).period (Core.zero T).smooth.continuous (fun n => (v n).good)
  refine ⟨fun n => (v n).good.l2,(Core.zero T).l2,?_⟩
  change Tendsto (fun n => D.embed (v n)) atTop (𝓝 (D.embed (0 : D T)))
  simp_rw [he,map_zero]
  exact h

lemma lift_reg_re (h : residual b (b.input w) k a x = 0) :
    ContDiff ℝ 2 (Complex.re ∘ lift b k x) ∧ ∀ p,
    lap (Complex.re ∘ lift b k x) p = (2*c.U w.val p-a)*(Complex.re ∘ lift b k x) p := by
  obtain ⟨f,hf⟩ := b.approximate x.ofLp.re
  obtain ⟨g,hg⟩ := b.approximate x.ofLp.im
  have hL := (LocalLimit.of_mass b.pos (b.in_mass hf) (b.period _) (b.B _).continuous
    (fun n => (f n).good)).rotate (LocalLimit.of_mass b.pos (b.in_mass hg)
      (b.period _) (b.B _).continuous (fun n => (g n).good)) k
  have ht := ((residual b (b.input w) k a).continuous.tendsto x).comp (mk_tendsto hf hg)
  rw [h] at ht
  have hr := ((reP (H T)).continuous.tendsto _).comp ht
  have hi := ((imP (H T)).continuous.tendsto _).comp ht
  simp only [Function.comp_def,reP_apply,imP_apply,residual_re,residual_im,mk_re,mk_im,
    WithLp.ofLp_zero,TauCeti.Complexification.zero_re,TauCeti.Complexification.zero_im] at hr hi
  have hl := (row_limit (f:=f) (g:=g) (w:=w) (b:=b) (k:=k) (a:=a) hr).rotate
    (row_limit (f:=g) (g:=fun n => -f n) (w:=w) (b:=b) (k:=k) (a:=a) (by simpa only [map_neg])) k
  rw [show rot k 0 0 = 0 by simp [rot]] at hl
  let V : Field := fun p => 2*c.U w.val p - a
  have hv : ContDiff ℝ 1 V := by
    have hu : ContDiff ℝ ∞ (c.U w.val) :=
      (b.lines.isUpper.smooth.comp contDiff_fst).sub w.good.smooth
    exact (contDiff_const.mul (hu.of_le (by simp))).sub contDiff_const
  have hp := (hL.mul hv.continuous).sub hl
  rw [sub_zero] at hp
  rw [lift_re]
  refine hL.poisson hv (fun n => rot_reg (by simp) k (c2 (f n).good.smooth)
    (c2 (g n).good.smooth)) ?_
  have he (n) : lap (rot k (f n).val (g n).val) =
      V*rot k (f n).val (g n).val -
      rot k (coordOp c w.val k a (f n).val (g n).val) (coordOp c w.val k a (g n).val (-f n).val) :=
    funext (lap_rot c w.val k a (c2 (f n).good.smooth) (c2 (g n).good.smooth))
  simp_rw [he]
  exact hp

lemma lift_reg_im (h : residual b (b.input w) k a x = 0) :
    ContDiff ℝ 2 (Complex.im ∘ lift b k x) ∧ ∀ p,
    lap (Complex.im ∘ lift b k x) p = (2*c.U w.val p-a)*(Complex.im ∘ lift b k x) p := by
  have he : Complex.im ∘ lift b k x = Complex.re ∘ lift b k ((-Complex.I) • x) := by
    rw [lift_im,lift_re]
    simp
  rw [he]
  apply lift_reg_re
  rw [map_smul,h,smul_zero]

end Tangential.Floquet
