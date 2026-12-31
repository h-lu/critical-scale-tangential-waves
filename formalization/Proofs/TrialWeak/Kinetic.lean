module
public import Proofs.TrialWeak.Green

/-! Cosine projection contracts the weak kinetic energy. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect Finset
open scoped RealInnerProductSpace
variable {f g h : Field} {v : Jet}

lemma M_add_left (hf : Wall.L sqr f) (hg : Wall.L sqr g) (hh : Wall.L sqr h) :
    M (f+g) h = M f h + M g h := by
  rw [M,add_mul,J,integral_add' (hf.integrable_mul hh) (hg.integrable_mul hh)]
  rfl

lemma M_sub_left (hf : Wall.L sqr f) (hg : Wall.L sqr g) (hh : Wall.L sqr h) :
    M (f-g) h = M f h - M g h := by
  rw [M,sub_mul,J,integral_sub' (hf.integrable_mul hh) (hg.integrable_mul hh)]
  rfl

lemma M_sub_square (hf : Wall.L sqr f) (hg : Wall.L sqr g) :
    M (f-g) (f-g) = M f f - 2*M f g + M g g := by
  rw [M_sub_left hf hg (hf.sub hg),M_sym f,M_sym g (f-g),M_sub_left hf hg hf,
    M_sub_left hf hg hg,M_sym g f]
  ring

lemma M_diagonal (hf : Wall.L sqr f) (hg : Wall.L sqr g) :
    2*M f g ≤ M f f + M g g := by
  have h := M_pos (f-g)
  rw [M_sub_square hf hg] at h
  linarith only [h]

def derivPair (k : ℝ) (v : Jet) (f : Field) : ℝ :=
  M (dx f) v.2.1/81 + (k/π)^2 * M (dy f) v.2.2

def energy (k : ℝ) (v : Jet) : ℝ :=
  M v.2.1 v.2.1/81 + (k/π)^2 * M v.2.2 v.2.2

lemma pair_add (hv : SquareJet sqr v) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (k : ℝ) :
    derivPair k v (f+g) = derivPair k v f + derivPair k v g := by
  rw [derivPair,derivPair,derivPair,dx_add (hf.differentiable (by decide))
    (hg.differentiable (by decide)),dy_add (hf.differentiable (by decide))
    (hg.differentiable (by decide)),M_add_left (square_l2 (diff_dx hf).continuous)
    (square_l2 (diff_dx hg).continuous) hv.2.1,M_add_left (square_l2 (diff_dy hf).continuous)
    (square_l2 (diff_dy hg).continuous) hv.2.2]
  ring

lemma pair_scale (k a : ℝ) (v : Jet) (f : Field) :
    derivPair k v (a • f) = a * derivPair k v f := by
  rw [derivPair,derivPair,dx_smul,dy_smul,M_smul,M_smul]
  ring

lemma Form.projection (hv : Form v) (s : Finset Idx) (k : ℝ) :
    derivPair k v (proj s id v.1) = K k (proj s id v.1) (proj s id v.1) := by
  have ht (r : Finset Idx) :
      derivPair k v (proj r id v.1) = ∑ i ∈ r, coef id v.1 i * (val k i * M (e i) v.1) := by
    induction r using Finset.induction_on with
    | empty => simp [proj,comb,derivPair]
    | @insert i r hi ih =>
      rw [proj,comb,sum_insert hi,← comb,pair_add (f:=coef id v.1 i • e (id i)) hv.square
        ((smooth (id i)).const_smul (coef id v.1 i)) (comb_smooth ..),pair_scale,← proj,ih,sum_insert hi]
      have he : derivPair k v (e i) = val k i * M (e i) v.1 := hv.green i k
      simp only [id_eq,he]
  have hr : InjOn (id : Idx → Idx) s := injOn_id _
  rw [ht,proj,K_comb_sq hr]
  exact sum_congr rfl fun i _ => by
    have := wt_pos i
    simp only [coef,id_eq]
    field_simp

lemma Form.contract (hv : Form v) (s : Finset Idx) (k : ℝ) :
    K k (proj s id v.1) (proj s id v.1) ≤ energy k v := by
  have hp := proj_smooth s id v.1
  have hx := M_diagonal (square_l2 (diff_dx hp).continuous) hv.square.2.1
  have hy := M_diagonal (square_l2 (diff_dy hp).continuous) hv.square.2.2
  have hh := hv.projection s k
  unfold derivPair K at hh
  unfold K energy
  linarith only [hh,hx,mul_le_mul_of_nonneg_left hy (sq_nonneg (k/π))]

end Tangential.TrialWeak
