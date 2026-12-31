module
public import Proofs.Period.Domain

/-! A single excluded linear functional and one negative trial
direction suffice for an absolute gap. The algebra works on the
graph without choosing any spectral projection. -/
@[expose] public noncomputable section
namespace Tangential.PeriodLaw
open Galerkin Set
variable {c : Cells} {V : Line} {U f g w : Field} {T d a : ℝ}

def linearized (V : Line) (U f : Field) := A V f - (2:ℝ) • (U*f)
def defect (V : Line) (U : Field) := A V U - U*U

def Gap (V : Line) (T : ℝ) (U : Field) (d : ℝ) :=
  ∀ f, Domain V T f → d * N T f ≤ N T (linearized V U f)

def Second (V : Line) (T : ℝ) (U : Field) (d : ℝ) :=
  ∃ l : Field →ₗ[ℝ] ℝ, ∀ f, Domain V T f → l f = 0 →
    d * N T f ^ 2 ≤ pair (some T) f (linearized V U f)

lemma linearized_add (V : Line) (U : Field) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    linearized V U (f+g) = linearized V U f + linearized V U g := by
  rw [linearized,linearized,linearized,A_add V hf hg,mul_add,smul_add]
  abel

lemma linearized_smul (V : Line) (U f : Field) (a : ℝ) :
    linearized V U (a • f) = a • linearized V U f := by
  rw [linearized,linearized,A_smul,mul_smul_comm,smul_sub,smul_comm (2:ℝ)]

lemma Domain.linear (h : Domain V T f) (hu : Continuous U) (hb : BoundedField U) :
    L2Cell (some T) (linearized V U f) :=
  h.image.sub (((massNorm_mul h.mass hu hb.le_sup).1).const_smul _)

lemma Domain.adjoint (h : Domain c.upper T f) (k : Domain c.upper T g)
    (hc : c.Lines) (ht : 0 < T) (hu : Continuous U) (hb : BoundedField U) :
    pair (some T) f (linearized c.upper U g) = pair (some T) g (linearized c.upper U f) := by
  have hv := (massNorm_mul h.mass hu hb.le_sup).1
  have hw := (massNorm_mul k.mass hu hb.le_sup).1
  rw [linearized,linearized,pair_comm _ f,pair_comm _ g,
    pair_sub k.image (hw.const_smul _) h.mass,pair_sub h.image (hv.const_smul _) k.mass,
    pair_smul,pair_smul,pair_comm _ (A c.upper g),h.green hc ht k]
  congr 2
  simp only [pair,Pi.mul_apply,mul_right_comm]

lemma gap_algebra {x y z : ℝ} (hd : 0 < d) (hz : 0 ≤ z)
    (h : d*(x^2+y^2) ≤ 2*(y*z)) : d*x ≤ z := by
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left h hd.le
  have hl := pow_lt_pow_left₀ hn hz (by decide : (2:ℕ) ≠ 0)
  nlinarith only [hh,hl,sq_nonneg (d*y-z)]

lemma gap_vector {y z : Field} (hd : 0 < d) (hf : L2Cell (some T) f)
    (hw : L2Cell (some T) w) (hy : L2Cell (some T) y) (hz : L2Cell (some T) z)
    (he : pair (some T) f z = pair (some T) w y)
    (hn : pair (some T) w z ≤ -d * N T w ^ 2)
    (hl : d * N T (f+w)^2 ≤ pair (some T) (f+w) (y+z)) :
    d * N T f ≤ N T y := by
  apply gap_algebra (y:=N T (f+(2:ℝ) • w)) hd (massNorm_nonneg ..)
  apply le_trans _ (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (pair_abs_le (hf.add (hw.const_smul (2:ℝ))) hy)) (by norm_num : (0:ℝ) ≤ 2))
  unfold N at hn hl ⊢
  rw [massNorm_sq] at hn
  rw [massNorm_sq,pair_add hf hw (hf.add hw),pair_comm _ f (f+w),pair_comm _ w (f+w),
    pair_add hf hw hf,pair_add hf hw hw,pair_comm _ w f,
    pair_comm _ (f+w) (y+z),pair_add hy hz (hf.add hw),pair_comm _ y,pair_comm _ z,
    pair_add hf hw hy,pair_add hf hw hz] at hl
  have h2 : L2Cell (some T) ((2:ℝ) • w) := hw.const_smul _
  rw [massNorm_sq,massNorm_sq,pair_add hf h2 (hf.add h2),pair_comm _ f (f+_),
    pair_comm _ _ (f+_),pair_add hf h2 hf,pair_add hf h2 h2,
    pair_add hf h2 hy,pair_smul,pair_smul_right,pair_smul,pair_smul_right,pair_smul,
    pair_comm _ w f]
  linarith only [hl,hn,he]

end Tangential.PeriodLaw
