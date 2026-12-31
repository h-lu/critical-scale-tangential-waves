module
public import Proofs.Frozen.Line

/-! A positive action has exactly one bounded direction. Convert
translation in the physical period to differentiation in the angle. -/
@[expose] public noncomputable section
namespace Tangential.Frozen
open Set
variable {c : Cells} {F : ℝ → Field} {P : Line} {κ j : ℝ}

def K (c : Cells) (κ j : ℝ) := third κ * c.k j
def profile (c : Cells) (κ j s θ : ℝ) := twoThirds κ * c.F j (third κ*s,θ)
def U (c : Cells) (κ j α : ℝ) : Field := fun p =>
  twoThirds κ*c.upper (third κ*p.1) - profile c κ j p.1 (K c κ j*p.2+α)
def dir (c : Cells) (κ j α : ℝ) : Field := fun p =>
  deriv (profile c κ j p.1) (K c κ j*p.2+α)

lemma at_angle (h : ActionData c F P) (hj : j ∈ Ioo 0 c.jMax) (κ α : ℝ) (p : Pt) :
    (K c κ j*p.2+α)/c.k j = third κ*p.2 + α/c.k j := by
  have hp := h.k_pos hj
  unfold K
  field_simp

lemma potential (h : ActionData c F P) (hj : j ∈ Ioo 0 c.jMax)
    (hk : 0 < κ) (α : ℝ) : U c κ j α =
      third κ ^ 2 • dilate (shift (c.U (c.W (tau/c.k j))) (α/c.k j)) (third κ) := by
  ext p
  simp only [U,profile,Cells.F,ite_eq_right hj.1.ne',at_angle h hj,third_sq hk,
    Pi.smul_apply,smul_eq_mul,dilate,shift,Cells.U,Pi.sub_apply,liftLine,mul_sub]

lemma direction (h : ActionData c F P) (hj : j ∈ Ioo 0 c.jMax)
    (κ α : ℝ) : dir c κ j α =
      (twoThirds κ / c.k j) •
        dilate (shift (dy (c.W (tau/c.k j))) (α/c.k j)) (third κ) := by
  have hw := h.planar.wave (h.physical hj).1
  have hd := hw.1.1.1.differentiable (by decide)
  ext p
  let t := K c κ j*p.2+α
  have hv := slice_y hd (third κ*p.1,t/c.k j)
  have he := ((hv.comp t ((hasDerivAt_id' t).div_const (c.k j))).const_mul (twoThirds κ)).deriv
  simp only [Function.comp_def] at he
  unfold dir profile
  simp only [Cells.F,ite_eq_right hj.1.ne',Pi.smul_apply,smul_eq_mul,dilate,shift]
  rw [he]
  unfold t
  rw [at_angle h hj]
  ring

lemma positive (h : ActionData c F P) (hj : j ∈ Ioo 0 c.jMax)
    (hk : 0 < κ) (α : ℝ) (v : Field) :
    BoundedJacobi (U c κ j α) v ↔ ∃ a : ℝ, ∀ p, v p = a * dir c κ j α p := by
  have ht := third_pos hk
  have hd := div_pos (twoThirds_pos hk) (h.k_pos hj)
  have hw := h.planar.wave (h.physical hj).1
  rw [potential h hj hk,BoundedJacobi.scaled_iff ht,direction h hj]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨a,rfl⟩ := h.toValleyPath.bounded_jacobi hw.1 hw.least hu.slow hu.1
    refine ⟨a / (twoThirds κ / c.k j),fun p => ?_⟩
    change a * _ = _ * (twoThirds κ / c.k j * _)
    rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']
    rfl
  rintro ⟨a,ha⟩
  exact ⟨_,((BoundedJacobi.translation h.lines hw).smul _).smul a,funext ha⟩

end Tangential.Frozen
