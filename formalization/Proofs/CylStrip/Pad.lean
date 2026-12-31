module
public import Proofs.CylStrip.Derivative
public import Proofs.PhaseSeries.Cut

/-! Padded cutoffs and mass-space realizations of translated smooth coefficients. -/
@[expose] public noncomputable section
namespace Tangential.CylStrip
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

def Covers (R : ℝ) (ζ : Field) := ∀ p : Pt, |p.1| ≤ R → ∀ᶠ q in 𝓝 p, ζ q = 1

lemma pad (ht : 0 < T) (R : ℝ) : ∃ S ζ, Strip T S ζ ∧ Covers R ζ := by
  obtain ⟨w,hw⟩ := PhaseSeries.cutoff (show R+1 < R+2 by linarith)
  refine ⟨R+2,liftLine w,⟨⟨hw.1.comp contDiff_fst,rfl⟩,ht,?_⟩,?_⟩
  · intro p hp
    exact PhaseSeries.vanishes hw hp.le
  intro p hp
  filter_upwards [continuous_fst.abs.continuousAt.eventually
    (ge_mem_nhds (show |p.1| < R+1 by linarith))] with q h using hw.2.1 q.1 h

lemma Covers.value (h : Covers R ζ) (hp : |p.1| ≤ R) : ζ p = 1 := (h p hp).self_of_nhds

lemma Covers.first (h : Covers R ζ) (hp : |p.1| ≤ R) : dx ζ p = 0 := by
  have he : ζ =ᶠ[𝓝 p] (1:Field) := h p hp
  rw [(TubeLap.dx_congr he).eq_of_nhds]
  exact (hasDerivAt_const _ (1:ℝ)).deriv

lemma Covers.second (h : Covers R ζ) (hp : |p.1| ≤ R) : dy ζ p = 0 := by
  have he : ζ =ᶠ[𝓝 p] (1:Field) := h p hp
  rw [(TubeLap.dy_congr he).eq_of_nhds]
  exact (hasDerivAt_const _ (1:ℝ)).deriv

lemma Covers.mul (h : Covers R ζ) (hχ : Strip T R χ) (p : Pt) : χ p * ζ p = χ p := by
  rcases le_or_gt |p.1| R with hp|hp
  · rw [h.value hp,mul_one]
  rw [hχ.off p hp,zero_mul]

def Strip.elem (hf : Strip T R f) : D T := ⟨f,hf.core⟩
def clip (hχ : Strip T R χ) (hf : Smooth T f) (t : Pt) := (hχ.mul (hf.push t)).elem
def read (hχ : Strip T R χ) (hf : Smooth T f) (t : Pt) := D.embed (clip hχ hf t)

lemma read_ae (hχ : Strip T R χ) (hf : Smooth T f) (t : Pt) :
    ⇑(read hχ hf t) =ᵐ[volume.restrict (region (some T))] χ * push f t :=
  D.ae (clip hχ hf t)

def insert (hζ : Strip T S ζ) : SupField →L[ℝ] H T :=
  (Wall.mult (S:=region (some T))).flip (D.embed hζ.elem)

lemma read_eq (hζ : Strip T S ζ) (hp : Covers R ζ) (hχ : Strip T R χ) (hf : Smooth T f) :
    read hχ hf = (insert hζ) ∘ localize hχ hf := by
  funext t
  apply Lp.ext
  refine (read_ae hχ hf t).trans (EventuallyEq.trans ?_
    (Wall.mult_rep (localize hχ hf t) (D.ae hζ.elem)).symm)
  filter_upwards with p
  change χ p * f (p+t) = χ p * f (p+t) * ζ p
  rw [mul_right_comm,hp.mul hχ]

lemma read_smooth (hχ : Strip T R χ) (hf : Smooth T f) :
    ContDiff ℝ ∞ (read hχ hf) := by
  obtain ⟨S,ζ,hζ,hp⟩ := pad hχ.pos R
  rw [read_eq hζ hp]
  exact (insert hζ).contDiff.comp (local_smooth hχ hf)

lemma read_deriv (hχ : Strip T R χ) (hf : Smooth T f) (t : Pt) :
    HasFDerivAt (read hχ hf) (row (read hχ hf.first t) (read hχ hf.second t)) t := by
  obtain ⟨S,ζ,hζ,hp⟩ := pad hχ.pos R
  rw [read_eq hζ hp,read_eq hζ hp,read_eq hζ hp]
  convert (insert hζ).hasFDerivAt.comp t (local_deriv hχ hf t) using 1
  apply ContinuousLinearMap.ext
  intro q
  simp only [row_apply,Function.comp_apply,ContinuousLinearMap.comp_apply,map_add,map_smul]

end Tangential.CylStrip
