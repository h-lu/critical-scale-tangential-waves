module
public import Proofs.CylPatch.Equation

/-! Smooth dependence of the lower order terms and gain of one full graph derivative. -/
@[expose] public noncomputable section
namespace Tangential.CylPatch
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylBase CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

variable {d e j k₁ : SupField}

variable {a : Coeff T} (hχ : Strip T R χ) (hζ : Strip T S ζ)
  {ν : SupField}

lemma smooth_mul (hf : Smooth T f) {n : ℕ} :
    ContDiff ℝ n (mulAt hζ hf) :=
  (Wall.mult (S:=region (some T))).contDiff.comp ((local_smooth hζ hf).of_le (by simp))

lemma smooth_comm (hx : CylStrip.Regular b n x) :
    ContDiff ℝ (↑(n+1:ℕ)) (fun t => commutator b hχ t x) :=
  (((((hx.value (hχ.mul (upper b.lines T))).const_smul (2:ℝ)).sub
    (hx.value hχ.first.first)).sub (hx.value hχ.second.second)).sub
    ((hx.first hχ.first).const_smul (2:ℝ))).sub ((hx.second hχ.second).const_smul (2:ℝ))

lemma smooth_extra (hx : CylStrip.Regular b n x) (i : Fin 7) :
    ContDiff ℝ (↑(n+1:ℕ)) (fun t => extra b hχ t i x) := by
  fin_cases i
  · exact contDiff_const
  · exact hx.value hχ.first
  · exact hx.value hχ.second
  · exact (hx.value hχ.first.first).add ((hx.first hχ.first).const_smul (2:ℝ))
  · exact ((hx.value hχ.second.first).add (hx.second hχ.first)).add (hx.first hχ.second)
  · exact (hx.value hχ.second.second).add ((hx.second hχ.second).const_smul (2:ℝ))
  · exact contDiff_const

lemma smooth_loss (a : Coeff T) (hx : CylStrip.Regular b n x) :
    ContDiff ℝ (↑(n+1:ℕ)) (fun t => loss a b hχ hζ t x) :=
  ((((smooth_mul hζ a.hd).clm_apply (smooth_extra hχ hx 3)).add
    ((smooth_mul hζ a.he).clm_apply (smooth_extra hχ hx 5))).add
    ((smooth_mul hζ a.hj).clm_apply (smooth_extra hχ hx 1))).add
    ((smooth_mul hζ a.hk).clm_apply (smooth_extra hχ hx 2))

lemma smooth_potential (a : Coeff T) (hx : CylStrip.Regular b n x) :
    ContDiff ℝ (↑(n+1:ℕ)) (fun t => potential a b hχ hζ t x) := by
  have hh := (smooth_mul hζ (upper b.lines T)).clm_apply (hx.value hχ)
  exact (hh.const_smul (2:ℝ)).add ((smooth_mul hζ a.hm).clm_apply hh)

lemma smooth_graph (a : Coeff T) (hx : CylStrip.Regular b n x)
    (hs : ContDiff ℝ (↑(n+1:ℕ)) (fun t => CylStrip.move hχ t (a.operator b x))) :
    ContDiff ℝ (↑(n+1:ℕ)) (fun t => graph b hχ t x) := by
  obtain ⟨S,ζ,hζ,hp,hb⟩ := padded hχ.pos R
  have he : (fun t => graph b hχ t x) = fun t => (principal a b hζ t).inverse
      (CylStrip.move hχ t (a.operator b x) + commutator b hχ t x -
        potential a b hχ hζ t x - loss a b hχ hζ t x) :=
    funext fun t => ((unit a b hζ hb t).inverse_apply_eq.mpr (equation a b hχ hζ t x hp).symm).symm
  rw [he]
  exact ((smooth_inv a b hζ hb).of_le (by simp)).clm_apply
    (((hs.add (smooth_comm hχ hx)).sub (smooth_potential hχ hζ a hx)).sub
      (smooth_loss hχ hζ a hx))

lemma gain (a : Coeff T) (hx : CylStrip.Regular b n x)
    (hs : ∀ ⦃R χ⦄ (hχ : Strip T R χ),
      ContDiff ℝ (↑(n+1:ℕ)) (fun t => CylStrip.move hχ t (a.operator b x))) :
    CylStrip.Regular b (n+1) x := by
  intro R χ hχ i hi
  have hg := (b.component i).contDiff.comp (smooth_graph hχ a hx (hs hχ))
  have he : (fun t => CylStrip.move hχ t (b.component i x)) =
      fun t => b.component i (graph b hχ t x) - extra b hχ t i x := by
    funext t
    rw [component_eq b hχ t x i hi,add_sub_cancel_right]
    rfl
  rw [he]
  exact hg.sub (smooth_extra hχ hx i)

end Tangential.CylPatch
