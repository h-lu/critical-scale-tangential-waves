module
public import Proofs.CylPatch.Components

/-! Compactly localized coefficients give a smooth family of invertible principal parts. -/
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

structure Coeff (T : ℝ) where
  d : SupField
  e : SupField
  j : SupField
  k : SupField
  m : SupField
  r : ℝ
  hd : Smooth T d
  he : Smooth T e
  hj : Smooth T j
  hk : Smooth T k
  hm : Smooth T m
  nd : ‖d‖ ≤ r
  ne : ‖e‖ ≤ r
  nj : ‖j‖ ≤ r
  nk : ‖k‖ ≤ r
  small : 16*r < 1

def Coeff.operator (a : Coeff T) (b : Frame c T) := op b a.d a.e a.j a.k a.m

lemma padded (ht : 0 < T) (R : ℝ) :
    ∃ S ζ, Strip T S ζ ∧ Covers R ζ ∧ ∀ p, |ζ p| ≤ 1 := by
  obtain ⟨w,hw,hb,he,_,hs⟩ := (isCompact_Icc (a:=-(R+1)) (b:=R+1)).exists_contDiff_cutoff
    (isOpen_Ioo (a:=-(R+2)) (b:=R+2)) (Icc_subset_Ioo (by linarith) (by linarith))
  refine ⟨R+2,liftLine w,⟨⟨hw.comp contDiff_fst,rfl⟩,ht,?_⟩,?_,fun p => ?_⟩
  · intro p hp
    change w p.1 = 0
    exact image_eq_zero_of_notMem_tsupport (fun ha => hp.not_ge (abs_lt.mpr (hs ha)).le)
  · intro p hp
    filter_upwards [continuous_fst.abs.continuousAt.eventually
      (ge_mem_nhds (show |p.1| < R+1 by linarith))] with q h using interior_subset (he (abs_le.mp h))
  · have hh := hb (mem_range_self p.1)
    simpa only [liftLine,abs_of_nonneg hh.1] using hh.2

lemma local_bound (hζ : Strip T S ζ) (hb : ∀ p, |ζ p| ≤ 1) (hm : Smooth T (m:Field))
    (hn : ‖m‖ ≤ r) (t : Pt) : ‖localize hζ hm t‖ ≤ r := by
  apply (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans hn)).mpr
  intro p
  rw [localize_apply,norm_mul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans
    ((m.norm_coe_le_norm _).trans hn)

lemma as_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E →L[ℝ] E}
    (h : IsUnit F) : F.IsInvertible :=
  ⟨ContinuousLinearEquiv.unitsEquiv ℝ E h.unit,rfl⟩

variable (a : Coeff T) (b : Frame c T) (hζ : Strip T S ζ)

def principal (t : Pt) : H T →L[ℝ] H T :=
  1 - change b (localize hζ a.hd t) (localize hζ a.he t)
    (localize hζ a.hj t) (localize hζ a.hk t)

lemma unit (hb : ∀ p, |ζ p| ≤ 1) (t : Pt) : (principal a b hζ t).IsInvertible := by
  apply as_inv
  exact (Units.oneSub _ ((change_bound b (local_bound hζ hb a.hd a.nd t)
    (local_bound hζ hb a.he a.ne t) (local_bound hζ hb a.hj a.nj t)
    (local_bound hζ hb a.hk a.nk t)).trans_lt a.small)).isUnit

lemma smooth_term (i : Fin 7) (hm : Smooth T (m:Field)) :
    ContDiff ℝ ∞ (fun t => term b i (localize hζ hm t)) :=
  ((Wall.mult (S:=region (some T))).contDiff.comp (local_smooth hζ hm)).clm_comp contDiff_const

lemma smooth_inv (hb : ∀ p, |ζ p| ≤ 1) :
    ContDiff ℝ ∞ (fun t => (principal a b hζ t).inverse) := by
  have hh : ContDiff ℝ ∞ (principal a b hζ) :=
    contDiff_const.sub ((((smooth_term b hζ 3 a.hd).add
      (smooth_term b hζ 5 a.he)).add (smooth_term b hζ 1 a.hj)).add (smooth_term b hζ 2 a.hk))
  exact contDiff_iff_contDiffAt.mpr fun t =>
    (unit a b hζ hb t).contDiffAt_map_inverse.comp t hh.contDiffAt

end Tangential.CylPatch
