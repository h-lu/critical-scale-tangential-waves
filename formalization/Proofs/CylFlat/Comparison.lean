module
public import Proofs.CylLow.Peak

/-! Solving the flat equation on the same circular cover for a smooth load. -/
@[expose] public noncomputable section
namespace Tangential.CylFlat
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Galerkin CylForm CylStrip CylPath CylLow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e : ℝ} {S : System c T M V} {X Y : H T}


open CylPatch

def zeroCoefficients (T : ℝ) : Coeff T :=
  let h : Smooth T (0:SupField) := ⟨contDiff_const,rfl⟩
  let hb : ‖(0:SupField)‖ ≤ (0:ℝ) := by simp
  ⟨0,0,0,0,0,0,h,h,h,h,h,hb,hb,hb,hb,by norm_num⟩

lemma zero_op (b : Frame c T) (X : H T) :
    (zeroCoefficients T).operator b X = X := by
  simp [zeroCoefficients,Coeff.operator,CylBase.op,CylBase.change,
    CylBase.term,CylBase.diagonal_apply]

lemma flat_solution (b : Frame c T) (hf : Smooth T f)
    (he : ⇑X =ᵐ[volume.restrict (region (some T))] f) :
    Smooth T (b.B X) ∧ Galerkin.A c.upper (b.B X) = f := by
  have h : Solves (zeroCoefficients T) b 0 f X := by
    refine ⟨⟨contDiff_const,rfl⟩,hf,?_⟩
    simpa only [zero_op,map_zero,zero_apply,sub_zero] using he
  refine ⟨h.smooth,?_⟩
  simpa [CylBase.expression,zeroCoefficients] using h.classical

def perturb (d e j k : SupField) (f : Field) :=
  (d:Field) * dx (dx f) + (e:Field) * dy (dy f) + (j:Field) * dx f + (k:Field) * dy f

lemma corrected (S : System c T M V) (X : H T) (hf : Smooth T (S.frame.B X))
    {d₁ e₁ j k : SupField} (hd : Smooth T (d₁:Field)) (he : Smooth T (e₁:Field))
    (hj : Smooth T (j:Field)) (hk : Smooth T (k:Field))
    (nd : ‖d₁‖ ≤ r) (ne : ‖e₁‖ ≤ r) (nj : ‖j‖ ≤ r) (nk : ‖k‖ ≤ r) :
    ∃ Y : H T, Smooth T (S.frame.B Y) ∧ ‖Y‖ ≤ 16*r*‖X‖ ∧
      Galerkin.A c.upper (S.frame.B Y) = perturb d₁ e₁ j k (S.frame.B X) := by
  let Y := CylBase.change S.frame d₁ e₁ j k X
  have hs := Smooth_add (Smooth_add (Smooth_add (hd.mul hf.first.first)
    (he.mul hf.second.second)) (hj.mul hf.first)) (hk.mul hf.second)
  have hh : ⇑Y =ᵐ[volume.restrict (region (some T))] perturb d₁ e₁ j k (S.frame.B X) :=
    (Lp.coeFn_add ..).trans (((Lp.coeFn_add ..).trans (((Lp.coeFn_add ..).trans
      ((Wall.mult_rep d₁ (components S.frame hf 3 (by decide))).add
        (Wall.mult_rep e₁ (components S.frame hf 5 (by decide))))).add
      (Wall.mult_rep j (components S.frame hf 1 (by decide))))).add
      (Wall.mult_rep k (components S.frame hf 2 (by decide))))
  obtain ⟨hu,hv⟩ := flat_solution S.frame hs hh
  exact ⟨Y,hu,(CylBase.change S.frame d₁ e₁ j k).le_of_opNorm_le
    (CylBase.change_bound S.frame nd ne nj nk) X,hv⟩

end Tangential.CylFlat
