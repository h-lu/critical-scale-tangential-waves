module
public import Proofs.CylLow.Candidate

/-! From a two-dimensional spectral subspace to a normalized small-source solution. -/
@[expose] public noncomputable section
namespace Tangential.CylLow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Galerkin CylForm CylStrip CylPath CylColumns CylSize CylReturn

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u : Field} {B C D T L l e : ℝ} {S : System c T M V} {X Y : H T}


variable {ι : Type} [Fintype ι] {j : ι → ℕ} {z : ι → ℝ}

lemma of_span (w : S.Resolution) (ctl : Control S a L C)
    (ha : 0 < a) (hl : 0 < L) (hc : 0 < C)
    (hj : Function.Injective j) (hv : ∀ i, |w.l (j i)| ≤ e)
    (he : e ∈ Icc (0:ℝ) 1) (hb : ∀ p, |S.frame.B (span w j z) p| ≤ 2) :
    Candidate S (sizeConst a L C) e (S.frame.B (span w j z))
      (M*(S.frame.B (span w j (acted w j z)):Field)) := by
  let X := span w j z
  let Y := span w j (acted w j z)
  let P := C*(2*(1+L))
  let U := factor a L*volumeFactor
  let R := √(2*factor a L*volumeFactor)
  let F := jet (S.frame.B X)
  have hp : 0 < P := by unfold P; positivity
  have hu : 0 < U := mul_pos (factor_pos ha hl) CylSize.factor_pos
  have hr : R^2 = 2*U := by
    rw [show 2*U = 2*factor a L*volumeFactor from (mul_assoc ..).symm]
    exact Real.sq_sqrt (by rw [mul_assoc]; exact (mul_pos two_pos hu).le)
  have hr' : 0 ≤ R := sqrt_nonneg _
  have hT := S.frame.pos
  have hF : CellForm (some T) F := (S.strong (Span.smooth w j z)).form
  have hm : CylForm.mass T M F = ‖S.embed X‖^2 :=
    (S.J_mass hF).symm.trans (congrArg (fun u => ‖u‖^2) (S.J_embed X))
  have hq : CylForm.form T M V F ≤ CylForm.mass T M F :=
    (Span.form w hj hv he.2 z).trans_eq hm.symm
  have ht : sqMass (slab T) F.1 ≤ U*T := ctl.total ha hl hF hb hq
  have hX : ‖S.embed X‖ ≤ R*√T := by
    apply le_of_sq_le_sq _ (by positivity)
    have hi := ctl.comparison (S.frame.B_l2 X)
    rw [S.J_embed] at hi
    rw [mul_pow,hr,Real.sq_sqrt hT.le]
    exact hi.trans ((mul_le_mul_of_nonneg_left ht two_pos.le).trans_eq (mul_assoc ..).symm)
  have hY : ‖S.embed Y‖ ≤ e*(R*√T) :=
    (Span.shift_bound w hj hv he.1 z).trans (mul_le_mul_of_nonneg_left hX he.1)
  have hn : ‖X‖ ≤ P*(R*√T) := (Span.norm_bound w ctl hl hc hj hv he z).trans
    (mul_le_mul_of_nonneg_left hX hp.le)
  have hg : ‖Y‖ ≤ P*(e*(R*√T)) := (Span.norm_bound w ctl hl hc hj hv he _).trans
    (mul_le_mul_of_nonneg_left hY hp.le)
  have hd : 0 ≤ e := he.1
  have hD : sizeConst a L C = (2+6*P)*R := rfl
  have h₁ : R ≤ sizeConst a L C := by rw [hD];exact le_mul_of_one_le_left hr' (by linarith)
  have h₂ : 2*R ≤ sizeConst a L C := by rw [hD];exact mul_le_mul_of_nonneg_right (by linarith) hr'
  have h₃ : 6*P*R ≤ sizeConst a L C := by rw [hD];exact mul_le_mul_of_nonneg_right (by linarith) hr'
  refine ⟨Span.smooth w j z,residual (Span.smooth w j z) (Span.op w j z),hb,
    ht.trans (mul_le_mul_of_nonneg_right ?_ hT.le),?_,?_,X,rfl,hn.trans ?_⟩
  · linarith only [hu,hr,pow_le_pow_left₀ hr' h₁ 2]
  · have hf : massNorm (some T) (M*(S.frame.B Y : Field)) ≤ sizeConst a L C*e*√T := by
      refine (force_norm ctl Y).trans ((mul_le_mul_of_nonneg_left hY two_pos.le).trans ?_)
      convert mul_le_mul_of_nonneg_right h₂ (show 0 ≤ e*√T by positivity) using 1 <;> ring
    have hh := pow_le_pow_left₀ (massNorm_nonneg ..) hf 2
    rw [massNorm_sq,pair_self,mul_pow _ (√T),Real.sq_sqrt hT.le] at hh
    exact hh
  · intro p
    refine (ctl.sup_source Y p).trans ((mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 6)).trans ?_)
    convert mul_le_mul_of_nonneg_right h₃ (show 0 ≤ e*√T by positivity) using 1 <;> ring
  rw [← mul_assoc,hD]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr') (sqrt_nonneg _)

end Tangential.CylLow
