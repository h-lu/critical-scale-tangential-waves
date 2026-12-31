module
public import Proofs.Transverse.Parallel
public import Proofs.DeformTest.Green

/-! Half-cell coercivity after adding a variable multiple of the translational null mode. -/
@[expose] public noncomputable section
namespace Tangential.LiftGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation HalfGap Ends EvenGap WholeGap

def Move (X : Field) (v w : Jet) := ∃ p : Line, compactLine p ∧ w.1 = v.1 + transverse p*X

def Lift (d : ℝ) (U X : Field) := ∀ v w : Jet, CellForm none v → CellForm none w →
  Orth univ X v.1 → Move X v w → d * cellMass none v ≤ cellQ none U w

variable {c : Cells} {S : Set Pt} {V W X : Field} {d : ℝ} {v w u : Jet}

lemma mass_lower (hv : Confined S v) (hw : Confined S w)
    (he : (∫ x in S, w.1 x * v.1 x) = 0) : sqMass S v.1 ≤ sqMass S (w+v).1 := by
  have hh := mass_linear hw hv 1
  rw [one_smul,he,mul_zero,add_zero] at hh
  rw [hh]
  exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))

lemma eliminate_lift (he : EvenGap.Estimate S c W d) (hd : 0 < d)
    (hk : 0 < moment S W W) (hW : Wall.L S (W*W)) (hm : Matched (c.U W))
    (hu : StripTest S u) (hp : 0 < sqMass S u.1) (hq : Q S (c.U W) u = 0)
    (hv : StripTest S v) (hw : StripTest S w)
    (h2 : ∀ a : ℝ, (∫ x in S, (w+a • u-v).1 x * v.1 x) = 0)
    (hz : (∫ x in S, cross (c.U W) u w x) = 0) :
    d * sqMass S v.1 ≤ Q S (c.U W) w := by
  have hn : moment S W u.1 ≠ 0 := by
    intro h0
    have hh := he u hu
    rw [hq,h0,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
    exact (mul_pos (mul_pos hd hp) hk).not_ge hh
  let a := -moment S W w.1 / moment S W u.1
  have hx : moment S W (a • u + w).1 = 0 := by
    have i1 : IntegrableOn (fun x => u.1 x * (W*W) x) S := hu.2.1.1.integrable_mul hW
    have i2 : IntegrableOn (fun x => w.1 x * (W*W) x) S := hw.2.1.1.integrable_mul hW
    change (∫ x in S, (a*u.1 x+w.1 x)*(W*W) x) = 0
    simp only [add_mul,mul_assoc]
    rw [integral_add (i1.const_mul _) i2,integral_const_mul]
    exact (congrArg (· + moment S W w.1) (div_mul_cancel₀ _ hn)).trans (neg_add_cancel _)
  have hh := he _ (Conormal.strip_add (Conormal.strip_scale hu a) hw)
  rw [hx,zero_pow (by decide : 2 ≠ 0),mul_zero,q_linear hu.2 hw.2 hm,hq,hz] at hh
  have hi : Confined S (w+a • u-v) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using (hw.2.add (hu.2.smul a)).add (hv.2.smul (-1))
  have hl := mass_lower hv.2 hi (h2 a)
  rw [sub_add_cancel,add_comm] at hl
  exact (mul_le_mul_of_nonneg_left hl hd.le).trans (by
    linarith only [nonpos_of_mul_nonpos_left hh hk])

lemma Move.orth (he : Move X v w) (ho : Orth S X v.1) (a : ℝ) :
    Orth S (w+a • jet X-v).1 v.1 := by
  obtain ⟨p,_,hp⟩ := he
  filter_upwards [ho] with z hz hS
  have hh (s : ℝ) : (w+a • jet X-v).1 (s,z) = (p z + a)*X (s,z) := by
    simp only [Prod.fst_sub,Prod.fst_add,Prod.smul_fst,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,jet,transverse,Pi.mul_apply,hp]
    ring
  simp only [hh,mul_assoc,integral_const_mul,hz hS,mul_zero]

end Tangential.LiftGap

