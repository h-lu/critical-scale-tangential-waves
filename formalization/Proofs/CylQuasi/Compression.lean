module
public import Proofs.CylQuasi.Shift

/-! The normalized phase field controls the full frozen compression, including weak jets. -/
@[expose] public noncomputable section
namespace Tangential.CylQuasi
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u w : Field} {C D T l : ℝ} {S : System c T M V}


variable {F G : Jet} {e γ : ℝ}

namespace SmallSource
variable (H : SmallSource S f u e)
include H

lemma pos : 0 < CylForm.mass T M (jet f) := by
  have hp := (sq_nonneg _).trans_lt H.relative
  rw [← S.J_mass H.domain]
  exact pos_of_mul_pos_right hp (sq_nonneg e)

lemma mass_pos : 0 < sqMass (slab T) f := by
  have hp : 0 ≤ sqMass (slab T) u := integral_nonneg fun _ => sq_nonneg _
  exact pos_of_mul_pos_right ((mul_nonneg (by norm_num) hp).trans_lt H.2.2.2.2) (sq_nonneg e)

lemma test : GapForm.Test (CellForm (some T)) (CylForm.mass T M) (CylForm.form T M V)
    (pairing T M f) (jet f) e := by
  have ha : Allowed (some T) f := ⟨S.frame.pos,H.2.1.per⟩
  have hf := H.2.2.1.m
  have hh := H.2.2.2.1
  refine ⟨hh.le,H.pos,⟨CellForm.zero ha,?_⟩,?_,?_,fun v hv t => hv.add (H.domain.smul t),
    ?_,?_,fun v hv t => add_mass S hv H.domain t,?_⟩
  · simp [CylForm.mass,CylForm.form,pairing]
  · intro v hv
    rw [← S.J_mass hv]
    exact sq_nonneg _
  · intro v hv hq
    have h := S.nonneg v
    rw [S.self hv] at h
    have hn := sq_nonneg ‖S.J v.1‖
    rw [S.J_mass hv] at hn
    by_contra! hi
    rw [le_antisymm hi hn,mul_zero,add_zero] at h
    exact hq.not_ge h
  · intro j b hb z
    have ht := CellForm.sum ha Finset.univ (fun i _ => (hb i).smul (z i))
    rw [pair_eq S ht hf,fst_jet_sum]
    simp only [Prod.smul_fst]
    rw [S.J_sum Finset.univ (fun i _ => (hb i).l2.const_smul _),sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S.J_scale (hb i).l2,real_inner_smul_left,pair_eq S (hb i) hf]
  · intro v hv t
    rw [pair_eq S (hv.add (H.domain.smul t)) hf,pair_eq S hv hf,← S.J_mass H.domain,
      Prod.fst_add,Prod.smul_fst,jet,S.J_add hv.l2 (hf.const_smul t),S.J_scale hf,
      inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  · intro v hv t
    rw [H.expand hv,add_assoc,← S.J_mass hv,← S.J_mass H.domain]
    exact add_le_add_right (GapForm.estimate hh.le H.relative.le (S.J v.1) t) _

theorem both (B : GapForm.Band
    (level (CellForm (some T)) (CylForm.mass T M) (CylForm.form T M V)) n γ e) :
    0 < sqMass (slab T) f ∧
    CompressionGap (CellForm (some T)) (CylForm.mass T M) (CylForm.form T M V)
      (fun F => pairing T M f F = 0) n γ ∧
    UnrestrictedGap (CellForm (some T)) (CylForm.mass T M) (CylForm.form T M V)
      (CylForm.mode T M V) n γ e := by
  obtain ⟨r⟩ := S.resolution
  exact ⟨H.mass_pos,B.compression r.ordered H.test,B.unrestricted r.ordered rfl⟩

end SmallSource

end Tangential.CylQuasi
