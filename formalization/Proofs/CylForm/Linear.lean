module
public import Proofs.CylForm.Pairing

/-! Linearity, positivity and the operator pairing on the full graph. -/
@[expose] public noncomputable section
namespace Tangential.CylForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a l r : ℝ} {f u v w M V : Field} {x y z : H T}
  {i j : ℕ} {p : Pt} {F G : Jet}

namespace System
variable (d : System c T M V)

variable {K : Jet} {ι : Type*}

lemma add (hF : CellForm (some T) F) (hG : CellForm (some T) G)
    (hK : CellForm (some T) K) : d.B (F+G) K = d.B F K + d.B G K := by
  have he : d.density (F+G) K = d.density F K + d.density G K := by
    funext p
    simp only [density,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  rw [B,he,integral_add' (d.integrable hF hK) (d.integrable hG hK)]
  rfl

lemma scale (F G : Jet) (r : ℝ) : d.B (r • F) G = r * d.B F G := by
  unfold B
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [density,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  ring

lemma sub (hF : CellForm (some T) F) (hG : CellForm (some T) G)
    (hK : CellForm (some T) K) : d.B (F-G) K = d.B F K - d.B G K := by
  have he := d.add hF (hG.smul (-1)) hK
  rw [d.scale,neg_one_mul,neg_one_smul] at he
  simpa only [sub_eq_add_neg] using he

lemma sum {b : ι → Jet} (s : Finset ι) (hb : ∀ i ∈ s, CellForm (some T) (b i))
    (hG : CellForm (some T) G) : d.B (∑ i ∈ s, b i) G = ∑ i ∈ s, d.B (b i) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [B,density]
  | @insert i s hi ih =>
    have ht : Allowed (some T) 0 := ⟨d.frame.pos,rfl⟩
    have he : ∀ j ∈ s, CellForm (some T) (b j) := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      d.add (hb i (Finset.mem_insert_self ..)) (CellForm.sum ht s he) hG,ih he]

lemma positive_graph (x : H T) : 0 ≤ ⟪d.frame.R x,d.op x⟫ := by
  refine d.frame.input_dense.induction_on (p:=fun x => 0 ≤ ⟪d.frame.R x,d.op x⟫) x
    (isClosed_le continuous_const (by fun_prop)) ?_
  intro f
  rw [d.frame.R_input,pair_of_ae (D.ae f) (d.op_input f)]
  exact (d.nonneg (jet f.val)).trans_eq (d.weak (f.good.form d.frame.pos)
    (f.good.strong d.frame.pos d.frame.lines.isUpper) (d.op_l2 f))

end System

end Tangential.CylForm
