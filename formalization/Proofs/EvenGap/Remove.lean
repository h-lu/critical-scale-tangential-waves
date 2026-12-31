module
public import Proofs.EvenGap.Odd

/-! Elimination of a single negative coefficient on the reflection-symmetric subspace. -/
@[expose] public noncomputable section
namespace Tangential.EvenGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Floquet Twist
open scoped InnerProductSpace

def Mirror (T : ℝ) (f : Field) := ∀ p ∈ slab (T/2), f (Ends.R T p) = f p

variable {c : Cells} {W : Field} {T δ : ℝ} {u v : Jet}

lemma lower (h : Ends.Facts c W T) (hi : Isolated c W T δ)
    (r : Resolution T 0 (c.U W)) {v : CJet} (hv : TwistDomain T 0 v) (hs : Symmetric T v.1)
    {x : Space T} (hx : Rep r.k x v.1) (ho : r.coef x 0 = 0) :
    δ * twistMass T v ≤ twistQ T (c.U W) v := by
  apply r.lower hv hx
  intro i hb
  rcases i with _|i
  · exact ho
  have hn : 0 ≤ r.l 1 := le_of_not_gt fun hn =>
    integer_no_two h.lines h.var int_zero ((r.below_iff 1).mpr hn)
  exact hs.orthogonal hx (r.rep _) (odd_mode h.lines h.wave hi
    (hn.trans (r.mono (by omega))) hb (r.mode _).1)

lemma remove (h : Ends.Facts c W T) (hi : Isolated c W T δ) (hd : 0 < δ)
    (hu : CellForm (some T) u) (hs : Mirror T u.1)
    (hm : 0 < cellMass (some T) u) (hq : cellQ (some T) (c.U W) u ≤ 0)
    (hv : CellForm (some T) v) (ht : Mirror T v.1) :
    ∃ a : ℝ, δ * cellMass (some T) (a • u + v) ≤ cellQ (some T) (c.U W) (a • u + v) := by
  obtain ⟨r⟩ := resolution h.lines h.wave.1 h.wave.2.1 h.wave.2.2.1 0
  have eu := embed_domain int_zero hu
  have ev := embed_domain int_zero hv
  obtain ⟨x,hx⟩ := represented r.k eu.l2
  obtain ⟨y,hy⟩ := represented r.k ev.l2
  have hs' : Symmetric T (embed u).1 := fun p hp => congrArg Complex.ofReal (hs p hp)
  have ht' : Symmetric T (embed v).1 := fun p hp => congrArg Complex.ofReal (ht p hp)
  have hne : r.coef x 0 ≠ 0 := by
    intro he
    have he' := lower h hi r eu hs' hx he
    rw [embed_mass,embed_q] at he'
    exact (mul_pos hd hm).not_ge (he'.trans hq)
  let z := -r.coef y 0 / r.coef x 0
  have he : r.coef (z • x+y) 0 = 0 := by
    rw [Resolution.coef,inner_add_right,inner_smul_right]
    exact (congrArg (· + r.coef y 0) (div_mul_cancel₀ _ hne)).trans (neg_add_cancel _)
  have hs'' : Symmetric T (z • embed u + embed v).1 := by
    intro p hp
    change z * (embed u).1 _ + (embed v).1 _ = z * (embed u).1 p + (embed v).1 p
    rw [hs' p hp,ht' p hp]
  have hl := lower h hi r ((eu.smul z).add ev) hs'' ((hx.smul z).add hy) he
  simp only [twistMass,twistQ,reJet_add,imJet_add,reJet_smul,imJet_smul,embed_re,embed_im,
    smul_zero,add_zero,cellQ_smul] at hl
  refine ⟨z.re,?_⟩
  have h0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z.im) hq
  have h1 := mul_nonneg hd.le (CellForm.mass_nonneg (some T) (z.im • u))
  unfold cellMass at *
  simp only [region] at *
  linarith only [hl,h0,h1]

end Tangential.EvenGap

