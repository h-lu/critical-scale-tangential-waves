module
public import Proofs.Conormal.Wave
public import Proofs.Localize.Cut

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Ends Galerkin
variable {c : Cells} {S : Set Pt} {U W η ψ : Field} {v : Jet}

def source (W η : Field) (v : Jet) : Field :=
  (2:ℝ) • (W * (η * v.1)) - (dx (dx η) * v.1 + dy (dy η) * v.1) -
    (2:ℝ) • (dx η * v.2.1 + dy η * v.2.2)

lemma source_l2 (hw : PositiveCell c.upper W) (h : Wall.Cut S η) (hv : CellForm none v) :
    Wall.L univ (source W η v) := by
  obtain ⟨h₁,h₂,h₃⟩ := hv.2.1.1
  exact (((hw.2.1.l2_mul hw.1.1.continuous (h.mul_L h₁)).const_smul (2:ℝ)).sub
    ((h.x.x.mul_L h₁).add (h.y.y.mul_L h₁))).sub
    (((h.x.mul_L h₂).add (h.y.mul_L h₃)).const_smul (2:ℝ))

lemma weak_sum (hv : CellForm none v) {φ : Field} (h : Smooth φ) (k : Smooth ψ) :
    (∫ p in univ, (v.2.1 p * φ p + v.1 p * dx φ p) + (v.2.2 p * ψ p + v.1 p * dy ψ p)) = 0 := by
  have hi := h.int (S:=univ) hv.2.1.1.2.1
  have hj := h.dx.int (S:=univ) hv.l2
  have hs := k.int (S:=univ) hv.2.1.1.2.2
  have ht := k.dy.int (S:=univ) hv.l2
  erw [integral_add (hi.add hj) (hs.add ht),integral_add hi hj,integral_add hs ht,
    (hv.1.2.2.2 φ ⟨h.reg,h.comp,subset_univ _⟩).1,
    (hv.1.2.2.2 ψ ⟨k.reg,k.comp,subset_univ _⟩).2]
  ring

lemma local_identity (hv : CellForm none v) (he : Homogeneous univ (c.U W) v)
    (hm : Matched (c.U W)) (h : Wall.Cut S η) (hf : ContDiff ℝ ∞ ψ) :
    (∫ p in univ, (η*v.1) p * A c.upper ψ p - source W η v p * ψ p) = 0 := by
  let X := η * dx ψ - dx η * ψ
  let Y := η * dy ψ - dy η * ψ
  have hx : Smooth X := ⟨(h.smooth.mul (dx_smooth hf)).sub (h.x.smooth.mul hf),
    h.compact.mul_right.sub h.x.compact.mul_right⟩
  have hy : Smooth Y := ⟨(h.smooth.mul (dy_smooth hf)).sub (h.y.smooth.mul hf),
    h.compact.mul_right.sub h.y.compact.mul_right⟩
  have ht : Smooth (η*ψ) := ⟨h.smooth.mul hf,h.compact.mul_right⟩
  have h0 : (∫ p in univ, cross (c.U W) v (jet (η*ψ)) p) = 0 := he _ ht
  have hi := test_int (S:=univ) (v:=v) ⟨hv.1,hv.2.1⟩ hm.1.continuous ht
  have hj := (((hx.int (S:=univ) hv.2.1.1.2.1).add (hx.dx.int hv.l2)).add
    ((hy.int (S:=univ) hv.2.1.1.2.2).add (hy.dy.int hv.l2)))
  have h1 := weak_sum hv hx hy
  have hk := sub_eq_zero.mpr (h0.trans h1.symm)
  erw [← integral_sub hi hj] at hk
  refine Eq.trans ?_ hk
  apply integral_congr_ae
  filter_upwards with p
  have hd := h.smooth.differentiable (by simp)
  have hd' := hf.differentiable (by simp)
  have hs := h.x.smooth.differentiable (by simp)
  have hs' := h.y.smooth.differentiable (by simp)
  have hd₁ := (dx_smooth hf).differentiable (by simp)
  have hd₂ := (dy_smooth hf).differentiable (by simp)
  simp only [X,Y,source,cross,jet,dx_sub (hd.mul hd₁) (hs.mul hd'),
    dy_sub (hd.mul hd₂) (hs'.mul hd'),dx_mul hd hd',dy_mul hd hd',dx_mul hd hd₁,
    dx_mul hs hd',dy_mul hd hd₂,dy_mul hs' hd',A,lap,Cells.U,liftLine,Pi.mul_apply,
    Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  ring

end Tangential.Conormal
