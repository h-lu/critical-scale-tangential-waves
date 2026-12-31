module
public import Proofs.Ends.Double

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Galerkin
variable {c : Cells} {T : ℝ} {W g : Field} {v : Jet}

lemma weak_inverse (b : Frame c T) (hv : CellForm (some T) v) (hg : L2Cell (some T) g)
    (he : ∀ u : D T, energy (some T) (liftLine c.upper) v (jet u.val) = pair (some T) g u.val) :
    v.1 =ᵐ[volume.restrict (slab T)] (b.B (hg.toLp g) : Field) := by
  have h : hv.l2.toLp v.1 = b.R (hg.toLp g) := by
    apply b.ext_inner
    intro u
    rw [b.R_green,b.R_input,pair_of_ae hv.l2.coeFn_toLp (b.input_ae u),
      pair_of_ae hg.coeFn_toLp (D.ae u),
      ← (u.good.regular b.pos b.lines.isUpper).base.weak hv,he u]
  exact hv.l2.coeFn_toLp.symm.trans ((EventuallyEq.of_eq
    (congrArg (fun x : Galerkin.H T => (x : Field)) h)).trans (b.R_ae _))

lemma weak_jacobi (hc : c.Lines) (hw : PositiveCell c.upper W) (hp : Period W T)
    (hv : CellForm (some T) v)
    (he : ∀ u : D T, energy (some T) (c.U W) v (jet u.val) = 0) :
    ∃ f, CellKernel (some T) (c.U W) f ∧ v.1 =ᵐ[volume.restrict (slab T)] f := by
  obtain ⟨b⟩ := frame hc hv.2.2.1
  let w : D T := ⟨W,hw.core hc.isUpper hp⟩
  let g : Field := (2:ℝ) • (W*v.1)
  have hg : L2Cell (some T) g := (hw.2.1.l2_mul hw.1.1.continuous hv.l2).const_smul (2:ℝ)
  have h := weak_inverse b hv hg (fun u => by
    rw [hc.shift_pairing hw hv (u.good.form b.pos),he u,zero_add]; rfl)
  refine ⟨_,b.J_kernel w (y:=hg.toLp g) ?_,h⟩
  rw [← map_zero D.embed, b.J_iff]
  refine hg.coeFn_toLp.trans ?_
  filter_upwards [h] with p hu
  change 2*(W p*v.1 p) = 2*(W p*b.B (hg.toLp g) p)+0
  rw [hu,add_zero]

lemma stabilized (hc : c.Lines) (hw : Variational c.upper T W)
    (hv : CellForm (some T) v) (hz : cellQ (some T) (c.U W) v = 0)
    (ho : pair (some T) v.1 (W*W) = 0) :
    ∃ f, CellKernel (some T) (c.U W) f ∧ v.1 =ᵐ[volume.restrict (slab T)] f := by
  apply weak_jacobi hc hw.cell hw.allowed.2 hv
  intro u
  have hu := u.good.form hw.allowed.1
  have hm := (hc.matched_iff _).mpr (.inr hw.cell)
  have hh : 2*cubic T W*energy (some T) (c.U W) v (jet u.val) = 0 := by
    apply affine_slope_zero (r := cubic T W * cellQ (some T) (c.U W) (jet u.val) +
      pair (some T) u.val (W*W)^2)
    intro a
    have he := hw.second _ ((hv.smul a).add hu)
    change 0 ≤ cubic T W * cellQ (some T) (c.U W) (a • v + jet u.val) +
      pair (some T) (a • v.1 + (jet u.val).1) (W*W) ^ 2 at he
    rw [cellQ_linear hm hv hu,hz,pair_add (hv.l2.const_smul _) hu.l2 (hw.norms hc).2,
      pair_smul,ho] at he
    simp only [jet] at he ⊢
    linarith only [he]
  exact (mul_eq_zero.mp hh).resolve_left (mul_pos zero_lt_two hw.pos).ne'

end Tangential.Ends
