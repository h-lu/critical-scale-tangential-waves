module
public import Proofs.Transfer.Classification

/-! Recover a classical periodic kernel field from a continuous weak one
using the fixed positive product basis, without assuming strong derivatives. -/
public noncomputable section
namespace Tangential
open Galerkin MeasureTheory Filter
open scoped ContDiff
variable {T : ℝ} {f g W : Field} {v u : Jet} {c : Cells}

lemma Galerkin.Frame.project_equation (b : Frame c T) (hv : CellForm (some T) v)
    (he : ∀ u, CellForm (some T) u → Tangential.energy (some T) (liftLine c.upper) v u =
      pair (some T) g u.1) (s : Finset Index) :
    A c.upper (b.proj s v.1) = b.proj s g := by
  rw [proj,b.apply_A,proj]
  apply congrArg (b.synth s)
  ext i
  exact ((b.strong i).weak hv).symm.trans (he _ (b.strong i).form)

lemma Cells.Lines.classical_equation (hc : c.Lines) (hv : CellForm (some T) v)
    (hf : Continuous v.1) (hg : L2Cell (some T) g) (hp : Period g T) (hgc : Continuous g)
    (he : ∀ u, CellForm (some T) u → Tangential.energy (some T) (liftLine c.upper) v u =
      pair (some T) g u.1) {G : ℂ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (hh : ∀ z, 2*c.upper (coord z).1*v.1 (coord z) - g (coord z) = G (z,v.1 (coord z))) :
    ContDiff ℝ 2 v.1 ∧ A c.upper v.1 = g := by
  obtain ⟨b⟩ := frame hc hv.2.2.1
  obtain ⟨s,_,hs⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset Index)
  refine poisson_limit hc.isUpper.smooth (fun n => b.regular_proj (s n) v.1)
    (b.project_limit hs hv.l2) ?_ hf hv.pair.1.val.2 hgc hp hG hh
  simp_rw [b.project_equation hv he]
  exact b.project_limit hs hg

lemma Cells.Lines.shift_pairing (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hv : CellForm (some T) v) (hu : CellForm (some T) u) :
    energy (some T) (liftLine c.upper) v u = energy (some T) (c.U W) v u +
      pair (some T) ((2:ℝ) • (W*v.1)) u.1 := by
  have hm := (hc.matched_iff _).mpr (.inr hw)
  have hi := (hw.2.1.l2_mul hw.1.1.continuous hv.l2).const_smul (2:ℝ)
  rw [energy,energy,pair,← integral_add (g := fun x => ((2:ℝ) • (W*v.1)) x * u.1 x) (hv.qpair hu hm) (hi.integrable_mul hu.l2)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [cross,Cells.U,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

lemma Cells.Lines.weak_kernel (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hp : Period W T) (hv : CellForm (some T) v) (hf : Continuous v.1)
    (he : ∀ u, CellForm (some T) u → Tangential.energy (some T) (c.U W) v u = 0) :
    CellKernel (some T) (c.U W) v.1 := by
  let G : ℂ × ℝ → ℝ := fun p => 2*(c.upper (coord p.1).1 - W (coord p.1))*p.2
  have hG : ContDiff ℝ 1 G := by
    have hz := coord.contDiff.comp (contDiff_fst (E := ℂ) (F := ℝ) (n := (1:ℕ∞ω)))
    have hu := hc.isUpper.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have hd := hw.1.1.of_le (show (1:ℕ∞ω) ≤ 2 by decide)
    exact (contDiff_const.mul ((hu.comp (contDiff_fst.comp hz)).sub (hd.comp hz))).mul contDiff_snd
  have hi := (hw.2.1.l2_mul hw.1.1.continuous hv.l2).const_smul (2:ℝ)
  have ha : Allowed (some T) W := ⟨hv.2.2.1,hp⟩
  obtain ⟨hd,he'⟩ := hc.classical_equation hv hf hi
    (((ha.mul hv.pair.1.val).smul 2).2) ((hw.1.1.continuous.mul hf).const_smul _)
    (fun u hu => by rw [hc.shift_pairing hw hv hu,he u hu,zero_add]) hG (fun z => by
      simp only [G,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]; ring)
  refine ⟨hd,hv.pair.1.val,hv.l2,fun x => ?_⟩
  have hh := congrFun he' x
  simp only [A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    Cells.U,Pi.sub_apply] at hh ⊢
  linarith only [hh]

end Tangential

