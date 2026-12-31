module
public import Proofs.Repeat.Integral

/-! One scalar constraint stabilizes each half-period. The
comparison retains the physical coordinates and the actual
potential, including on the two reflection axes. -/
public noncomputable section
namespace Tangential.Repeat
open Set Filter MeasureTheory Rates Galerkin
open scoped Topology
variable {T L : ℝ} {f U W : Field} {c : Cells}

lemma energy_limit (hl : 0 < L) (hf : Core T f) (hu : NormalBound U) :
    Tendsto (fun n => cellQ (some (L/2)) U (pulled L n f)) atTop
      (𝓝 (cellQ (some (L/2)) U (jet f))) := by
  have hy := rapid_pull hf.second L
  have hx := rapid_pull hf.first L
  have hh := rapid_pull hf L
  have h2 : NormalBound (fun x => (2:ℝ)*U x) :=
    (NormalBound.bounded (f:=fun _ => (2:ℝ)) continuous_const (fun _ => le_rfl)).mul hu
  have hr := ((hx.growth.mul_rapid hx).add (hy.growth.mul_rapid hy)).add
    ((norm_growth h2).mul_rapid (hh.growth.mul_rapid hh))
  refine integral_limit (F:=fun n => density U (pulled L n f)) ?_ (fun n => ?_) (fun x h => ?_)
  · unfold density
    simpa only [pulled,one_mul,sq,Pi.add_def,Pi.mul_def] using hr
  · exact (continuous_const.mul (((pull_reg hf.first L n).continuous.pow 2).add
      ((pull_reg hf.second L n).continuous.pow 2))).add
      (h2.1.mul ((pull_reg hf L n).continuous.pow 2))
  exact (tendsto_const_nhds.mul (((pull_tends hl hf.first x h).pow 2).add
    ((pull_tends hl hf.second x h).pow 2))).add
    (tendsto_const_nhds.mul ((pull_tends hl hf x h).pow 2))

lemma half_fold (hc : c.Lines) (hw : Variational c.upper L W) (he : EvenZ W)
    (hf : Core T f) (n : ℕ) :
    0 ≤ cubic L W * cellQ (some (L/2)) (c.U W) (pulled L n f) +
      2 * pair (some (L/2)) (pull L n f) (W*W) ^ 2 := by
  have hl := hw.allowed.1
  have hu := (hc.matched_iff _).mpr (.inr hw.cell)
  have hv := pull_form hl hf n
  have hd := pull_energy hl hf hu n
  have hh := hw.second _ hv
  have hQ : cellQ (some L) (c.U W) (pulled L n f) =
      2 * cellQ (some (L/2)) (c.U W) (pulled L n f) := by
    refine double hl ((pull_confined hf L n).int_density hu) (fun s z => ?_)
    have hm (g : Field) := mirror (L:=L) (f:=pull L n g)
      (funext fun x => by simp only [shift,pull,periodic hl n x.2]) (pull_even L n g) s z
    simp only [pulled,Cells.U,Pi.sub_apply,liftLine,mirror hw.allowed.2 he s z,hm]
  have hP : pair (some L) (pull L n f) (W*W) =
      2 * pair (some (L/2)) (pull L n f) (W*W) := by
    refine double hl (hv.l2.integrable_mul (hw.norms hc).2) (fun s z => ?_)
    have hp : Period (pull L n f) L := hv.pair.1.val.2
    simp only [Pi.mul_apply,mirror hw.allowed.2 he s z,mirror hp (pull_even L n f) s z]
  change 0 ≤ cubic L W * cellQ (some L) (c.U W) (jet (pull L n f)) +
    pair (some L) (pull L n f) (W*W) ^ 2 at hh
  rw [hQ] at hd
  rw [hP] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hd hw.pos.le]

lemma half_bound (hc : c.Lines) (hw : Variational c.upper L W) (he : EvenZ W)
    (hf : Core T f) :
    0 ≤ cubic L W * cellQ (some (L/2)) (c.U W) (jet f) +
      2 * pair (some (L/2)) f (W*W) ^ 2 := by
  have hW := hw.cell.core hc.isUpper hw.allowed.2
  have hq := energy_limit hw.allowed.1 hf ((NormalBound.upper hc.isUpper).sub hW.decay.bound)
  have hp := combo_limit hw.allowed.1 hf (hW.mul hW).decay.bound
  exact ge_of_tendsto' ((hq.const_mul _).add ((hp.pow 2).const_mul _))
    (fun n => half_fold hc hw he hf n)

end Tangential.Repeat
