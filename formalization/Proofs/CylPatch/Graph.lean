module
public import Proofs.CylStrip.Gain
public import Proofs.CylStrip.Representative

/-! Localized graph coordinates, including the commutator with the confining reference operator. -/
@[expose] public noncomputable section
namespace Tangential.CylPatch
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylBase CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

variable {d e j k₁ : SupField}

lemma upper (hc : c.Lines) (T : ℝ) : Smooth T (liftLine c.upper) :=
  ⟨hc.2.2.2.1.comp contDiff_fst,rfl⟩

variable (b : Frame c T) (hχ : Strip T R χ) (t : Pt) (x : H T)

def low (hχ : Strip T R χ) (t : Pt) : H T →L[ℝ] H T := (CylStrip.move hχ t).comp b.R
def part (hχ : Strip T R χ) (i : Fin 7) (t : Pt) : H T →L[ℝ] H T :=
  (CylStrip.move hχ t).comp (b.component i)

def commutator :=
  (2:ℝ) • low b (hχ.mul (upper b.lines T)) t -
  low b hχ.first.first t - low b hχ.second.second t -
  (2:ℝ) • part b hχ.first 1 t - (2:ℝ) • part b hχ.second 2 t

def graph :=
  CylStrip.move hχ t - (2:ℝ) • (CylStrip.move hχ t).comp (weight b) + commutator b hχ t

abbrev μ (T : ℝ) := volume.restrict (region (some T))

lemma low_ae (u : D T) :
    ⇑(low b hχ t (b.input u)) =ᵐ[μ T] χ * push u.val t := by
  rw [low,ContinuousLinearMap.comp_apply,b.R_input,move_embed b]
  exact read_ae _ _ _

lemma part_ae (i : Fin 7) (u : D T) :
    ⇑(part b hχ i t (b.input u)) =ᵐ[μ T] χ * push (graphData u.val i) t := by
  rw [part,ContinuousLinearMap.comp_apply,comp_move b,← D.entry_val]
  exact read_ae _ _ _

lemma commute_ae (u : D T) : ⇑(commutator b hχ t (b.input u)) =ᵐ[μ T]
    (2:ℝ) • ((χ * liftLine c.upper) * push u.val t) -
      (dx (dx χ)) * push u.val t - (dy (dy χ)) * push u.val t -
      (2:ℝ) • (dx χ * push (dx u.val) t) - (2:ℝ) • (dy χ * push (dy u.val) t) :=
  (Lp.coeFn_sub ..).trans (((Lp.coeFn_sub ..).trans (((Lp.coeFn_sub ..).trans
    (((Lp.coeFn_sub ..).trans (((Lp.coeFn_smul ..).trans
      ((low_ae b (hχ.mul (upper b.lines T)) t u).const_smul (2:ℝ))).sub
      (low_ae b hχ.first.first t u))).sub (low_ae b hχ.second.second t u))).sub
        ((Lp.coeFn_smul ..).trans ((part_ae b hχ.first t 1 u).const_smul (2:ℝ))))).sub
          ((Lp.coeFn_smul ..).trans ((part_ae b hχ.second t 2 u).const_smul (2:ℝ))))

lemma graph_input (u : D T) : graph b hχ t (b.input u) =
    b.input (CylStrip.clip hχ (smooth_core u.good) t) := by
  have h₁ := move_rep b hχ t (b.input_ae u) (u.good.operator b.lines.isUpper).period
    (u.good.operator b.lines.isUpper).smooth.continuous
  have h₂ := move_rep b hχ t (weight_ae b u) (u.good.weighted b.lines.isUpper).period
    (u.good.weighted b.lines.isUpper).smooth.continuous
  apply Lp.ext
  refine ((Lp.coeFn_add ..).trans (((Lp.coeFn_sub ..).trans
    (h₁.sub ((Lp.coeFn_smul ..).trans (h₂.const_smul (2:ℝ))))).add
      (commute_ae b hχ t u))).trans (EventuallyEq.trans ?_ (b.input_ae _).symm)
  filter_upwards with p
  change _ = A c.upper (χ * push u.val t) p
  have hf := (smooth_core u.good).push t
  simp only [A,lap,dx_mul hχ.diff hf.diff,dy_mul hχ.diff hf.diff,
    dx_add (hχ.first.diff.mul hf.diff) (hχ.diff.mul hf.first.diff),
    dy_add (hχ.second.diff.mul hf.diff) (hχ.diff.mul hf.second.diff),
    dx_mul hχ.first.diff hf.diff,dx_mul hχ.diff hf.first.diff,dy_mul hχ.second.diff hf.diff,
    dy_mul hχ.diff hf.second.diff,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Pi.neg_apply]
  simp only [push_x,push_y,push,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  ring

end Tangential.CylPatch
