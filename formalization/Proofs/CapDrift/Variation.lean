module
public import Proofs.CapDrift.Transport

/-! The constraint differential in the actual and purely rotating directions. -/
@[expose] public noncomputable section
namespace Tangential.CapDrift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed CapProject

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space} {D η : ℝ} {f : Field} {E J H T S : Pair} {N M L₀ G : Line}

def variation (d : Built g c A I₀) (h : ℝ) (p : Point) (U V : Space) (q : Point) : Pt :=
  changeCols d h p q (U-sheet d h p) + CapProject.pair d h p (V-col d h q p)

lemma variation_rot (d : Built g c A I₀) (h : ℝ) (p : Point) (U V : Space) :
    variation d h p U V (direction d h p) =
      (scalar d h p U V ey,-scalar d h p U V ex) := by
  simp only [variation,changeCols,CapProject.pair,test,scalar,Prod.mk_add_mk,neg_add]

lemma variation_add (hh : d.Valid h) (hz : action Z ≤ I₀) (y : ℝ) (U V : Space)
    (q : Point) (v : Pt) :
    variation d h (1,y,Z) U V (q+phaseDir v) = variation d h (1,y,Z) U V q +
      (fderiv ℝ (update d h y U) Z v - v) := by
  have hp := in_zone y hz
  have h₁ : changeCols d h (1,y,Z) (q+phaseDir v) (U-sheet d h (1,y,Z)) =
      changeCols d h (1,y,Z) q (U-sheet d h (1,y,Z)) +
      changeCols d h (1,y,Z) (phaseDir v) (U-sheet d h (1,y,Z)) := by
    simp only [changeCols,test,map_add,skew_left,neg_add,Prod.mk_add_mk]
  have h₂ : col d h (q+phaseDir v) (1,y,Z) = col d h q (1,y,Z) + col d h (phaseDir v) (1,y,Z) := by
    rw [← sheet_d hh hp,map_add,sheet_d hh hp,sheet_d hh hp]
  rw [variation,variation,h₁,h₂,sub_add_eq_sub_sub,CapProject.pair_sub d h _ (V-col d h q _),
    pair_col hh hp,update_d hh hz,neg_smul,add_smul,one_smul]
  abel

def deviation (d : Built g c A I₀) (h : ℝ) (Z : ℝ → Pt) (t : ℝ) :=
  deriv Z t - d.approx.freq h (h*t) (action (Z t)) • rot (Z t)

lemma actual_direction {Z : ℝ → Pt} (d : Built g c A I₀) (h : ℝ)
    (hz : ContDiff ℝ ∞ Z) (t : ℝ) :
    HasDerivAt (fun s => base h s (Z s))
      (direction d h (base h t (Z t)) + phaseDir (deviation d h Z t)) t := by
  have he : direction d h (base h t (Z t)) + phaseDir (deviation d h Z t) =
      (0,h,deriv Z t) := by
    simp only [direction,PhaseBracket.speed,slow,vector,phaseDir,base,Prod.smul_mk,smul_eq_mul,
      mul_zero,mul_one,Prod.mk_add_mk,add_zero,zero_add,smul_zero,deviation]
    change (_,_,d.approx.freq h (h*t) (action (Z t)) • rot (Z t) + _) = _
    rw [add_sub_cancel]
  rw [he]
  exact (hasDerivAt_const t (1:ℝ)).prodMk ((by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul h :
      HasDerivAt (fun s => h*s) h t).prodMk ((hz.differentiable (by simp) t).hasDerivAt))

lemma variation_zero {Z : ℝ → Pt} (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed)
    (hz : ContDiff ℝ ∞ Z) (ht : action (Z t) ≤ I₀)
    (hc : ∀ s, constraint d h (base h s (Z s)) (CapProject.read d h f s) = 0) :
    variation d h (base h t (Z t)) (CapProject.read d h f t) (toSpace (physicalD d h f t))
      (direction d h (base h t (Z t)) + phaseDir (deviation d h Z t)) = 0 := by
  have ha := constraint_d (F:=fun s => base h s (Z s)) hh (in_zone (h*t) ht)
    (actual_direction d h hz t) (CapField.read_d hh hf t)
  exact ha.unique ((hasDerivAt_const t (0:Pt)).congr_of_eventuallyEq (Eventually.of_forall hc))

lemma variation_est {Z : ℝ → Pt} (ha : Control d h C)
    (hf : ContDiffOn ℝ ∞ f g.closed) (hz : ContDiff ℝ ∞ Z) (ht : action (Z t) ≤ I₀)
    (hc : ∀ s, constraint d h (base h s (Z s)) (CapProject.read d h f s) = 0)
    (he : ‖CapProject.read d h f t - sheet d h (base h t (Z t))‖ ≤ radius C) :
    mag (deviation d h Z t) ≤ 4 *
      ‖variation d h (base h t (Z t)) (CapProject.read d h f t) (toSpace (physicalD d h f t))
        (direction d h (base h t (Z t)))‖ := by
  have hb := variation_zero ha.valid hf hz ht hc
  unfold base at hb
  rw [variation_add ha.valid ht] at hb
  have hu := ContinuousLinearMap.le_of_opNorm_le _
    (ha.contracts (y:=h*t) (U:=CapProject.read d h f t) ht he) (deviation d h Z t)
  rw [← add_sub_assoc,sub_eq_zero] at hb
  have lemma₀ {x y z : Pt} (he : x+y=z) (hu : ‖y‖ ≤ 1/2*‖z‖) :
      mag z ≤ 4 * ‖x‖ := by
    have hu' := norm_add_le x y
    rw [he] at hu'
    linarith only [hu,hu',mag_le_norm z]
  exact lemma₀ hb hu

end Tangential.CapDrift
