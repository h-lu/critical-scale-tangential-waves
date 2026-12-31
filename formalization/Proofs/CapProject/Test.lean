module
public import Proofs.CapProject.Control

/-! The ordered pair of symplectic constraints, with its derivative along arbitrary paths. -/
@[expose] public noncomputable section
namespace Tangential.CapProject
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space}

def test (a b v : Space) : Pt := (skew b v, -skew a v)
def pair (d : Built g c A I₀) (h : ℝ) (p : Point) :=
  test (col d h ex p) (col d h ey p)
def changeCols (d : Built g c A I₀) (h : ℝ) (p q : Point) :=
  test (fderiv ℝ (col d h ex) p q) (fderiv ℝ (col d h ey) p q)
def constraint (d : Built g c A I₀) (h : ℝ) (p : Point) (U : Space) :=
  pair d h p (U - sheet d h p)
def update (d : Built g c A I₀) (h y : ℝ) (U : Space) (Z : Pt) :=
  Z + constraint d h (1,y,Z) U

lemma test_zero : test U V W = 0 ↔ skew U W = 0 ∧ skew V W = 0 := by
  simp [test,and_comm]

lemma test_bound (hu : ‖U‖ ≤ C) (hv : ‖V‖ ≤ C) (W : Space) :
    ‖test U V W‖ ≤ 2*C*‖W‖ := by
  rw [test,Prod.norm_def,norm_neg,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le ((skew_bound ..).trans (by gcongr)) ((skew_bound ..).trans (by gcongr))

lemma Control.pair (hc : Control d h C) (hp : p ∈ zone I₀) (W : Space) :
    ‖pair d h p W‖ ≤ 2*C*‖W‖ :=
  test_bound (hc.first p hp _ (Or.inl rfl)) (hc.first p hp _ (Or.inr rfl)) _

lemma Control.change (hc : Control d h C) (hp : p ∈ zone I₀) (v : Pt) (W : Space) :
    ‖changeCols d h p (phaseDir v) W‖ ≤ 2*(2*C*‖v‖)*‖W‖ :=
  test_bound (hc.next hp (Or.inl rfl) v) (hc.next hp (Or.inr rfl) v) _

lemma pair_col (hh : d.Valid h) (hp : p ∈ zone I₀) (v : Pt) :
    pair d h p (col d h (phaseDir v) p) = (-skew (col d h ex p) (col d h ey p)) • v := by
  rw [← sheet_d hh hp,along,sheet_d hh hp,sheet_d hh hp]
  simp only [pair,test,skew_add,skew_scale,skew_self,swap (col d h ey p) (col d h ex p),
    Prod.smul_mk,smul_eq_mul]
  ext <;> simp <;> ring

lemma pair_sub (d : Built g c A I₀) (h : ℝ) (p : Point) (U V : Space) :
    pair d h p (U-V) = pair d h p U - pair d h p V := by
  ext <;> simp only [pair,test,skew_sub,Prod.fst_sub,Prod.snd_sub] <;> ring

lemma constraint_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    {F : E → Point} {G : E → Space}
    (hh : d.Valid h) (hp : F z ∈ zone I₀)
    (hf : ContDiffAt ℝ ∞ F z) (hg : ContDiffAt ℝ ∞ G z) :
    ContDiffAt ℝ ∞ (fun u => constraint d h (F u) (G u)) z := by
  have hr := hg.sub ((sheet_reg hh hp).comp z hf)
  exact (skew_smooth ((col_reg hh hp ey).comp z hf) hr).prodMk
    (skew_smooth ((col_reg hh hp ex).comp z hf) hr).neg

lemma constraint_d {F : ℝ → Point} {G : ℝ → Space}
    (hh : d.Valid h) (hp : F t ∈ zone I₀) (hf : HasDerivAt F q t) (hg : HasDerivAt G U t) :
    HasDerivAt (fun u => constraint d h (F u) (G u))
      (changeCols d h (F t) q (G t - sheet d h (F t)) +
        pair d h (F t) (U - col d h q (F t))) t := by
  have hd := ((sheet_reg hh hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hf
  rw [sheet_d hh hp] at hd
  have he (w : Point) := skew_d
    (((col_reg hh hp w).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hf) (hg.sub hd)
  have hr := (he ey).prodMk (he ex).neg
  simp only [neg_add] at hr
  exact hr

end Tangential.CapProject
