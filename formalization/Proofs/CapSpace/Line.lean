module
public import Proofs.PhaseFull

/-! The real normal-line Hilbert space and the two component state. -/
@[expose] public noncomputable section
namespace Tangential.CapSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
open PhaseDecay hiding wave

variable {p q : Point} {f k u v : Line} {X Y : Pair} {B C e : ℝ}

abbrev H := Lp ℝ 2 (volume : Measure ℝ)
abbrev Space := H × H

open Classical in
def pack (f : Line) : H := if h : MemLp f 2 then h.toLp f else 0

lemma rep (h : MemLp f 2) : ⇑(pack f) =ᵐ[volume] f := by
  rw [pack,dite_eq_left h]
  exact h.coeFn_toLp

lemma add (hf : MemLp f 2) (hk : MemLp k 2) :
    pack (f+k) = pack f + pack k :=
  Lp.ext ((rep (hf.add hk)).trans ((Lp.coeFn_add ..).trans ((rep hf).add (rep hk))).symm)

lemma sub (hf : MemLp f 2) (hk : MemLp k 2) :
    pack (f-k) = pack f - pack k :=
  Lp.ext ((rep (hf.sub hk)).trans ((Lp.coeFn_sub ..).trans ((rep hf).sub (rep hk))).symm)

lemma smul (hf : MemLp f 2) (r : ℝ) : pack (r • f) = r • pack f :=
  Lp.ext ((rep (hf.const_smul r)).trans ((Lp.coeFn_smul ..).trans ((rep hf).const_smul r)).symm)

lemma product (hf : MemLp f 2) (hk : MemLp k 2) : ⟪pack f,pack k⟫ = ∫ s, f s*k s := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rep hf,rep hk] with p h k
  simp only [Real.inner_apply,h,k]

lemma square_norm (hf : MemLp f 2) : ‖pack f‖^2 = ∫ s, f s^2 := by
  rw [← real_inner_self_eq_norm_sq,product hf hf]
  simp only [sq]

def weight (s : ℝ) := exp (-1*|s|)

lemma weight_sq : MemLp weight 2 := by
  apply (memLp_two_iff_integrable_sq (by unfold weight; fun_prop)).mpr
  simpa only [weight,sq,← Real.exp_add,← add_mul,show (-1:ℝ)+ -1 = -2 by norm_num]
    using exp_abs_int (by norm_num : (0:ℝ)<2)

lemma bound (hf : MemLp f 2) (hB : 0 ≤ B) (hb : ∀ s, |f s| ≤ B*weight s) :
    ‖pack f‖ ≤ B*‖pack weight‖ := by
  have he : ‖pack f‖ ≤ ‖pack (B • weight)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [rep hf,rep (weight_sq.const_smul B)] with s hs he
    rw [hs,he,Real.norm_eq_abs,Real.norm_eq_abs,Pi.smul_apply,smul_eq_mul]
    exact (hb s).trans (le_abs_self _)
  rwa [smul weight_sq,norm_smul,Real.norm_eq_abs,abs_of_nonneg hB] at he

end Tangential.CapSpace
