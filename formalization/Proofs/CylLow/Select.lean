module
public import Proofs.CylLow.Bounds

/-! Eliminating the constant radial moment while keeping a uniformly sized solution. -/
@[expose] public noncomputable section
namespace Tangential.CylLow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Galerkin CylForm CylStrip CylPath CylColumns CylSize CylReturn

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u : Field} {B C D T L l e : ℝ} {S : System c T M V} {X Y : H T}


lemma near_sup (f : SupField) (hn : (f:Field) ≠ 0) :
    ∃ p, f p ≠ 0 ∧ ∀ y, |(f p)⁻¹*f y| ≤ 2 := by
  have hf : f ≠ 0 := fun he => hn (he ▸ rfl)
  have hp := norm_pos_iff.mpr hf
  obtain ⟨p,hp'⟩ : ∃ p, ‖f‖/2 < ‖f p‖ := by
    by_contra! h
    exact (half_lt_self hp).not_ge (BoundedContinuousFunction.norm_le_of_nonempty.mpr h)
  rw [Real.norm_eq_abs] at hp'
  have hv := (half_pos hp).trans hp'
  refine ⟨p,abs_pos.mp hv,fun y => ?_⟩
  rw [abs_mul,abs_inv,inv_mul_le_iff₀ hv]
  exact (f.norm_coe_le_norm y).trans (by linarith)

lemma eliminate (w : S.Resolution) (j : Fin 2 → ℕ) (hj : Function.Injective j)
    (hu : L2Cell (some T) u) :
    ∃ z : Fin 2 → ℝ, (S.frame.B (span w j z):Field) ≠ 0 ∧
      pair (some T) u (S.frame.B (span w j z)) = 0 := by
  obtain ⟨z,hz,he⟩ := excess_coordinates 2 (by simp : Fintype.card Unit < 2)
    (fun i _ => pair (some T) (w.vec (j i)) u)
  refine ⟨z,?_,?_⟩
  · have h0 := w.positive hj hz
    rw [← S.J_mass (w.domain_sum ..),System.Resolution.combine,fst_jet_sum] at h0
    simp only [Prod.smul_fst,jet,← Span.val,S.J_embed] at h0
    apply S.value_nonzero
    intro ht
    simp [ht] at h0
  rw [Span.val,pair_comm,pair_sum _ (fun i _ => (w.l2 (j i)).const_smul (z i)) hu]
  simp_rw [pair_smul]
  exact he ()

lemma select (w : S.Resolution) (ctl : Control S a L C) (ha : 0 < a) (hl : 0 < L)
    (hc : 0 < C) (he : e ∈ Icc (0:ℝ) 1)
    (hu : L2Cell (some T) u) {i j : ℕ} (hne : i ≠ j)
    (hi : |w.l i| ≤ e) (hj : |w.l j| ≤ e) :
    ∃ f r, Candidate S (sizeConst a L C) e f r ∧ (∃ p, f p = 1) ∧ pair (some T) u f = 0 := by
  let k : Fin 2 → ℕ := ![i,j]
  have hk : Function.Injective k := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [k,hne,hne.symm] at h ⊢
  have hv : ∀ t, |w.l (k t)| ≤ e := by intro t; fin_cases t; exact hi; exact hj
  obtain ⟨z,hn,ho⟩ := eliminate w k hk hu
  let F := S.frame.B (span w k z)
  obtain ⟨p,hp,hb⟩ := near_sup F hn
  let a' := (F p)⁻¹
  have heq : S.frame.B (span w k (a' • z)) = a' • F := by
    simp only [span,F,Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,map_smul]
  have hb' : ∀ q, |S.frame.B (span w k (a' • z)) q| ≤ 2 := by rw [heq]; exact hb
  refine ⟨_,_,of_span w ctl ha hl hc hk hv he hb',⟨p,?_⟩,?_⟩
  · rw [heq]
    exact inv_mul_cancel₀ hp
  rw [heq]
  change pair (some T) u (a' • (S.frame.B (span w k z):Field)) = 0
  rw [pair_smul_right,ho,mul_zero]

end Tangential.CylLow
