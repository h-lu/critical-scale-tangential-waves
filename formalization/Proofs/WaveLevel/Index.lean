module
public import Proofs.WaveLevel.Sign

/-! The exact Morse index and classical nullspace at the isolated phase level. -/
@[expose] public noncomputable section
namespace Tangential.WaveLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi GapForm

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {u v f : Field} {U : Wall.System g h u} {V : Wall.System g h v}
  {i j : ℕ} {X Y : graph g.Ω} {F D R : H g.Ω} {e γ ε α β C B K : ℝ}

variable (hb : Band (g.eigenvalue h u) n γ ε) (hs : g.Spectrum h u)
include hb hs

lemma negative_index (hl : g.eigenvalue h u (2*n) < 0) :
    g.Index h u (2*n) := by
  have hn := hb.index
  apply GapForm.count hs
  ext i
  constructor
  · rintro ⟨hi,he⟩
    refine ⟨hi,?_⟩
    by_contra! hf
    linarith only [hb.right i (by omega),hb.pos,he]
  rintro ⟨hi,hj⟩
  have hx : i ≤ 2*n := by omega
  exact ⟨hi,(hs.1 hi (hi.trans hx) hx).trans_lt hl⟩

lemma other_index (hl : 0 ≤ g.eigenvalue h u (2*n)) :
    g.Index h u (2*n-1) := by
  have hn := hb.index
  apply GapForm.count hs
  rw [show 2*n-1+1 = 2*n by omega]
  ext i
  constructor
  · rintro ⟨hi,he⟩
    exact ⟨hi,lt_of_not_ge fun h => he.not_ge (hl.trans
      (hs.1 (show 2*n ∈ Ici 1 by change 1 ≤ 2*n; omega) hi h))⟩
  rintro ⟨hi,hj⟩
  exact ⟨hi,(hb.left i hi hj).trans (by linarith only [hb.pos])⟩

lemma nonsingular (hl : g.eigenvalue h u (2*n) ≠ 0) : g.Nullity h u 0 := by
  obtain ⟨k,⟨_,he⟩,hh⟩ := hs.2.2.2.2 0
  have hf : {i | 1 ≤ i ∧ g.eigenvalue h u i = 0} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro i ⟨hi,hz⟩
    exact hl ((congrArg (g.eigenvalue h u)
      (hb.unique hi (by rw [hz,abs_zero]; linarith only [hb.pos]))).symm.trans hz)
  rw [hf,ncard_empty] at he
  exact he.symm ▸ hh

lemma singular (hl : g.eigenvalue h u (2*n) = 0) : g.Nullity h u 1 := by
  have h₀ := hb.simple hs
  rw [hl] at h₀
  exact h₀

omit hs in
lemma sign (b₀ : Branch U Y D γ β r) : Real.sign (g.eigenvalue h u (2*n)) = Real.sign β := by
  obtain ⟨W⟩ := U.resolution
  have hn := hb.index
  have he : g.eigenvalue h u (2*n) = W.l (2*n-1) := by
    simpa only [show 2*n-1+1 = 2*n by omega] using W.level (2*n-1)
  rw [he]
  exact b₀.sign W (edges W hb)

omit hs in
lemma span (b₀ : Branch U Y D γ β r) (hl : g.eigenvalue h u (2*n) = 0)
    (hf : ContinuousOn f g.closed) (he : ⇑(J g.Ω Y) =ᵐ[μ g.Ω] f)
    (hv : g.Mode h u 0 v) : ∃ t : ℝ, g.equal v (t • f) := by
  obtain ⟨W⟩ := U.resolution
  have hn := hb.index
  have h₀ : W.l (2*n-1) = 0 := by
    rw [← W.level,show 2*n-1+1 = 2*n by omega,hl]
  obtain ⟨X,hx,hu⟩ := U.from_mode hv
  obtain ⟨t,ht⟩ := b₀.kernel W (edges W hb) h₀ (zero_law hu)
  refine ⟨t,eq_on_closure U.dom.opened hv.1.1.continuousOn (continuousOn_const.smul hf) ?_⟩
  have hi : ⇑(J g.Ω X) =ᵐ[μ g.Ω] v := hx.val
  rw [ht] at hi
  exact hi.symm.trans ((Lp.coeFn_smul ..).trans (he.const_smul t))

end Tangential.WaveLevel
