module
public import Proofs.Cubic.Sturm
public import TauCeti.Analysis.InnerProductSpace.Variational.Fredholm

/-! The two resolvents in the bifurcation formula.  Work on the same
shifted energy graph as for the normal eigenbasis. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Cells.Lines
variable {c : Cells} (hc : c.Lines)
include hc

lemma lower_level {r : ℝ} {f : Line} (hf : LineMode c.lower r f) :
    r = -c.a ∨ 0 < r := by
  obtain ⟨l,e,hi,_,h1,h2,_,_,_,hall,_⟩ := hc.lower_spectrum
  obtain ⟨i,hi',rfl,_⟩ := hall r f hf
  rcases eq_or_lt_of_le hi' with h|h
  · exact Or.inl (h ▸ h1)
  exact Or.inr (h2.trans_le (hi.monotoneOn (by simp) hi' h))

lemma no_level {t : ℝ} (ht : t = 0 ∨ t = 4) {r : ℝ} {f : Line}
    (hf : LineMode c.lower r f) : r+t*c.a ≠ 0 := by
  have hp := hc.a_pos
  rcases hc.lower_level hf with h|h <;> rcases ht with rfl|rfl <;> linarith

lemma phi_sq : MemLp (fun s => c.φ s^2) 2 := by
  apply (memLp_two_iff_integrable_sq (hc.phi_smooth.continuous.pow 2).aestronglyMeasurable).mpr
  simpa only [Pi.pow_apply,← pow_mul] using! hc.phi_four

def sqVec := hc.phi_sq.toLp _
def phiVec := hc.lower_mode.1.2.1.toLp _
lemma sqVec_ae : ⇑hc.sqVec =ᵐ[volume] fun s => c.φ s^2 := hc.phi_sq.coeFn_toLp
lemma phiVec_ae : ⇑hc.phiVec =ᵐ[volume] c.φ := hc.lower_mode.1.2.1.coeFn_toLp

end Cells.Lines

namespace LineForm
variable {A : Weight} {c : Cells} {d : ℝ}

def Resolves (u : graph A) (κ : ℝ) (f : H) :=
  ∀ v, ⟪u,v⟫ - κ * ⟪J A u,J A v⟫ = ⟪f,J A v⟫

lemma Resolves.coeff {u v : graph A} {κ l : ℝ} {f : H}
    (hu : Resolves u κ f) (hv : Eigen v l) :
    (l-κ)*⟪J A u,J A v⟫ = ⟪f,J A v⟫ := by
  rw [sub_mul,← hu,real_inner_comm v,real_inner_comm (J A v),hv]

theorem resolve (hc : c.Lines) (hA : ∀ s, |s| ≤ A s^2)
    (hd : ∀ s, 1+A s^2 = 2*c.lower s+d)
    {t : ℝ} (ht : t = 0 ∨ t = 4) (f : H) :
    ∃ u : graph A, Resolves u (d-t*c.a) f := by
  let B := innerSL ℝ (E:=graph A)
  have hb : IsCoercive B := by
    refine ⟨1,one_pos,fun u => ?_⟩
    change 1*‖u‖*‖u‖ ≤ ⟪u,u⟫
    rw [one_mul,real_inner_self_eq_norm_sq,sq]
  rcases hb.fredholmAlternative_formPerturbation (compact hA) (d-t*c.a) with h|h
  · obtain ⟨u,hne,hu⟩ := h
    have he : Eigen u (d-t*c.a) := fun v => sub_eq_zero.mp (hu v)
    have hn : J A u ≠ 0 := by
      intro hz
      have he' := he u
      rw [hz,inner_zero_left,mul_zero,inner_self_eq_zero] at he'
      exact hne he'
    have hp := norm_pos_iff.mpr hn
    let v := ‖J A u‖⁻¹ • u
    have hv : Eigen v (d-t*c.a) := by
      intro z
      unfold v
      erw [map_smul,
        real_inner_smul_left u z,real_inner_smul_left,he]
      ring
    have h1 : ‖J A v‖ = 1 := by
      unfold v
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    exact (hc.no_level ht (hv.mode h1 hd).1 (by ring)).elim
  obtain ⟨u,hu,_⟩ := h ((innerSL ℝ f).comp (J A))
  exact ⟨u,hu⟩

end LineForm
end Tangential
