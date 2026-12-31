module
public import Proofs.WindowTest.Change

/-! A physical spectral gap forces the same inequality in each normalized chart. -/
@[expose] public noncomputable section
namespace Tangential.WindowTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall TubeMeasure
open scoped RealInnerProductSpace

open Blowup
variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B h a C δ y t k : ℝ}
  {H : Steps} {X : ℕ → Pt} {U : Solutions} {u f φ V W ψ : Field}


def linear (V φ : Field) : Field := fun p => -lap φ p + 2 * V p * φ p

def square (f : Field) := ∫ p, (f p)^2

lemma off {p : Pt} (hp : p ∉ tsupport φ) : φ p = 0 ∧ lap φ p = 0 := by
  have hx := notMem_tsupport_iff_eventuallyEq.mp hp
  refine ⟨hx.eq_of_nhds,?_⟩
  rw [Certificate.congr_lap hx, lap, dx_zero, dy_zero, dx_zero, dy_zero, add_zero]
  rfl

lemma full_mass {D : Set Pt} (hs : ∀ p ∉ D, f p = 0) : sqMass D f = square f :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [hs p hp]; norm_num

lemma transfer {e : Pt → Pt} (b : Frame e (h^2*k)) (hg : g.Admissible)
    (hu : g.Solution h u) (hd : 0 < δ) (hm : Miss g h u δ)
    (hV : ∀ p, 2 * V p = k * g.potential h u (e p))
    (ht : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hi : ∀ p ∈ tsupport φ, e p ∈ g.Ω) :
    (k*δ)^2 * square φ ≤ square (linear V φ) := by
  obtain ⟨d,rfl,hD⟩ := b.rev
  let ψ := φ ∘ d.symm
  have hψ : ContDiff ℝ ∞ ψ := ht.comp hD
  have hi' : tsupport ψ ⊆ g.Ω := by
    intro p hp
    rw [← d.apply_symm_apply p]
    apply hi
    contrapose hp
    exact notMem_tsupport_iff_eventuallyEq.mpr
      ((notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto d.symm.continuous.continuousAt)
  have hb := test_bound hg hu hd hm ⟨hψ,hc.comp_homeomorph d.symm,hi'⟩
  rw [full_mass (f:=ψ) (fun p hp => (off (mt (@hi' p) hp)).1),
      full_mass (f:=g.P h u ψ) (fun p hp => by
        obtain ⟨hx,hy⟩ := off (mt (@hi' p) hp)
        simp [Geometry.P,hx,hy])] at hb
  have eφ : ψ ∘ d = φ := by ext; simp [ψ]
  have eq : linear V φ = fun p => k * g.P h u ψ (d p) := by
    ext p
    have hl := b.laplace ψ hψ p
    rw [eφ] at hl
    have ht' : ψ (d p) = φ p := congrFun eφ p
    rw [linear,hl,hV,Geometry.P,ht']
    ring
  obtain ⟨l,hl,he⟩ := b.mass
  have em : square φ = l * square ψ := by rw [← eφ]; exact he (fun p => ψ p ^ 2)
  have ep : square (linear V φ) = k^2 * (l * square (g.P h u ψ)) := by
    rw [eq,square]
    simp only [mul_pow,integral_const_mul]
    rw [he (fun p => (g.P h u ψ p)^2)]
    rfl
  rw [em,ep,mul_pow,mul_assoc, mul_left_comm (δ^2) l]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hl.le) (sq_nonneg _)

end Tangential.WindowTest
