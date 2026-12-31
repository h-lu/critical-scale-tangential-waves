module
public import Proofs.CapField.Residual

/-! Cancellation of the normal derivatives in the integral of the differentiated symplectic constraint. -/
@[expose] public noncomputable section
namespace Tangential.CapDrift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed CapProject

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space} {D η : ℝ} {f : Field} {E J H T S : Pair} {N M L₀ G : Line}

open PhaseDecay hiding wave

structure Track (u v : Line) : Prop where
  base : MemLp u 2
  diff : MemLp v 2
  has : ∀ s, HasDerivAt u (v s) s

lemma track {L : Set Point} {U : Data} (hu : Family L U) (hp : p ∈ L) :
    Track (U p) (dn U p) :=
  ⟨PhaseLine.square hu.param hp,PhaseLine.square hu.d.param hp,hu.normal p hp⟩

lemma Track.sub {a b c d : Line} (h : Track a b) (k : Track c d) :
    Track (a-c) (b-d) :=
  ⟨h.base.sub k.base,h.diff.sub k.diff,fun s => (h.has s).sub (k.has s)⟩

lemma integrate_by_parts {a b c d : Line} (h : Track a b) (k : Track c d) :
    (∫ s, b s*c s) = -(∫ s, a s*d s) := by
  apply eq_neg_of_add_eq_zero_left
  change (∫ s, (b*c) s) + (∫ s, (a*d) s) = 0
  rw [← integral_add (h.diff.integrable_mul k.base) (h.base.integrable_mul k.diff)]
  exact integral_eq_zero_of_hasDerivAt_of_integrable (fun s => (h.has s).mul (k.has s))
    ((h.diff.integrable_mul k.base).add (h.base.integrable_mul k.diff))
    (h.base.integrable_mul k.base)

def wedge (E J : Pair) : Line := fun s => E.1 s * J.2 s - E.2 s * J.1 s

lemma integrable_wedge (he : squarePair E) (hj : squarePair J) :
    Integrable (wedge E J) :=
  (he.1.integrable_mul hj.2).sub (he.2.integrable_mul hj.1)

structure Side (M : Line) (E : Pair) (N : Line) : Prop where
  normal : Track E.1 (deriv E.1)
  flux : Track N (deriv N)
  eq : ∀ s, N s = M s * deriv E.1 s

lemma boundary {K : Line} (he : Side M E N) (hj : Side M J K) :
    (∫ s, deriv N s * J.1 s) = ∫ s, E.1 s*deriv K s := by
  rw [integrate_by_parts he.flux hj.normal,← neg_eq_iff_eq_neg.mpr
    (integrate_by_parts he.normal hj.flux)]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [he.eq,hj.eq]
  ring

lemma wronskian {K : Line} (he : Side M E N) (hj : Side M J K)
    (he' : squarePair E) (hj' : squarePair J) (ht : squarePair T) (hs : squarePair S)
    (hf : ∀ s, wedge T J s + wedge E S s =
      G s + (deriv N s * J.1 s - E.1 s * deriv K s)) :
    skew (toSpace T) (toSpace J) + skew (toSpace E) (toSpace S) = ∫ s, G s := by
  have h₁ := integrable_wedge ht hj'
  have h₂ := integrable_wedge he' hs
  have h₃ := he.flux.diff.integrable_mul hj'.1
  have h₄ := he'.1.integrable_mul hj.flux.diff
  have hg : G = (wedge T J + wedge E S) -
      (deriv N * J.1 - E.1 * deriv K) := funext fun s => by
    simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,hf,add_sub_cancel_right]
  rw [skew_eq ht hj',skew_eq he' hs,hg,integral_sub' (h₁.add h₂) (h₃.sub h₄),
    integral_add' h₁ h₂,integral_sub' h₃ h₄,show (∫ s, (deriv N * J.1) s) =
      ∫ s, (E.1 * deriv K) s from boundary he hj,sub_self,sub_zero]
  rfl

end Tangential.CapDrift
