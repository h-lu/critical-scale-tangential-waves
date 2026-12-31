module
public import Proofs.WaveParam.Operator

/-! A common periodic solution of the nonlinear system in fixed resolvent coordinates. -/
@[expose] public noncomputable section
namespace Tangential.WaveParam
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath WaveTrial WaveResidual WaveOps WaveGerm

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {f u : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

def answer (d : Built g c A I₀) (h I δ : ℝ) : Coord g.Ω :=
  WaveGerm.choose (linear d h I δ) (quadratic d) (rhs d h I δ)

def Solved (d : Built g c A I₀) (h I : ℝ) :=
  ContDiff ℝ ∞ (answer d h I) ∧ ∀ δ,
    let v := answer d h I δ
    linear d h I δ v = rhs d h I δ + quadratic d v v

lemma result (d : Built g c A I₀) (hP : 0 < P) :
    (run d P).Jets true (fun p => answer d p.1 p.2) ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → Solved d h I := by
  obtain ⟨hr,he⟩ := WaveGerm.result (quadratic d) (linear_jets d hP) (rhs_jets d P)
    (along.mpr ((WaveOps.uniform d hP).mono fun h hu I n z hi t => (hu I n z hi t).1))
    (inverse_rate d hP)
  refine ⟨hr,?_⟩
  filter_upwards [along.mp hr.reg,along.mp he] with h hc hb I n z hi
  exact ⟨hc I n z hi,hb I n z hi⟩

theorem flat_answer (d : Built g c A I₀) (hP : 0 < P) (i : ℕ) :
    Flat fun e h => ∀ I n, Circuit d h 1 I n → h^P ≤ I →
      ∀ δ, ‖iteratedDeriv i (answer d h I) δ‖ ≤ e := by
  intro m _
  obtain ⟨C,hC,hb⟩ := Regime.Rate.tiny_iff.mp ((result d hP).1.bound i) m
  exact ⟨C,hC,Wall.small_iff.mpr (along.mp hb)⟩

lemma phase_period (z : Circuit d h 1 I n) (hi : 0 < I) :
    Function.Periodic (psi d h I) tau := by
  intro δ
  ext x
  have hp : HasDerivAt (fun t => trial d h I (t+tau) x) (√(2*I)*psi d h I (δ+tau) x) δ := by
    have he := (phase_derivative z (δ+tau) x).comp δ ((hasDerivAt_id' δ).add_const tau)
    rwa [mul_one] at he
  have ht : (fun t => trial d h I (t+tau) x) = (fun t => trial d h I t x) :=
    funext fun t => congrFun (WaveTrial.periodic d h I t) x
  rw [ht] at hp
  exact mul_left_cancel₀ (sqrt_pos.mpr (by positivity : 0 < 2*I)).ne'
    (hp.unique (phase_derivative z δ x))

lemma periodic (z : Circuit d h 1 I n) (hi : 0 < I) : Function.Periodic (answer d h I) tau := by
  intro δ
  simp only [answer,WaveOps.linear,rhs,direction,potential,state,defect,
    WaveTrial.periodic d h I δ,phase_period z hi δ]

def correction (d : Built g c A I₀) (h I δ : ℝ) :=
  Wall.extend (readC (Wall.domain d.geo) (answer d h I δ))
def coefficient (d : Built g c A I₀) (h I δ : ℝ) := (answer d h I δ).2
def corrected (d : Built g c A I₀) (h I δ : ℝ) := trial d h I δ + correction d h I δ

def waves (d : Built g c A I₀) : Waves :=
  family d (fun h _ I δ => corrected d h I δ)

lemma corrected_period (z : Circuit d h 1 I n) (hi : 0 < I) :
    Function.Periodic (corrected d h I) tau := by
  intro δ
  rw [corrected,corrected,WaveTrial.periodic d h I δ,correction,correction,periodic z hi δ]

end Tangential.WaveParam
