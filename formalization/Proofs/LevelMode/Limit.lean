module
public import Proofs.LevelMode.Flux

/-! Zero projection in the limiting equation turns the source into a scalar multiple of the axis. -/
@[expose] public noncomputable section
namespace Tangential.LevelMode
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelAxis
open TubeWeak TubeSource ModeDecay ModePeak
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a B K d C L : ℝ} {R f u : Field} {v : Jet}
  {A : ℝ → Field} {H E : Steps} {U F R₀ : Solutions}

open ModeAxis ModeCompact ModeScale ModeWindow ModeIntegral Wall.Blowup
variable {r V W φ G₀ : Field} {ρ y s : ℝ} {Y Z : Steps} {Q : ℕ → Pt} {G : Solutions}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds 1} {N : ℕ → ℕ}

structure Frozen (c : Cells) (W R f : Field) (k : ℝ) (q : Line) : Prop where
  planar : c.Planar
  matched : Matched (c.U W)
  direction : Direction c W R
  nz : f ≠ 0
  member : ∃ a > 0, ModeWeak.Member a f
  decay : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ p, |f p| ≤ C*exp (-a*|p.1|)
  perp : ∀ t, proj R f t = 0
  sign : 0 ≤ k
  cont : Continuous q
  eq : ∀ φ : Field, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ p, ((Deformation.potential c W p + k) * f p - q p.2 * R p) * φ p) =
      -(∫ p, dx f p * dx φ p) - (∫ p, dy f p * dy φ p)

lemma no_projection {V : Field} (m : ClassicalMode g h R V 0 (v,-v) f) :
    g.projected h R f = 0 := by
  have b := m.setup
  have he := (TubeSource.projected_ae b m.val (TubeLap.base b)).trans
    (vanishes b (v:=v) m.domain)
  have ha := TubeSource.projected_smooth b (TubeLap.base b) (m.smooth.mono subset_closure)
  exact (ha.continuous.ae_eq_iff_eq volume continuous_zero).mp he

variable (P : Wall.Layer.Patch g) (d₀ : TubeLimit.Center g H Y y)
  (hρ : 0 < ρ) (z : ∀ n, ModeChart.Sample g (H n) (G n) (F n) b (Y n) (Z n))
  {D : ℕ → Jet}
  (m : ∀ n, ClassicalMode g (H n) (R₀ n) (G n) 0 (D n,-D n) (F n))
  (t₀ : Tests g ρ H Y G R₀ V R)
  (hf : First (waves P ρ H Y Z F) f)

include d₀ hρ z m t₀ hf

lemma perpendicular : ∀ t, proj R f t = 0 := by
  intro t
  have hm := t₀.axis.weight d₀ hρ (fun n => (m n).setup)
  have ha := ambient P d₀.small hρ z hf
  have he := hm.read ha.toBackground (tendsto_const_nhds (x:=t))
  apply tendsto_nhds_unique he
  refine tendsto_const_nhds.congr fun n => ?_
  change 0 = scalar g ρ (H n) (Y n) (axes ρ H Y R₀ n) (waves P ρ H Y Z F n) t
  simp only [waves,axes,scalar_axis P (m n).setup hρ,no_projection (m n),Pi.zero_apply,mul_zero]

lemma scalar_force : ∃ q : Line, Continuous q ∧ ∀ p, term V R f p = q p.2 * R p := by
  have ha := ambient P d₀.small hρ z hf
  have ho : proj R f = 0 := funext (perpendicular P d₀ hρ z m t₀ hf)
  have hd (t) : ModeIntegral.slope R f t = 0 := by
    rw [← (t₀.axis.hasDeriv d₀.small ha t).deriv,ho]
    simp
  have hs : Continuous (ModeIntegral.slope ((-2:ℝ) • dy R) f) :=
    (t₀.velocity.continuous d₀.small ha.tangent).add
      (t₀.velocity.tangent.continuous d₀.small ha.toBackground)
  refine ⟨fun t => -ModeIntegral.slope ((-2:ℝ) • dy R) f t +
    proj (MovingTest.op V R) f t,hs.neg.add (t₀.action.continuous d₀.small ha.toBackground),
    fun p => ?_⟩
  simp only [term,ModeAxis.source,ho,hd,Pi.zero_apply,mul_zero,zero_mul,zero_add,zero_sub,sub_neg_eq_add]

end Tangential.LevelMode
