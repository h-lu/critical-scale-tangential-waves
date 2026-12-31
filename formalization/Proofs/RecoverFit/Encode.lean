module
public import Proofs.RecoverFit.Minimum

/-! Encoding an arbitrary classical Neumann difference in the same bordered operator used for construction. -/
@[expose] public noncomputable section
namespace Tangential.RecoverFit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CylPath WaveTrial WaveParam Wall WaveOps WaveEquation RecoverOrbit 

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {B C D K L M R e ε η I₁ I₂ α β μ q m : ℝ} {f u v F G : Field}
  {U V W X Y Z₁ : H g.Ω} {w : Coord g.Ω} {i j : ℕ} {b₀ : Waves}

def rhsField (d : Built g c A I₀) (h I δ β : ℝ) (v F : Field) : Field := fun x =>
  (F x + β*psi d h I δ x - potential d h I δ x*v x)/h^2 + v x

lemma rhs_cont (z : Data d h I n) (hv : ContinuousOn v g.closed) (hf : ContinuousOn F g.closed)
    (δ β : ℝ) : ContinuousOn (rhsField d h I δ β v F) g.closed :=
  (((hf.add (continuousOn_const.mul (phase_test z.toCircuit δ).1.continuous.continuousOn)).sub
      ((z.potential_reg δ).continuousOn.mul hv)).div_const _).add hv

lemma encode (z : Data d h I n) (hv : Classical g.Ω v) (hn : Neumann g.Ω v)
    (hf : ContinuousOn F g.closed)
    (he : ∀ x ∈ g.Ω, -(h^2)*lap v x + potential d h I δ x*v x - β*psi d h I δ x = F x) :
    ∃ w : Coord g.Ω, readC (Wall.domain d.geo) w = pack g v ∧ w.2 = β ∧
      w.1 = embed d (rhsField d h I δ β v F) := by
  let G := rhsField d h I δ β v F
  have hc := rhs_cont z hv.1.continuousOn hf δ β
  have hp := z.pos
  have hs : ∀ x ∈ g.Ω, -lap v x + v x = G x := by
    intro x hx
    unfold G
    rw [rhsField,← he x hx]
    field_simp
    ring
  refine ⟨(embed d G,β),?_,rfl,rfl⟩
  change (Wall.domain d.geo).reader ((Wall.domain d.geo).includeMass (pack g G)) = _
  rw [pack_eq hc,pack_eq hv.1.continuousOn]
  exact (Wall.domain d.geo).reader_classical hv hn hc hs

lemma encoded_mass (d : Built g c A I₀)
    (hw : readC (Wall.domain d.geo) w = pack g v) :
    massOf g.Ω w = embed d v := by
  rw [← inc_read (Wall.domain d.geo),hw,embed]

lemma linear_read (_z : Data d h I n)
    (hw : readC (Wall.domain d.geo) w = pack g v) :
    linear d h I δ w =
    (h^2 • (w.1 - embed d v) + includeC (Wall.domain d.geo) (pack g (potential d h I δ) * pack g v) -
      w.2 • direction d h I δ, ⟪direction d h I δ,embed d v⟫) := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  rw [linear,border_apply,hw,encoded_mass d hw]

lemma rhs_identity (z : Data d h I n) (hv : ContinuousOn v g.closed)
    (hf : ContinuousOn F g.closed) (δ β : ℝ) :
    h^2 • (embed d (rhsField d h I δ β v F) - embed d v) +
      includeC (Wall.domain d.geo) (pack g (potential d h I δ) * pack g v) -
      β • direction d h I δ = embed d F := by
  let D := Wall.domain d.geo
  have hr := rhs_cont z hv hf δ β
  have hu := (Lp.coeFn_sub ..).trans ((embed_ae d hr).sub (embed_ae d hv))
  have hc := (Lp.coeFn_smul (h^2) _).trans (hu.const_smul _)
  have ht := (Lp.coeFn_smul β _).trans ((direction_ae z.toCircuit δ).const_smul _)
  apply Lp.ext
  apply (Lp.coeFn_sub ..).trans
  apply (((Lp.coeFn_add ..).trans (hc.add (product D _ _))).sub ht).trans
  apply EventuallyEq.trans _ (embed_ae d hf).symm
  filter_upwards [ae_restrict_mem d.geo.isOpen.measurableSet] with x hx
  have hs := subset_closure hx
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    extend_apply _ hs,pack_at hv,pack_at (z.potential_reg δ).continuousOn,rhsField]
  have hh := z.pos
  field_simp
  ring

end Tangential.RecoverFit
