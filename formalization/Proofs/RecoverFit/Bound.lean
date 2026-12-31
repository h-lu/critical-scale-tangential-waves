module
public import Proofs.RecoverFit.Encode

/-! A sup estimate for the bordered equation with forcing measured in the physical mass norm. -/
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

lemma linearized (z : Data d h I n) (hv : Classical g.Ω v) (hn : Neumann g.Ω v)
    (hf : ContinuousOn F g.closed)
    (he : ∀ x ∈ g.Ω, -(h^2)*lap v x + potential d h I δ x*v x - β*psi d h I δ x = F x)
    (ho : ⟪direction d h I δ,embed d v⟫ = 0) :
    ∃ w : Coord g.Ω, readC (Wall.domain d.geo) w = pack g v ∧
      w.2 = β ∧ linear d h I δ w = (embed d F,0) := by
  obtain ⟨w,hw,hs,ht⟩ := encode z hv hn hf he
  exact ⟨w,hw,hs,by rw [linear_read z hw,hs,ht,ho,rhs_identity z hv.1.continuousOn hf]⟩

variable [CompactSpace (↥(closure g.Ω))]

lemma estimate (z : Data d h I n) (hv : Classical g.Ω v) (hn : Neumann g.Ω v)
    (hf : ContinuousOn F g.closed)
    (he : ∀ x ∈ g.Ω, -(h^2)*lap v x + potential d h I δ x*v x - β*psi d h I δ x = F x)
    (ho : ⟪direction d h I δ,embed d v⟫ = 0)
    (hs : (linear d h I δ).IsInvertible ∧ ‖(linear d h I δ).inverse‖ ≤ K) :
    ‖pack g v‖ ≤ ‖readC (Wall.domain d.geo)‖ * (K * ‖embed d F‖) := by
  obtain ⟨w,hw,_,hL⟩ := linearized z hv hn hf he ho
  have ht : (linear d h I δ).inverse (embed d F,0) = w := hs.1.inverse_apply_eq.mpr hL.symm
  have hb := (linear d h I δ).inverse.le_opNorm (embed d F,0)
  rw [ht,Prod.norm_def (embed d F, (0:ℝ)),norm_zero,max_eq_left (norm_nonneg _)] at hb
  rw [← hw]
  exact ((readC (Wall.domain d.geo)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _))) (norm_nonneg _))

lemma product_bound (d : Built g c A I₀) (hv : ContinuousOn v g.closed)
    (hg : ContinuousOn G g.closed) :
    ‖embed d (v*G)‖ ≤ ‖pack g v‖ * ‖embed d G‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ae_restrict_mem d.geo.isOpen.measurableSet,embed_ae d (hv.mul hg),
    embed_ae d hg] with x hx he ht
  rw [he,ht,Pi.mul_apply,norm_mul]
  have ha := ContinuousMap.norm_coe_le_norm (pack g v) ⟨x,subset_closure hx⟩
  rw [pack_at hv] at ha
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

lemma unique (z : Data d h I n) (hv : Classical g.Ω v) (hn : Neumann g.Ω v)
    (hg : ContinuousOn G g.closed)
    (he : ∀ x ∈ g.Ω, -(h^2)*lap v x + potential d h I δ x*v x - β*psi d h I δ x = (v*G) x)
    (ho : ⟪direction d h I δ,embed d v⟫ = 0)
    (hs : (linear d h I δ).IsInvertible ∧ ‖(linear d h I δ).inverse‖ ≤ K)
    (ht : ‖readC (Wall.domain d.geo)‖ * K * ‖embed d G‖ < 1) : g.equal v 0 ∧ β = 0 := by
  have hc := hv.1.continuousOn
  have hb := estimate z hv hn (hc.mul hg) he ho hs
  have hK := (norm_nonneg _).trans hs.2
  have hp := hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (product_bound d hc hg) hK) (norm_nonneg (readC (Wall.domain d.geo))))
  have hu : pack g v = 0 := by
    by_contra hx
    linarith only [hp,mul_lt_mul_of_pos_right ht (norm_pos_iff.mpr hx)]
  constructor
  · intro x hx
    exact (pack_at hc (⟨x,hx⟩ : ↥(closure g.Ω))).symm.trans
      (DFunLike.congr_fun hu ⟨x,hx⟩)
  have h₀ := product_bound d hc hg
  rw [hu,norm_zero,zero_mul] at h₀
  obtain ⟨w,_,hβ,hw⟩ := linearized z hv hn (hc.mul hg) he ho
  rw [norm_le_zero_iff.mp h₀] at hw
  have hw' : w = 0 := hs.1.injective (hw.trans (map_zero _).symm)
  rw [← hβ,hw']
  rfl

end Tangential.RecoverFit
