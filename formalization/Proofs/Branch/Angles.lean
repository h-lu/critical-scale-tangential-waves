module
public import Proofs.Branch.Parameter
public import Proofs.Graph.Angles

/-! Physical and angular representatives in the fixed critical frame. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin MeasureTheory
variable {c : Cells} {k : ℝ} {f g : Field}

lemma pair_stretch {T L r : ℝ} (hf : L2Cell (some T) f) (hg : L2Cell (some T) g)
    (hr : 0 < r) (he : r*L = T) :
    pair (some L) (stretch r f) (stretch r g) = r⁻¹*pair (some T) f g := by
  have hm : Integrable (fun p => f p*g p)
      ((volume.restrict (region (some L))).map (stretchPt r)) := by
    rw [map_stretch hr he]
    exact (hf.integrable_mul hg).smul_measure ENNReal.ofReal_ne_top
  have hh := integral_map (measurable_stretch r).aemeasurable hm.aestronglyMeasurable
  rw [map_stretch hr he,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at hh
  exact hh.symm

namespace Cells.Lines
variable (hc : c.Lines)
include hc
omit hc in
lemma critical_rescale (c : Cells) : c.kStar⁻¹*tau = c.LStar := by rw [LStar]; ring
lemma critical_period : c.kStar*c.LStar = tau := by
  rw [LStar,mul_div_cancel₀ _ hc.kStar_pos.ne']
lemma ratio_period (hk : 0 < k) : k/c.kStar*(tau/k) = c.LStar := by
  rw [LStar]
  field_simp [hc.kStar_pos.ne']
lemma first_stretch :
    c.normalizer • stretch c.kStar⁻¹ (c.harmonic 1) = tensor c.φ Real.cos := by
  have hn := hc.normalizer_pos
  ext p
  simp only [Pi.smul_apply,smul_eq_mul,stretch_apply,harmonic,tensor,Angle.q,
    Angle.raw,ite_eq_left (by decide : (0:ℤ) ≤ 1),Angle.c,hc.freq_one,
    mul_inv_cancel_left₀ hc.kStar_pos.ne',show Angle.scale c.LStar 1 = c.normalizer from rfl]
  field_simp
end Cells.Lines

namespace Galerkin.Frame
variable (b : Frame c c.LStar)

def angles : H c.LStar →ₗ[ℝ] Field where
  toFun x := stretch c.kStar⁻¹ (b.B x)
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl

lemma angles_eq (x : H c.LStar) : b.angles x = stretch c.kStar⁻¹ (b.B x) := rfl
lemma B_angles (x : H c.LStar) : stretch c.kStar (b.angles x) = (b.B x : Field) :=
  stretch_back b.lines.kStar_pos _
lemma angles_inj : Function.Injective b.angles := by
  intro x y he
  exact b.B_injective (by dsimp only; rw [← b.B_angles,← b.B_angles,he])
lemma angles_line : b.angles b.linePoint = liftLine c.w₀ := by
  rw [angles_eq,b.linePoint_B]; rfl

lemma angles_physical (k : ℝ) (x : H c.LStar) :
    stretch k (b.angles x) = stretch (k/c.kStar) (b.B x) := by
  rw [angles_eq,stretch_comp,div_eq_mul_inv,mul_comm]

lemma angles_half (x : H c.LStar) :
    b.angles (b.act (.rotate (c.LStar/2)) x) = shift (b.angles x) Real.pi := by
  rw [angles_eq,b.act_B,angles_eq]
  change stretch _ (shift _ _) = _
  have he : c.LStar/2 = c.kStar⁻¹*Real.pi := by rw [← (Cells.Lines.critical_rescale c),tau]; ring
  ext p
  simp only [stretch_apply,shift,he,mul_add]
  rfl

lemma angles_even (x : H c.LStar) :
    EvenZ (b.angles x) ↔ b.act .reverse x = x := by
  have hh : b.angles (b.act .reverse x) = stretch (-1) (b.angles x) := by
    rw [angles_eq,b.act_B,angles_eq]
    change stretch _ (stretch (-1) _) = _
    rw [stretch_comp,stretch_comp,mul_comm]
  rw [← b.angles_inj.eq_iff,hh]
  constructor
  · intro h
    ext p
    simpa [stretch_apply] using h p.1 p.2
  intro h s t
  simpa [stretch_apply] using congrFun h (s,t)

lemma angles_core (x : H c.LStar) :
    Core tau (b.angles x) ↔ Core c.LStar (b.B x) := by
  rw [angles_eq]
  exact ⟨fun h => h.unstretch (inv_pos.mpr b.lines.kStar_pos) (Cells.Lines.critical_rescale c),
    fun h => h.stretch (Cells.Lines.critical_rescale c)⟩

lemma angles_eqn (hk : 0 < k) (x : H c.LStar) :
    AnglePDE c.upper (b.angles x) k ↔ b.equationMap (k/c.kStar) x = 0 := by
  rw [angle_iff b.lines hk,b.equation_iff (div_pos hk b.lines.kStar_pos)
    (b.lines.ratio_period hk),b.angles_physical,b.angles_core]

lemma angles_rep (hf : AnglePDE c.upper f k) (hk : 0 < k) : ∃ x, b.angles x = f := by
  let y : D c.LStar := ⟨_,(hf.core b.lines hk).stretch b.lines.critical_period⟩
  exact ⟨b.input y,by rw [angles_eq,b.B_val]; exact stretch_inv b.lines.kStar_pos f⟩

lemma angle_amplitude (x : H c.LStar) :
    c.amplitude (b.angles (b.linePoint+x)) = b.phaseCoeff 1 x / c.normalizer := by
  have ht := tau_pos
  have hn := b.lines.normalizer_pos
  have he : c.amplitude (b.angles (b.linePoint+x)) =
      2*pair (some tau) (b.angles x) (tensor c.φ Real.cos)/tau := by
    rw [map_add,b.angles_line]
    unfold Cells.amplitude pair
    simp only [region,tensor,Pi.add_apply,liftLine,add_sub_cancel_left,mul_assoc]
  rw [he,← b.lines.first_stretch,angles_eq,pair_smul_right,
    pair_stretch (b.B_l2 x) (b.lines.harmonic_core 1).l2 (inv_pos.mpr b.lines.kStar_pos)
      (Cells.Lines.critical_rescale c),← b.phaseCoeff_pair,inv_inv]
  field_simp
  rw [b.lines.normalizer_sq]
  linarith only [congrArg (· * b.phaseCoeff 1 x) b.lines.critical_period]

end Galerkin.Frame
end Tangential
