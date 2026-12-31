module
public import Proofs.Orbits.Integral

/-! The local periodic orbits have Gaussian observations strictly on
both sides of the line value. Their periods stay bounded. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin Filter Set MeasureTheory
open scoped Topology
variable {c : Cells}

namespace Galerkin.Frame
variable (b : Frame c c.LStar)

def readAt (z : ℝ) := (b.lines.sample z).comp b.B

lemma read_eq (z : ℝ) (x : H c.LStar) : b.readAt z x = c.signal (b.B x) z := rfl

lemma read_line (z : ℝ) : b.readAt z b.linePoint = c.lineValue := by
  rw [read_eq,b.linePoint_B,c.signal_line]

lemma read_tone : 0 < b.readAt 0 (b.tone 1) := by
  rw [read_eq]
  apply b.lines.signal_pos (b.B _).continuous ⟨_,Cells.Lines.supBound _⟩
  intro s
  rw [b.tone_B]
  simp only [Cells.harmonic,tensor,Angle.q,Angle.raw,ite_eq_left (by decide : (0:ℤ) ≤ 1),
    Angle.c,mul_zero,Real.cos_zero]
  exact mul_pos (b.lines.phi_pos _) (div_pos one_pos b.lines.normalizer_pos)

lemma read_half : b.readAt (c.LStar/2) (b.tone 1) < 0 := by
  have he : b.readAt 0 (b.act (.rotate (c.LStar/2)) (b.tone 1)) =
      b.readAt (c.LStar/2) (b.tone 1) := by
    rw [read_eq,b.act_B,read_eq]
    change c.signal (shift _ (c.LStar/2)) 0 = _
    rw [b.lines.signal_shift,zero_add]; rfl
  rw [← he,b.parity_half.cos,neg_one_smul,map_neg,neg_lt_zero]
  exact b.read_tone

variable {b} {g : ℝ → H c.LStar} {ε : ℝ} (hg : b.Branch g)
include hg

lemma Branch.straddle : ∀ᶠ a in 𝓝 (0:ℝ), 0 < a →
    b.readAt (c.LStar/2) (b.signedPoint g a) < c.lineValue ∧
      c.lineValue < b.readAt 0 (b.signedPoint g a) := by
  have ht := hg.analytic.continuousAt.tendsto.comp (normalized_limit c)
  rw [hg.value] at ht
  filter_upwards [((b.readAt _).continuous.continuousAt.tendsto.comp ht).eventually
    (gt_mem_nhds b.read_half),((b.readAt _).continuous.continuousAt.tendsto.comp ht).eventually
      (lt_mem_nhds b.read_tone)] with a ha hb hp
  rw [signedPoint,wavePoint,map_add,map_add,b.read_line,b.read_line,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,add_lt_iff_neg_left,lt_add_iff_pos_right]
  have hn := mul_pos b.lines.normalizer_pos hp
  exact ⟨mul_neg_of_pos_of_neg hn ha,mul_pos hn hb⟩

lemma Branch.signal_close (he : 0 < ε) : ∀ᶠ a in 𝓝 (0:ℝ), ∀ z,
    |b.readAt z (b.signedPoint g a)-c.lineValue| < ε := by
  let C := ∫ s, |c.weight s|
  have ht := ((b.B.continuous.tendsto _).comp hg.point_limit).sub
    (tendsto_const_nhds (x:=b.B b.linePoint))
  rw [sub_self] at ht
  filter_upwards [(ht.norm.const_mul C).eventually (gt_mem_nhds
    (by rwa [norm_zero,mul_zero]))] with a ha z
  rw [← b.read_line z,← map_sub,read_eq]
  apply (b.lines.signal_bound _ (Cells.Lines.supBound _) z).trans_lt
  rw [map_sub]
  exact ha

end Galerkin.Frame

theorem Cells.Lines.small_orbit (hc : c.Lines) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : ℝ) (W : Field), 0 < T ∧ T < 2*c.LStar ∧ Wave c.upper W T ∧
      c.signal W (T/2) < c.lineValue ∧ c.lineValue < c.signal W 0 ∧
      ∀ z, |c.signal W z - c.lineValue| < ε := by
  obtain ⟨b⟩ := frame hc hc.LStar_pos
  obtain ⟨g,hg⟩ := b.branch_exists
  obtain ⟨p,q,hp,hq,h0,h1⟩ := hc.cubic_bound
  obtain ⟨d,hd⟩ := hg.law hp hq (h0.trans_le h1)
  obtain ⟨β,hb⟩ := hd.parameter
  have hlt : ∀ᶠ k in 𝓝 c.kStar, c.kStar/2 < k :=
    lt_mem_nhds (half_lt_self hc.kStar_pos)
  obtain ⟨k,hs,hw,hl,ht,he⟩ := ((hg.family_solutions hd hb).and
    ((hg.physical_family hd hc.rank_bounds hb).and
      ((hlt.and (hb.sqrt_tendsto.eventually (hg.straddle.and (hg.signal_close hε)))).filter_mono
        nhdsWithin_le_nhds))).exists
  let a := Real.sqrt (β k)
  let T := tau/k
  let W := stretch k (b.family g β k)
  have hr : k/c.kStar*T = c.LStar := hc.ratio_period hs.1
  have hm (z : ℝ) : c.signal W z = b.readAt (k/c.kStar*z) (b.signedPoint g a) := by
    unfold W Frame.family Frame.profile
    rw [b.angles_physical,hc.sample_stretch]
    rfl
  refine ⟨T,W,hw.1.2.1,?_,hw.1,?_,?_,fun z => by rw [hm]; exact he _⟩
  · rw [← hr]
    have hh : (1:ℝ) < 2*(k/c.kStar) := by
      rw [← mul_div_assoc,lt_div_iff₀ hc.kStar_pos]
      linarith only [hl]
    simpa only [one_mul,mul_assoc] using mul_lt_mul_of_pos_right hh hw.1.2.1
  · rw [hm,← mul_div_assoc,hr]
    exact (ht hs.2.1).1
  rw [hm,mul_zero]
  exact (ht hs.2.1).2

end Tangential
