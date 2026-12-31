module
public import Proofs.SelectCell.Integrals

/-! The same continuous normalized stress selects all further moving-center limits, including both endpoint cells. -/
@[expose] public noncomputable section
namespace Tangential.SelectCell
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

def level (g : Geometry) (S : Line) : Line := fun y => S y / scale g y^5

lemma classify (d : Built g c A I₀) (hw : Matched (c.U W)) (he : c.stress W 0 = a) :
    (a ∈ Ioo 0 c.HStar → Translate W (c.WH a)) ∧
    (a = c.HStar → W = liftLine c.w₀) ∧ (a = 0 → W = 0 ∨ Translate W c.Q) := by
  have h := d.act
  have hs := h.lines.hStar_pos
  rcases Deformation.matched_cases h.planar hw with rfl|rfl|⟨z,rfl⟩|⟨T,hT,z,rfl⟩
  · have ha : 0 = a := by simpa [Cells.stress] using he
    exact ⟨fun hi => False.elim (hi.1.ne ha),fun hz => False.elim (hs.ne (ha.trans hz)),
      fun _ => Or.inl rfl⟩
  · change c.HStar = a at he
    exact ⟨fun hi => False.elim (hi.2.ne he.symm),fun _ => rfl,
      fun hz => False.elim (hs.ne' (he.trans hz))⟩
  · have hq := ((h.planar.pulse.2.1 _).mpr rfl).1
    rw [h.lines.stress_shift hq.1,h.lines.pulse_stress _ hq] at he
    exact ⟨fun hi => False.elim (hi.1.ne he),fun hz => False.elim (hs.ne (he.trans hz)),
      fun _ => Or.inr ⟨z,rfl⟩⟩
  rw [h.lines.stress_shift (h.planar.wave hT).1] at he
  change c.lengthStress T = a at he
  subst a
  have hi := h.lengthStress_mem hT
  exact ⟨fun _ => ⟨z,by rw [Cells.WH,h.right hT]⟩,fun he => False.elim (hi.2.ne he),
    fun he => False.elim (hi.1.ne' he)⟩

namespace Chosen
variable (w : Chosen d B L U S)
include w

lemma normalized : Continuous (level g S) :=
  w.cont.div (d.geo.third_cont.pow 5) fun y => pow_ne_zero 5 (scale_pos d.geo y).ne'

lemma repeats : Function.Periodic (level g S) g.ell :=
  fun y => by rw [level,w.periodic y,scale_period d.geo y]; rfl

lemma identify (hy : Tendsto Y atTop (𝓝 y)) (hw : LocalSmooth (TubeLimit.seen g A L Y U) W) :
    c.stress W 0 = level g S y := by
  have z : Zoom d B L U Y y W := ⟨w.loc,w.pos,w.seq,hy,hw⟩
  rw [level,eq_div_iff (pow_ne_zero 5 (scale_pos d.geo y).ne'),mul_comm]
  exact tendsto_nhds_unique z.read_limit (w.moving 0 hy)

lemma range (y : ℝ) : level g S y ∈ Icc 0 c.HStar := by
  obtain ⟨φ,hφ,W,hW,hm⟩ := TubeLimit.extract d.geo d.upper w.pos w.seq
    (tendsto_const_nhds (x:=y))
  have he := identify (w.subseq hφ) (tendsto_const_nhds (x:=y)) (W:=W) hW
  rw [← he]
  exact ModeWeight.range d.act.planar hm

lemma stress (hd : ContDiff ℝ 1 (level g S)) : g.StressLimits c A L U (level g S) := by
  refine ⟨hd,repeats w,range w,fun φ hφ y Y hy => ?_⟩
  have s := w.subseq hφ
  obtain ⟨ψ,hψ,W,hW,_⟩ := TubeLimit.extract d.geo d.upper w.pos s.seq hy
  refine ⟨⟨ψ,hψ,W,hW⟩,fun V hv => ?_⟩
  have hm := TubeLimit.matched d.geo d.upper w.pos s.seq hy (W:=V) hv
  have he := identify s hy (W:=V) hv
  exact ⟨fun z => (conserved d.act.lines hm z).trans he,classify d hm he⟩

end Chosen

end Tangential.SelectCell
