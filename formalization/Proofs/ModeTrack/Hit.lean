module
public import Proofs.ModeTrack.Tests

/-! The mark is read at a bounded moving coordinate with nonvanishing and oriented limiting data. -/
@[expose] public noncomputable section
namespace Tangential.ModeTrack
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModePeak ModeWindow ModeWeight ModeCompact ModeScale ModeIntegral
open Reflection ModeAxis ModeLocate

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a ρ y s t L B η : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {T : ℕ → Line} {σ : Line}
  {H M Y Z E J D : Steps} {Q : ℕ → Pt} {N : ℕ → ℕ} {U V F G R₀ : Solutions}
  {doubles : ℕ → Double} {f W R : Field} {p : Pt}

def Hit (P : Wall.Layer.Patch g) (c : Cells) (H E M : Steps) (F R₀ : Solutions) :=
  ∃ N : ℕ → ℕ, StrictMono N ∧ ∃ ρ y Y Z D η t f R,
    Observation P c ρ y (H ∘ N) Y Z (E ∘ N) (F ∘ N) (R₀ ∘ N) η f R ∧
    Tendsto D atTop (𝓝 t) ∧ ∀ n, atLine ρ (H (N n)) (Y n) (D n) = M (N n)

lemma hit_subseq (hn : StrictMono N)
    (h : Hit P c (H ∘ N) (E ∘ N) (M ∘ N) (F ∘ N) (R₀ ∘ N)) : Hit P c H E M F R₀ := by
  obtain ⟨i,hi,r,y,Y,Z,D,η,t,f,R,h,hD,hM⟩ := h
  exact ⟨N ∘ i,hn.comp hi,r,y,Y,Z,D,η,t,f,R,h,hD,hM⟩

namespace Run
variable (e : Run g c A B H U R₀ F J E M doubles b σ T Q)
include e

variable (d : TubeLimit.Center g H (base Q) y) (hs : Tendsto (fun n => (Q n).2) atTop (𝓝 s))
  (hη : η ∈ Icc (0:ℝ) 1) (he : Tendsto E atTop (𝓝 η))
  (hw : LocalSmooth (TubeLimit.seen g A H (base Q) U) W)
  (hf : First (ModeWindow.normalized P H F Q) f)

include d hs hη he hw hf in
lemma hit : Hit P c H E M F R₀ := by
  let ρ := g.b c y
  have hp : 0 < ρ := ModeAxis.positive e.geo e.planar.1 y
  obtain ⟨hm,R,hr,ht⟩ := e.tests d hw
  have k := e.frozen d hs hη he hf hm hr hp ht
  have hσ := e.weights.rate
  have l : ModeLocate.Window P H F (fields g H U J) b T M Q ρ (σ (c.stress W 0)) f :=
    ⟨e.peaks,d.pos,d.small,hp,k.rate_pos hσ,hf,e.weights.increment d hw hm⟩
  obtain ⟨hg,t,N,hN,hD⟩ := locate l k hσ
  have ha := ambient P d.small hp e.peaks.samples (e.first hf ρ)
  have obs : Observation P c ρ y H (base Q) (inverse g H F Q) E F R₀ η (dilate f ρ⁻¹) R :=
    ⟨e.planar.1,d,hp,rfl,fun n => (e.peaks.samples n).nz,he,e.setup,
      fun n => (e.modes n).smooth,ht.axis,ha,hr.2.1,hg.1,hg.2.2⟩
  refine ⟨N,hN,_,_,_,_,_,_,_,_,_,obs.subseq hN,hD,fun n => ?_⟩
  simp only [atLine,displacement,Function.comp_apply,inv_mul_cancel_left₀ hp.ne',
    mul_div_cancel₀ _ (d.pos _).ne',add_sub_cancel]

include d hs hη he hw in
lemma compact (P : Wall.Layer.Patch g) : Hit P c H E M F R₀ := by
  obtain ⟨N,hN,f,hf,_⟩ := ModeWindow.compact P d e.peaks.samples
  have ht := hN.tendsto_atTop
  exact hit_subseq hN ((e.subseq hN).hit (center_subseq d hN) (hs.comp ht) hη (he.comp ht)
    (SmoothLimit.subseq hw ht) hf)

theorem extract (P : Wall.Layer.Patch g) : Hit P c H E M F R₀ := by
  obtain ⟨i,hi,y,s,η,hη,hy,hs,he⟩ := e.locations
  have k := e.subseq hi
  obtain ⟨j,hj,W,hw,_⟩ := TubeLimit.extract k.geo k.upper k.size k.sequence hy
  have ht := hj.tendsto_atTop
  exact hit_subseq hi (hit_subseq hj ((k.subseq hj).compact (center_subseq (k.center hy) hj)
    (hs.comp ht) hη (he.comp ht) hw P))

end Run

end Tangential.ModeTrack
