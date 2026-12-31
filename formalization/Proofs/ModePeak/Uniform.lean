module
public import Proofs.ModePeak.Select

/-! Uniform choice of parameters for arbitrary small eigenvalues, sections, and bounded layers. -/
@[expose] public noncomputable section
namespace Tangential.ModePeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource ReflectLift ModeDecay ModeBounds
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a K y s M L N d : ℝ} {f r R V : Field} {p z : Pt}
  {w : Deformation.Double}

variable {T : Line} {m t : ℝ}

variable {A : ℝ → Field} {B : ℝ} {cell : Cells} {l eig : Steps} {U W F : Solutions}

structure Bounds (L : ℝ) where
  c : ℝ
  C : ℝ
  a : ℝ
  K : ℝ
  B : ℝ
  cpos : 0 < c
  Cpos : 0 < C
  apos : 0 < a
  Kpos : 0 < K
  Bpos : 0 < B
  Lpos : 0 < L

structure Regular (g : Geometry) (h : ℝ) (V f : Field) {L : ℝ} (b : Bounds L) : Prop where
  step : Step g h
  smooth : ContDiffOn ℝ ∞ f g.closed
  walls : Walls g h V b.c b.C
  source : Source g h V f b.a b.K
  peaks : ∀ {T}, Scale T L → ∀ m, ∃ p : Pt, Peak g h f b.a T m p ∧ |p.2| ≤ b.B

theorem uniform (hg : g.Admissible) (hu : g.Upper cell A) (hB : 0 < B)
    (hs : g.SequenceBound A B l U) (hr : g.Sections cell A l U F)
    (he : Tendsto eig atTop (𝓝 0)) (hL : 0 < L) :
    ∃ b : Bounds L, ∀ᶠ n in atTop, ∀ η ∈ Icc (0:ℝ) 1, ∀ w,
      g.reflectedMode (l n) (U n) (F n) η (eig n) w →
      ∃ f, ClassicalMode g (l n) (F n) (TubeWeak.pot g (l n) (U n) (eig n)) η w f ∧
        Regular g (l n) (TubeWeak.pot g (l n) (U n) (eig n)) f b := by
  let V n := TubeWeak.pot g (l n) (U n) (eig n)
  obtain ⟨D,hD,hd⟩ := layer_size hB hu
  obtain ⟨c,C,hc,hC,hw⟩ := bounds hg hD
  have hv : ∀ᶠ n in atTop, Walls g (l n) (V n) c C := by
    filter_upwards [hs.2,hs.1.eventually hd,he.eventually (eventually_abs_sub_lt 0 one_pos)]
      with n hn ht he'
    rw [sub_zero] at he'
    exact hw _ hn.1.1 _ (ht _ hn) _ he'.le
  obtain ⟨a,M,ha,hM,hm⟩ := bundle_eventually hg hs.1 hr hC hv
  obtain ⟨K,hK,hf⟩ := uniform_source hg ha hM
  obtain ⟨N,hN,hp⟩ := select hg hc hC ha hK hL
  refine ⟨⟨c,C,a,K,N,hc,hC,ha,hK,hN,hL⟩,?_⟩
  filter_upwards [hs.1.eventually hp,hs.1.eventually (step hg),hs.2,hr.1,hv,hm]
    with n hq ht hn hR hv' hm' η hη w hw'
  obtain ⟨f,m⟩ := realize hg hn.1 hR hw'
  have he' := hf m hη hm'
  exact ⟨f,m,ht,m.smooth,hv',he',fun {_} u => hq m hw'.2.1 hv' he' u⟩

end Tangential.ModePeak
