module
public import Proofs.SectionSample.Family

/-! Agreement of samples on overlaps at bounded scaled distance from a converging center. -/
@[expose] public noncomputable section
namespace Tangential.SectionSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation SectionJets SmoothLimit

open TubeLimit
variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a d : Steps}
  {u : Solutions} {N : ℕ → ℕ} {W R : Field} {y z : ℝ}

def Tracks (F : ℕ → ℝ → Field) (h a : Steps) (r : Field) :=
  ∀ p : Pt, ∀ d : Steps, (∃ B : ℝ, ∀ᶠ n in atTop, |d n| ≤ B) →
    Tendsto (fun n => F n (a n+h n*d n) (p.1,p.2-d n)) atTop (𝓝 (r p))

lemma tracking_limit (hc : c.Planar) (hg : g.Admissible) (hn : Tendsto N atTop atTop)
    (hh : Tendsto h atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 y))
    (hv : LocalSmooth (seen g A h a u) W) (hp : Pick c W R)
    (p : Pt) (hd : Tendsto d atTop (𝓝 z)) :
    Tendsto (fun n => sample hc g A (N n) (h n) (u n) (a n+h n*d n) (p.1,p.2-d n))
      atTop (𝓝 (zoom (scale g y) R p)) := by
  have hb := moved hh ha hd
  have ht : Tendsto (fun n => scale g ((a+h*d) n)) atTop (𝓝 (scale g y)) :=
    (hg.third_cont.tendsto y).comp hb
  have hm := selected hc hn (translated hg hh ha hd (across hv))
    (hp.shift hc.1 (scale g y*z))
  have hx := (ht.mul_const p.1).prodMk_nhds (ht.mul (tendsto_const_nhds (x:=p.2) |>.sub hd))
  have hl := ht.sqrt.mul (follows hm _ _ hx)
  have he : scale g y*(p.2-z)+scale g y*z = scale g y*p.2 := by ring
  simp only [shift,he] at hl
  exact hl

theorem tracking (hc : c.Planar) (hg : g.Admissible) (hn : Tendsto N atTop atTop)
    (hh : Tendsto (h ∘ N) atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 y))
    (hv : LocalSmooth (seen g A (h ∘ N) a (u ∘ N)) W) (hp : Pick c W R) :
    Tracks (samples hc g A h u ∘ N) (h ∘ N) a (zoom (scale g y) R) := by
  rintro p d ⟨B,hB⟩
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  have hm : ∀ᶠ n in atTop, (d ∘ σ) n ∈ Icc (-B) B :=
    (hσ.eventually hB).mono fun _ hn => abs_le.mp hn
  obtain ⟨z,_,b,hs,hd⟩ := isCompact_Icc.tendsto_subseq' hm.frequently
  have ht := hσ.comp hs.tendsto_atTop
  exact ⟨b,tracking_limit (g:=g) (A:=A) (u:=u ∘ N ∘ σ ∘ b) hc hg (hn.comp ht)
    (hh.comp ht) (ha.comp ht) (subseq hv ht) hp p hd⟩

end Tangential.SectionSample
