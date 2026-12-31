module
public import Proofs.CylVary.Continuous

/-! The moving cylinder pulled back to the fixed arclength circle. -/
@[expose] public noncomputable section
namespace Tangential.CylVary
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear CylTrack

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C B L D e m : ℝ} {η : ℝ → ℝ} {u v M V : Field} {S : Set Pt} {X : ℝ → Pt}


def segment := Icc (0:ℝ) 1
def parameters := segment ×ˢ (univ : Set Pt)
def slow (h : ℝ) (x : Pt) : Pt := (x.1,x.2/h)
def metric (d : Built g c A I₀) (η : ℝ → ℝ) (ρ : ℝ) : Field :=
  met d (η ρ) ρ ∘ slow (η ρ)
def potential (d : Built g c A I₀) (η : ℝ → ℝ) (I δ ρ : ℝ) : Field :=
  pot d (η ρ) ρ I δ ∘ slow (η ρ)
def coordinate (d : Built g c A I₀) (η : ℝ → ℝ) (I δ : ℝ) (p : ℝ × Pt) : WPoint :=
  (p.1,p.2.2,p.2.1,polar I (d.approx.tPath (η p.1) p.1 I p.2.2 + δ))

structure Run (d : Built g c A I₀) (η : ℝ → ℝ) (I : ℝ) (n : ℕ) (a C : ℝ) : Prop where
  cont : ContinuousOn η segment
  circuit : ∀ t ∈ segment, Circuit d (η t) t I n
  upper : ∀ t ∈ segment, Wall.Positive g A (η t) a
  wave : ∀ t ∈ segment, ∀ δ x, |CylPath.wave d (η t) t I δ x| ≤ C

lemma metric_eq (d : Built g c A I₀) (hh : 0 < η t) (x : Pt) :
    metric d η t x = 1 + t * g.curvature x.2 * η t * x.1 * d.ξ (√(η t)*x.1) := by
  simp only [metric,Function.comp_apply,met,Approximation.longMetric,Approximation.metric,
    slow,mul_div_cancel₀ _ hh.ne']
  rfl

lemma coordinate_eq (d : Built g c A I₀) (hh : 0 < η t) (I δ : ℝ) (x : Pt) :
    coordinate d η I δ (t,x) = d.approx.longPoint (η t) t I δ (slow (η t) x) := by
  simp only [coordinate,Approximation.longPoint,slow,mul_div_cancel₀ _ hh.ne']

lemma potential_eq (d : Built g c A I₀) (hh : 0 < η t) (I δ : ℝ) (x : Pt) :
    potential d η I δ t x =
      2 * (front d (η t) t x.2 x.1 - d.W (η t) (coordinate d η I δ (t,x))) := by
  rw [potential,Function.comp_apply,pot_eq,wave,coordinate_eq d hh]
  simp only [bg,slow,mul_div_cancel₀ _ hh.ne',Function.comp_apply]

namespace Run
variable (H : Run d η I n a C)
include H

lemma pos (ht : t ∈ segment) : 0 < η t := (H.circuit t ht).pos
lemma act : I ∈ Icc 0 I₀ := (H.circuit 0 ⟨le_rfl,zero_le_one⟩).act

lemma first : ContinuousOn (fun p : ℝ × Pt => η p.1) parameters :=
  H.cont.comp continuousOn_fst fun _ h => h.1

lemma metric_cont : ContinuousOn (Function.uncurry (metric d η)) parameters := by
  have hc := d.geo.frame.curvature_cont
  have hh := H.first
  have hu : ContinuousOn (fun p : ℝ × Pt => 1 + p.1 * g.curvature p.2.2 * η p.1 * p.2.1 *
      d.ξ (√(η p.1)*p.2.1)) parameters := by
    have hξ := d.outer.1.continuous
    exact continuousOn_const.add (((continuousOn_fst.mul (hc.comp_continuousOn
      continuous_snd.snd.continuousOn)).mul hh |>.mul continuous_snd.fst.continuousOn).mul
        (hξ.comp_continuousOn (hh.sqrt.mul continuous_snd.fst.continuousOn)))
  exact hu.congr fun p hp => metric_eq d (H.pos hp.1) _

lemma coord_cont (δ : ℝ) : ContinuousOn (coordinate d η I δ) parameters := by
  have hc := integral_cont d H.act H.first (continuousOn_fst (s:=parameters))
    (Y:=fun p : ℝ × Pt => p.2.2) (by fun_prop) (fun p hp => H.pos hp.1) (fun p hp => hp.1)
  have hu : ContinuousOn (fun p : ℝ × Pt =>
      d.approx.tPath (η p.1) p.1 I p.2.2 + δ) parameters :=
    (hc.div H.first (fun _ hp => (H.pos hp.1).ne')).add continuousOn_const
  have hv : Continuous (polar I) := by unfold polar; fun_prop
  exact continuousOn_fst.prodMk ((continuous_snd.snd.continuousOn).prodMk
    (continuous_snd.fst.continuousOn.prodMk (hv.comp_continuousOn hu)))

lemma wave_cont (δ : ℝ) :
    ContinuousOn (fun p => d.W (η p.1) (coordinate d η I δ p)) parameters := by
  intro p hp
  have hm : coordinate d η I δ p ∈ wRange I₀ :=
    ⟨hp.1,(PhaseDisk.act_eq H.act.1 _).trans_le H.act.2⟩
  exact (d.smoothW (H.pos hp.1) hm).continuousAt.comp_continuousWithinAt
    (f:=fun p : ℝ × Pt => (η p.1,coordinate d η I δ p)) ((H.first.prodMk (H.coord_cont δ)) _ hp)

end Run

end Tangential.CylVary
