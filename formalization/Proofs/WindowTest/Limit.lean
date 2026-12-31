module
public import Proofs.WindowTest.Transfer

/-! The normalized spectral bound passes to every fixed test in the frozen plane. -/
@[expose] public noncomputable section
namespace Tangential.WindowTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall TubeMeasure
open scoped RealInnerProductSpace

open Blowup
variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B h a C δ y t k : ℝ}
  {H : Steps} {X : ℕ → Pt} {U : Solutions} {u f φ V W ψ : Field}


def Gap (V : Field) (δ : ℝ) :=
  ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    δ^2 * square φ ≤ square (linear V φ)

lemma linear_square (V φ : Field) :
    sqMass (tsupport φ) (linear V φ) = square (linear V φ) :=
  full_mass fun p hp => by simp [linear,(off hp).1,(off hp).2]

lemma square_limit {F : Solutions} (hf : Follows F V) (ht : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : ∀ᶠ n in atTop, ContinuousOn (F n) (tsupport φ)) :
    Tendsto (fun n => square (linear (F n) φ)) atTop (𝓝 (square (linear V φ))) := by
  let G (n : ℕ) (p : Pt) := linear (F n) φ p ^ 2
  have hl := (Layer.Model.lap_reg ht).continuous
  have hG : Follows G (fun p => linear V φ p ^ 2) := fun p P hp =>
    (((hl.continuousAt.tendsto.comp hp).neg.add
      (((hf p P hp).const_mul 2).mul (ht.continuous.continuousAt.tendsto.comp hp)))).pow 2
  obtain ⟨M,_,hb⟩ := ModeWeak.limited hG _ hc.isCompact
  simp_rw [← linear_square,sqMass]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    (integrableOn_const hc.isCompact.measure_lt_top.ne) (Eventually.of_forall (fun p => hG.point p))
  · filter_upwards [hs] with n hn
    exact ((hl.continuousOn.neg.add
      ((continuousOn_const.mul hn).mul ht.continuous.continuousOn)).pow 2).aestronglyMeasurable
      hc.isCompact.measurableSet
  filter_upwards [hb] with n hn
  filter_upwards [ae_restrict_mem hc.isCompact.measurableSet] with p hp
  exact hn p hp

lemma gap_limit (b : Focus g H X y t) (hd : 0 < δ)
    (hu : ∀ n, g.Solution (H n) (U n)) (hm : ∀ n, Miss g (H n) (U n) δ)
    (hl : Follows (scan g H X U) V) :
    Gap (scaled b.geo y t V) ((twoThirds (g.κ y))⁻¹*δ) := by
  intro φ ht hc
  let k := (twoThirds (g.κ y))⁻¹
  let e := mapPoint b.geo y t
  let d (n : ℕ) := Blowup.move (X n) (H n) ∘ e
  let F (n : ℕ) := scaled b.geo y t (scan g H X U n)
  have hf : Frame e k := frame_mapPoint b.geo y t
  have hf' (n) : Frame (d n) (H n ^ 2*k) := (frame_move _ (b.pos n)).comp hf
  have hin : ∀ᶠ n in atTop, ∀ p ∈ tsupport φ, d n p ∈ g.Ω := by
    filter_upwards [b.moves_uniform (hc.isCompact.image hf.smooth.continuous)
      (b.geo.isOpen.mem_nhds (b.geo.mem y))] with n hn p hp
    exact hn _ ⟨p,hp,rfl⟩
  have hF : Follows F (scaled b.geo y t V) :=
    fun p P hp => (hl _ _ (hf.smooth.continuous.continuousAt.tendsto.comp hp)).const_mul k
  have hs : ∀ᶠ n in atTop, ContinuousOn (F n) (tsupport φ) := by
    filter_upwards [hin] with n hn
    have hm : MapsTo (d n) (tsupport φ) g.closed := fun p hp => subset_closure (hn p hp)
    have he := ((hu n).smooth b.geo).continuousOn.sub b.geo.smooth_p.continuousOn
    exact continuousOn_const.mul
      ((he.comp (hf' n).smooth.continuous.continuousOn hm).div_const (H n))
  apply ge_of_tendsto (square_limit hF ht hc hs)
  filter_upwards [hin] with n hn
  refine transfer (hf' n) b.geo (hu n) hd (hm n) (fun p => ?_) ht hc hn
  change 2 * (k * ((U n (d n p) - g.p (d n p))/H n)) = _
  rw [Geometry.potential]
  ring

end Tangential.WindowTest
