module
public import Proofs.PhasePoly.Band

/-! Closure under pairing, transport, the metric-weighted force and the momentum residual. -/
@[expose] public noncomputable section
namespace Tangential.PhasePoly
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseOrbit PhasePath PhaseScale PhaseScalar PhaseLaw
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {p : Point} {u v w a B : Data}
  {k l : Point → ℝ} {t r s : ℝ}
  {A D M V W : ℝ → Data} {K J : ℝ → Point → ℝ}

namespace Poly

lemma average (hu : Profiles g c W) (hv : Profiles g c V) :
    Rates g c (fun t => mean (W t) (V t)) := by
  have ht := stable g c
  refine hu.bilinear (B:=mean) hv (fun _ hx => ⟨fun hu => Freq.mean hu hx,
    fun hu hw p hp => mean_add ht hu.family hw.family hx.family hp,
    fun _ t p _ => mean_const t _ _ p,fun he _ hp => mean_left ht he hp _⟩)
    (fun u hu => ⟨fun hv => Freq.mean hu hv,?_,?_,fun he _ hp => mean_right ht he hp _⟩)
  · intro v w hv hw p hp
    rw [mean_comm,mean_add ht hv.family hw.family hu.family hp,mean_comm v,mean_comm w]
    rfl
  intro v hv t p hp
  rw [mean_comm,mean_const,mean_comm v]
  rfl

lemma potential (hb : Multipliers g c D) (hu : Profiles g c W) :
    Profiles g c (fun t => PhaseLaw.potential (D t) (W t)) :=
  ((hb.times hu).smul 2).sub (hu.mul hu)

lemma drift (hk : Rates g c K) (hu : Profiles g c W) :
    Profiles g c (fun t => PhaseLaw.drift t (K t) (W t)) :=
  hu.slow.shift.add (hk.scalar.times hu.angular)

lemma gap (ha : Multipliers g c A) (hk : Rates g c K) (hu : Profiles g c W)
    (hv : Profiles g c V) :
    Profiles g c (fun t => PhaseLaw.gap t (A t) (K t) (W t) (V t)) :=
  (ha.times hv).sub (hk.drift hu)

lemma force (ha : Multipliers g c A) (hb : Multipliers g c D) (hk : Rates g c K)
    (hu : Profiles g c W) (hv : Profiles g c V) :
    Profiles g c (fun t => PhaseLaw.force t (A t) (D t) (K t) (W t) (V t)) :=
  ((ha.times (hb.potential hu)).sub (ha.times hu.normal).normal).sub (hk.drift hv)

lemma flux (hu : Profiles g c W) (hv : Profiles g c V) :
    Rates g c (fun t => PhaseLaw.flux (W t) (V t)) :=
  hv.average hu.angular

lemma continuous (hk : Rates g c K) (hp : p ∈ band g c) : Continuous (fun t => K t p) := by
  induction hk with
  | const _ => exact continuous_const
  | add _ _ ih ig => exact ih.add ig
  | shift _ ih => exact continuous_id'.mul ih
  | congr _ _ he ih => exact ih.congr (fun t => he t hp)

lemma derivative (hg₀ : g.Admissible) (hk : Rates g c K) (hp : p ∈ band g c) (q : Point) :
    Continuous (fun t => fderiv ℝ (K t) p q) := by
  have hd {k} (hk : Freq g c k) := (hk.smooth p hp).differentiableAt (by simp)
  induction hk with
  | const _ => exact continuous_const
  | add hf hg ih ig =>
    apply (ih.add ig).congr
    intro t
    rw [fderiv_add (hd (hf.value t)) (hd (hg.value t)),add_apply]
    rfl
  | shift hf ih =>
    apply (continuous_id'.mul ih).congr
    intro t
    rw [fderiv_const_smul (hd (hf.value t)),smul_apply,smul_eq_mul]
    rfl
  | @congr f g' hf _ he ih =>
    apply ih.congr
    intro t
    have ht : f t =ᶠ[𝓝 p] g' t :=
      Filter.eventually_of_mem ((open_band hg₀ c).mem_nhds hp) (fun _ hx => he t hx)
    exact DFunLike.congr_fun (ht.fderiv_eq (𝕜:=ℝ)) q

end Poly

end Tangential.PhasePoly
