module
public import Proofs.PhasePoly.Chain

/-! First variations of the basic profile operations and the cylinder average. -/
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

variable {A' D' V' W' : ℝ → Data} {K' : ℝ → Point → ℝ} {n : ℕ}

abbrev FP (g : Geometry) (c : Cells) := Inc (band g c) (Regular g c)
abbrev MP (g : Geometry) (c : Cells) := Inc (band g c) (Coeff g c)
abbrev KP (g : Geometry) (c : Cells) := Inc (band g c) (Freq g c)

namespace Inc

lemma normal (hu : FP g c n W W' u) : FP g c n (fun t => dn (W t)) (fun t => dn (W' t)) (dn u) :=
  hu.map ⟨fun ha => ha.normal,fun ha hb _ hp => normal_add ha hb hp,
    fun _ t _ _ => congrFun (normal_smul t _) _,fun he => dn_congr he⟩

lemma slow (hu : FP g c n W W' u) : FP g c n (fun t => slowD (W t)) (fun t => slowD (W' t)) (slowD u) :=
  hu.map ⟨fun ha => ha.next _,fun ha hb _ hp => step_add ha hb hp _,
    fun ha t _ hp => step_smul ha hp t _,fun he =>
      step_congr (hu.lo.value 0).family.opened _ he⟩

lemma angular (hu : FP g c n W W' u) : FP g c n (fun t => theta (W t)) (fun t => theta (W' t)) (theta u) :=
  hu.map ⟨fun ha => ha.angular,fun ha hb p hp => step_add ha hb hp (vector p),
    fun ha t p hp => step_smul ha hp t (vector p),fun he =>
      theta_congr (hu.lo.value 0).family.opened he⟩

lemma times (ha : MP g c n A A' a) (hn : 0 < n) (hu : FP g c n W W' u) :
    FP g c n (fun t => A t * W t) (fun t => A' t * W' t) (a*W 0 + A 0*u) := by
  refine ha.bilinear (B:=fun a u => a*u) hu hn (fun v hv => ⟨fun hx => hx.times hv,
    ?_,?_,?_⟩) (fun a ht => ⟨fun hu => ht.times hu,?_,?_,?_⟩)
  · intros; rw [add_mul]; exact fun _ _ => rfl
  · intros; rw [smul_mul_assoc]; exact fun _ _ => rfl
  · intro u w he p hp; simp only [Pi.mul_apply,he hp]
  · intros; rw [mul_add]; exact fun _ _ => rfl
  · intros; rw [mul_smul_comm]; exact fun _ _ => rfl
  intro u w he p hp; simp only [Pi.mul_apply,he hp]

lemma mul (hu : FP g c n W W' u) (hv : FP g c n V V' v) (hn : 0 < n) :
    FP g c n (fun t => W t * V t) (fun t => W' t * V' t) (u*V 0+W 0*v) := by
  refine hu.bilinear (B:=fun u v => u*v) hv hn (fun v hv => ⟨fun hx => hx.mul hv,
    ?_,?_,?_⟩) (fun u ht => ⟨fun hv => ht.mul hv,?_,?_,?_⟩)
  · intros; rw [add_mul]; exact fun _ _ => rfl
  · intros; rw [smul_mul_assoc]; exact fun _ _ => rfl
  · intro u w he p hp; simp only [Pi.mul_apply,he hp]
  · intros; rw [mul_add]; exact fun _ _ => rfl
  · intros; rw [mul_smul_comm]; exact fun _ _ => rfl
  intro u w he p hp; simp only [Pi.mul_apply,he hp]

lemma scalar (hk : KP g c n K K' k) :
    MP g c n (fun t => PhaseDecay.scalar (K t)) (fun t => PhaseDecay.scalar (K' t)) (PhaseDecay.scalar k) := by
  refine hk.map ⟨fun hx => Coeff.scalar hx,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,?_⟩
  intro u v he p hp
  funext s
  exact he hp

lemma average (hu : FP g c n W W' u) (hv : FP g c n V V' v) (hn : 0 < n) :
    KP g c n (fun t => mean (W t) (V t)) (fun t => mean (W' t) (V' t))
      (mean u (V 0) + mean (W 0) v) := by
  have ht := stable g c
  refine hu.bilinear (B:=mean) hv hn (fun _ hx => ⟨fun hu => Freq.mean hu hx,
    fun hu hw p hp => mean_add ht hu.family hw.family hx.family hp,
    fun _ t p _ => mean_const t _ _ p,fun he _ hp => mean_left ht he hp _⟩)
    (fun u hu => ⟨fun hv => Freq.mean hu hv,?_,?_,fun he _ hp => mean_right ht he hp _⟩)
  · intro v w hv hw p hp
    rw [mean_comm,mean_add ht hv.family hw.family hu.family hp,mean_comm v,mean_comm w]
    rfl
  intro v hv t p hp
  rw [mean_comm,mean_const,mean_comm v]
  rfl

end Inc

end Tangential.PhasePoly
