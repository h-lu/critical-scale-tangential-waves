module
public import Proofs.PhasePoly.Maps

/-! Finite profile, multiplier and speed families on the phase band. -/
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

instance regular : Space (Regular g c) :=
  ⟨fun hu hv => hu.add hv,fun hu => hu.smul⟩

instance freq : Space (Freq g c) :=
  ⟨fun hu hv => hu.add hv,fun hu => hu.smul⟩

instance coeff : Space (Coeff g c) :=
  ⟨fun hu hv => hu.add hv,fun hu => hu.smul⟩

abbrev Profiles (g : Geometry) (c : Cells) := Poly (band g c) (Regular g c)
abbrev Multipliers (g : Geometry) (c : Cells) := Poly (band g c) (Coeff g c)
abbrev Rates (g : Geometry) (c : Cells) := Poly (band g c) (Freq g c)

lemma step_congr {U : Set Point} (ho : IsOpen U) (q : Point) (he : EqOn u v U) :
    EqOn (step q u) (step q v) U := by
  intro p hp
  funext s
  have hh : (fun x => u x s) =ᶠ[𝓝 p] fun x => v x s := by
    filter_upwards [ho.mem_nhds hp] with x hx using congrFun (he hx) s
  exact DFunLike.congr_fun (hh.fderiv_eq (𝕜:=ℝ)) _

namespace Poly

lemma normal (hu : Profiles g c W) : Profiles g c (fun t => dn (W t)) :=
  hu.map ⟨fun ha => ha.normal,fun ha hb _ hp => normal_add ha hb hp,
    fun _ t _ _ => congrFun (normal_smul t _) _,fun he => dn_congr he⟩

lemma slow (hu : Profiles g c W) : Profiles g c (fun t => slowD (W t)) :=
  hu.map ⟨fun ha => ha.next _,fun ha hb _ hp => step_add ha hb hp _,
    fun ha t _ hp => step_smul ha hp t _,fun he =>
      step_congr (hu.value 0).family.opened _ he⟩

lemma angular (hu : Profiles g c W) : Profiles g c (fun t => theta (W t)) :=
  hu.map ⟨fun ha => ha.angular,fun ha hb p hp => step_add ha hb hp (vector p),
    fun ha t p hp => step_smul ha hp t (vector p),fun he =>
      theta_congr (hu.value 0).family.opened he⟩

lemma times (ha : Multipliers g c A) (hu : Profiles g c W) :
    Profiles g c (fun t => A t * W t) := by
  refine ha.bilinear (B:=fun a u => a*u) hu (fun v hv => ⟨fun hx => hx.times hv,
    ?_,?_,?_⟩) (fun a ht => ⟨fun hu => ht.times hu,?_,?_,?_⟩)
  · intros; rw [add_mul]; exact fun _ _ => rfl
  · intros; rw [smul_mul_assoc]; exact fun _ _ => rfl
  · intro u w he p hp; simp only [Pi.mul_apply,he hp]
  · intros; rw [mul_add]; exact fun _ _ => rfl
  · intros; rw [mul_smul_comm]; exact fun _ _ => rfl
  intro u w he p hp; simp only [Pi.mul_apply,he hp]

lemma mul (hu : Profiles g c W) (hv : Profiles g c V) :
    Profiles g c (fun t => W t * V t) := by
  refine hu.bilinear (B:=fun u v => u*v) hv (fun v hv => ⟨fun hx => hx.mul hv,
    ?_,?_,?_⟩) (fun u ht => ⟨fun hv => ht.mul hv,?_,?_,?_⟩)
  · intros; rw [add_mul]; exact fun _ _ => rfl
  · intros; rw [smul_mul_assoc]; exact fun _ _ => rfl
  · intro u w he p hp; simp only [Pi.mul_apply,he hp]
  · intros; rw [mul_add]; exact fun _ _ => rfl
  · intros; rw [mul_smul_comm]; exact fun _ _ => rfl
  intro u w he p hp; simp only [Pi.mul_apply,he hp]

lemma scalar (hk : Rates g c K) : Multipliers g c (fun t => PhaseDecay.scalar (K t)) := by
  refine hk.map ⟨fun hx => Coeff.scalar hx,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,?_⟩
  intro u v he p hp
  funext s
  exact he hp

end Poly

end Tangential.PhasePoly
