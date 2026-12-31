module
public import Proofs.GrowingLine.Cases
public import Proofs.Shear.Cut

/-! Test sections that agree locally in the tangential coordinate with smooth rapidly decreasing fields. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

def Same (f g : Field) (z : ℝ) := ∀ᶠ t in 𝓝 z, ∀ s, f (s,t) = g (s,t)
def Good (f : Field) := ∀ z, ∃ g, SmoothRapid g ∧ Same f g z
def CompactZ (f : Field) := ∃ K : Set ℝ, IsCompact K ∧ ∀ s z, z ∉ K → f (s,z) = 0
def Moderate (f : Field) := ∀ n, Higher Growth n (fun _ : Unit => f)

variable {f g R : Field} {p : Line} {z : ℝ}

lemma Same.x (h : Same f g z) : Same (dx f) (dx g) z := by
  filter_upwards [h] with t ht s
  simp only [dx,ht]

lemma Same.y (h : Same f g z) : Same (dy f) (dy g) z := by
  filter_upwards [h.eventually_nhds] with t ht s
  exact (show (fun u => f (s,u)) =ᶠ[𝓝 t] fun u => g (s,u) from ht.mono fun _ h' => h' s).deriv_eq

lemma Same.near (h : Same f g z) (s : ℝ) : f =ᶠ[𝓝 (s,z)] g :=
  ((continuous_snd.tendsto (s,z)).eventually h).mono fun x hx => hx x.1

lemma transverse_growth (hp : compactLine p) : Moderate (transverse p) := by
  intro n
  induction n generalizing p with
  | zero =>
    obtain ⟨C,hC⟩ := hp.2.exists_bound_of_continuous hp.1.continuous
    refine ⟨fun _ => hp.1.comp contDiff_snd,0,le_rfl,|C|+1,by positivity,fun _ x => ?_⟩
    simpa only [transverse,zero_mul,exp_zero,mul_one,Real.norm_eq_abs] using
      ((hC x.2).trans (le_abs_self C)).trans (lt_add_one _).le
  | succ n ih =>
    refine ⟨ih hp,?_,?_⟩
    · simp only [dx_transverse]
      exact higher_const Unit 0 n
    · simp only [dy_transverse]
      exact ih hp.der

lemma smooth_product (h : Moderate f) (k : SmoothRapid g) : SmoothRapid (f*g) :=
  fun n => Higher.mul Rapid.add Growth.mul_rapid (h n) (k n)

lemma good_of_rapid (h : SmoothRapid f) : Good f :=
  fun _ => ⟨f,h,Eventually.of_forall fun _ _ => rfl⟩

lemma of_atlas (h : Atlas R) : Good R := by
  intro z
  obtain ⟨g,hg,hp,σ,_,he⟩ := h z
  let S := {t | 0 < sectionSq g t}
  have hs : S ∈ 𝓝 z := hg.sq_smooth.continuous.continuousAt.eventually (lt_mem_nhds hp)
  obtain ⟨p,hp,hh⟩ := Wall.cut_at hs
  have ht := hp.times (f:=fun t => σ * invLength (sectionSq g) t)
    (fun _ hu => contDiffAt_const.mul (invLength_smooth hg.sq_smooth hu))
  refine ⟨_,smooth_product (transverse_growth ⟨ht.smooth,ht.compact⟩) hg,?_⟩
  filter_upwards [he,hh] with t ht hp s
  simp only [Pi.mul_apply,transverse,hp,one_mul,ht,mul_assoc]

namespace Good
lemma smooth (hf : Good f) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨s,z⟩
  obtain ⟨g,hg,he⟩ := hf z
  exact hg.smooth.contDiffAt.congr_of_eventuallyEq (he.near s)

lemma x (hf : Good f) : Good (dx f) := fun z =>
  let ⟨_,hg,he⟩ := hf z; ⟨_,hg.x,he.x⟩

lemma y (hf : Good f) : Good (dy f) := fun z =>
  let ⟨_,hg,he⟩ := hf z; ⟨_,hg.y,he.y⟩

lemma mul (hf : Good f) (hg : Good g) : Good (f*g) := by
  intro z
  obtain ⟨F,hF,he⟩ := hf z
  obtain ⟨G,hG,hk⟩ := hg z
  refine ⟨_,smooth_product (f:=F) (fun n => (hF n).map (fun _ h => h.growth)) hG,?_⟩
  filter_upwards [he,hk] with t ht hu s
  simp only [Pi.mul_apply,ht,hu]

lemma mul_left (hf : Good f) (hg : Moderate g) : Good (g*f) := by
  intro z
  obtain ⟨F,hF,he⟩ := hf z
  refine ⟨_,smooth_product hg hF,?_⟩
  filter_upwards [he] with t ht s
  simp only [Pi.mul_apply,ht]

lemma sub (hf : Good f) (hg : Good g) : Good (f-g) := by
  intro z
  obtain ⟨F,hF,he⟩ := hf z
  obtain ⟨G,hG,hk⟩ := hg z
  refine ⟨F-G,fun n => Higher.sub Rapid.sub (hF n) (hG n),?_⟩
  filter_upwards [he,hk] with t ht hu s
  simp only [Pi.sub_apply,ht,hu]

lemma add (hf : Good f) (hg : Good g) : Good (f+g) := by
  intro z
  obtain ⟨F,hF,he⟩ := hf z
  obtain ⟨G,hG,hk⟩ := hg z
  refine ⟨F+G,fun n => Higher.add Rapid.add (hF n) (hG n),?_⟩
  filter_upwards [he,hk] with t ht hu s
  simp only [Pi.add_apply,ht,hu]

end Good

end Tangential.MovingTest

