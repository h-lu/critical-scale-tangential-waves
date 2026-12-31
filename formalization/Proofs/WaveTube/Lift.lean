module
public import Proofs.WaveTube.Gradient

/-! Linear descent, including smooth dependence on a phase parameter. -/
@[expose] public noncomputable section
namespace Tangential.WaveTube
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}


def lift (g : Geometry) (h : ℝ) : Field →ₗ[ℝ] Field where
  toFun f := ReflectLift.extend g h (f ∘ fast h)
  map_add' f u := by
    funext x
    simp only [Pi.add_apply,ReflectLift.extend,Function.comp_apply]
    split <;> simp
  map_smul' r f := by
    funext x
    simp only [RingHom.id_apply,Pi.smul_apply,ReflectLift.extend,Function.comp_apply]
    split <;> simp

structure Compact (g : Geometry) (h : ℝ) (f : Field) : Prop where
  smooth : Smooth (g.ell/h) f
  zero : ∀ x, 1 ≤ |√h*x.1| → f x = 0

lemma off (b : Tube g h) (hx : x ∉ zone g) : lift g h f x = 0 :=
  ReflectLift.off_tube b hx

namespace Compact
variable (hf : Compact g h f)
include hf

lemma tab (hh : 0 < h) : ReflectLift.Tab h g (f ∘ fast h) := by
  constructor
  · intro s y
    simp only [Function.comp_apply,fast,add_div]
    exact congrFun hf.smooth.per (s,y/h)
  intro p hp
  apply hf.zero
  change 1 ≤ |√h*p.2|
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  by_contra! he
  exact hp (abs_le.mp ((le_div_iff₀' (sqrt_pos.mpr hh)).mpr
    (he.le.trans (by norm_num))))

lemma test (b : Tube g h) (hs : 2*√h < g.r₀) : testOn g.Ω (lift g h f) :=
  ReflectLift.test b (hf.tab b.pos) hs (hf.smooth.reg.comp (f:=fast h) (by unfold fast; fun_prop))

lemma value (b : Tube g h) (hx : x ∈ strip g h) : lift g h f (place g h x) = f x := by
  have he := ReflectLift.on_tube b (hf.tab b.pos) (p:=slow h x) hx
  rw [Function.comp_apply,invert b.pos] at he
  exact he

lemma nearby (b : Tube g h) (hx : x ∈ strip g h) :
    read g h (lift g h f) =ᶠ[𝓝 x] f :=
  (strip_open.eventually_mem hx).mono fun _ hz => hf.value b hz

lemma vanish (b : Tube g h) (hs : 2*√h < g.r₀) (hx : x ∉ zone g) :
    lift g h f =ᶠ[𝓝 x] fun _ => 0 :=
  PhaseReference.zero_near (mt (@ReflectLift.support g h _ b (hf.tab b.pos) hs x) hx)

end Compact

lemma joint {φ : ℝ → Field} (b : Tube g h) (hs : 2*√h < g.r₀)
    (hf : ∀ δ, Compact g h (φ δ)) (hc : ContDiff ℝ ∞ (Function.uncurry φ)) :
    ContDiff ℝ ∞ (fun z : ℝ × Pt => lift g h (φ z.1) z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨δ,x⟩
  by_cases hx : x ∈ zone g
  · obtain ⟨p,hp,rfl⟩ := ReflectLift.coordinates b hx
    obtain ⟨G,hG,_,hg⟩ := ReflectLift.inverse_chart b hp
    have hg' := hG.comp (δ,chart g h p) (f:=Prod.snd) contDiffAt_snd
    have hk : ContDiff ℝ ∞ (fast h) := by unfold fast; fun_prop
    have ha := hc.contDiffAt.comp _ (contDiffAt_fst.prodMk (hk.contDiffAt.comp _ hg'))
    apply ha.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually hg] with z hz
    exact (congrArg (lift g h (φ z.1)) hz.2.symm).trans
      (ReflectLift.on_tube b ((hf z.1).tab b.pos) hz.1)
  have ht : g.r₀ ≤ g.distCurve x := not_lt.mp hx
  have hu := ((Wall.Decay.distance_cont b.geo).comp
    (continuous_snd (X:=ℝ) (Y:=Pt))).continuousAt (x:=(δ,x))
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [hu.eventually (lt_mem_nhds (hs.trans_le ht))] with z hz
  by_cases ht' : z.2 ∈ zone g
  · obtain ⟨p,hp,he⟩ := ReflectLift.coordinates b ht'
    have ht : p.2 ∉ ReflectLift.band h := fun hw =>
      (show 2*√h < g.distCurve z.2 from hz).not_ge
        (by rw [← he]; exact (distance b.geo hp).trans_le (ReflectLift.band_bound b.pos hw))
    exact (congrArg (lift g h (φ z.1)) he.symm).trans
      ((ReflectLift.on_tube b ((hf z.1).tab b.pos) hp).trans (((hf z.1).tab b.pos).zero _ ht))
  exact off b ht'

end Tangential.WaveTube
