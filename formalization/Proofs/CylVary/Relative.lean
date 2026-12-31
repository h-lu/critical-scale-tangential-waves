module
public import Proofs.CylVary.Potential

/-! Relative coefficient bounds on compact strips and on the two unbounded ends. -/
@[expose] public noncomputable section
namespace Tangential.CylVary
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear CylTrack

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C B L D e m : ℝ} {η : ℝ → ℝ} {u v M V : Field} {S : Set Pt} {X : ℝ → Pt}


def Ratio (r a b : ℝ) := a ≤ r*b ∧ b ≤ r*a

lemma uniform {E : Type*} [TopologicalSpace E] {K : Set E}
    {P : ℝ → E → Prop} (hK : IsCompact K)
    (hp : ∀ y ∈ K, ∀ᶠ z : ℝ × E in 𝓝[segment ×ˢ univ] (t,y), P z.1 z.2) :
    ∀ᶠ s in 𝓝[segment] t, ∀ y ∈ K, P s y := by
  have he : ∀ᶠ s in 𝓝 t, ∀ y ∈ K, s ∈ segment → P s y := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    exact (eventually_nhdsWithin_iff.mp (hp y hy)).mono fun z hz h => hz ⟨h,mem_univ _⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hu y hy
  exact hs y hy hu

lemma compact_ratio {f : ℝ → Field} (hf : ContinuousOn (Function.uncurry f) parameters)
    (hp : ∀ x, 0 < f t x) (ht : t ∈ segment) (hr : 1 < r)
    (R L : ℝ) :
    ∀ᶠ s in 𝓝[segment] t, ∀ x ∈ Icc (-R) R ×ˢ Icc 0 L, Ratio r (f t x) (f s x) := by
  apply uniform (isCompact_Icc.prod isCompact_Icc)
  intro x _
  have hc := (hf (t,x) ⟨ht,mem_univ x⟩).tendsto
  have hm : Tendsto (fun z : ℝ × Pt => (t,z.2)) (𝓝[parameters] (t,x)) (𝓝[parameters] (t,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
      (continuous_snd.continuousWithinAt.tendsto),Eventually.of_forall fun _ => ⟨ht,mem_univ _⟩⟩
  have hh := hc.comp hm
  have hl : Function.uncurry f (t,x) < r*Function.uncurry f (t,x) :=
    lt_mul_of_one_lt_left (hp x) hr
  exact ((hh.eventually_lt (hc.const_mul r) hl).and
    (hc.eventually_lt (hh.const_mul r) hl)).mono fun _ h => ⟨h.1.le,h.2.le⟩

lemma margin (hg : g.Admissible) (ht : t ∈ segment) (hr : 1 < r) :
    ∃ e > 0, ∀ᶠ s in 𝓝[segment] t, ∀ y ∈ Icc 0 g.ell,
      g.slopePath t y + e ≤ r*g.slopePath s y ∧
      g.slopePath s y + e ≤ r*g.slopePath t y := by
  obtain ⟨m,hm⟩ := hg.k_min
  let e := (r-1)*g.κ m/2
  have hk := hg.pos m
  refine ⟨e,by unfold e; have := sub_pos.mpr hr; positivity,?_⟩
  apply uniform isCompact_Icc
  intro y _
  have hh := mul_le_mul_of_nonneg_left (hg.slope_min hm ht y) (sub_nonneg.mpr hr.le)
  have hl : g.slopePath t y + e < r*g.slopePath t y := by
    unfold e
    linarith only [hh,mul_pos (sub_pos.mpr hr) hk]
  have hc : Continuous (fun z : Pt => g.slopePath z.1 z.2) :=
    (PhasePath.slope_smooth hg).continuous
  have hf : Continuous (fun z : Pt => g.slopePath t z.2) :=
    hc.comp (f:=fun z : Pt => (t,z.2)) (by fun_prop)
  have h₁ := hc.tendsto (t,y)
  have h₂ := hf.tendsto (t,y)
  exact (((h₂.add_const e).eventually_lt (h₁.const_mul r) hl).and
    ((h₁.add_const e).eventually_lt (h₂.const_mul r) hl)).filter_mono nhdsWithin_le_nhds
    |>.mono fun _ h => ⟨h.1.le,h.2.le⟩

lemma far_ineq (hr : 1 < r) (he : 0 < e)
    (hs : (r+1)*D/(2*e) ≤ |s|) (ha : a+e ≤ r*b)
    (hu : |C - 2*a*(|s|)| ≤ D) (hv : |B - 2*b*(|s|)| ≤ D) : C ≤ r*B := by
  have hi := (div_le_iff₀ (by positivity : 0 < 2*e)).mp hs
  linarith only [hi,(abs_le.mp hu).2,mul_le_mul_of_nonneg_left (abs_le.mp hv).1
    (zero_le_one.trans hr.le),mul_le_mul_of_nonneg_right ha (abs_nonneg s)]

end Tangential.CylVary
