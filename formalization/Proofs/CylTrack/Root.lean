module
public import Proofs.CylTrack.Integral

/-! A moving simple root of a strictly decreasing scalar equation on a closed interval. -/
@[expose] public noncomputable section
namespace Tangential.CylTrack
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C B L D e m : ℝ} {η : ℝ → ℝ}


lemma root_cont {F : ℝ → ℝ → ℝ}
    (he : ∀ ρ ∈ Icc (0:ℝ) 1, η ρ ∈ Icc a b ∧ F ρ (η ρ) = 0)
    (hc : ∀ x ∈ Icc a b, ContinuousOn (fun ρ => F ρ x) (Icc (0:ℝ) 1))
    (hd : ∀ ρ ∈ Icc (0:ℝ) 1, StrictAntiOn (F ρ) (Icc a b)) :
    ContinuousOn η (Icc (0:ℝ) 1) := by
  intro ρ hr
  have hm := he ρ hr
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases hl : x < a
    · exact eventually_mem_nhdsWithin.mono fun t ht => hl.trans_le (he t ht).1.1
    have hi : x ∈ Icc a b := ⟨not_lt.mp hl,hx.le.trans hm.1.2⟩
    have hv : 0 < F ρ x := hm.2 ▸ hd ρ hr hi hm.1 hx
    filter_upwards [self_mem_nhdsWithin,(hc x hi ρ hr).eventually (lt_mem_nhds hv)] with t ht h
    exact lt_of_not_ge fun h' => (show 0 < F t x from h).not_ge
      (((hd t ht).antitoneOn (he t ht).1 hi h').trans_eq (he t ht).2)
  intro x hx
  by_cases hu : b < x
  · exact eventually_mem_nhdsWithin.mono fun t ht => ((he t ht).1.2).trans_lt hu
  have hi : x ∈ Icc a b := ⟨hm.1.1.trans hx.le,not_lt.mp hu⟩
  have hv : F ρ x < 0 := hm.2 ▸ hd ρ hr hm.1 hi hx
  filter_upwards [self_mem_nhdsWithin,(hc x hi ρ hr).eventually (gt_mem_nhds hv)] with t ht h
  exact lt_of_not_ge fun h' => (show F t x < 0 from h).not_ge
    ((he t ht).2.symm.trans_le ((hd t ht).antitoneOn hi (he t ht).1 h'))

structure Range (d : Built g c A I₀) (a b L e : ℝ) : Prop where
  lower : 0 < a
  order : a ≤ b
  lip : 0 < L
  width : 0 < e
  valid : ∀ t ∈ Ioo 0 e, d.Valid t
  band : ∀ t ∈ Ioo 0 e, ∀ ρ ∈ Icc (0:ℝ) 1, ∀ I ∈ Icc 0 I₀,
    d.approx.Dpath g t ρ I ∈ Icc a b
  rise : ∀ u v, 0 < u → u < v → v < e → ∀ ρ ∈ Icc (0:ℝ) 1, ∀ I ∈ Icc 0 I₀,
    d.approx.Dpath g v ρ I - d.approx.Dpath g u ρ I ≤ L*(v-u)

theorem bounds (d : Built g c A I₀) (U : ℝ → Prop) (hu : ∀ᶠ t in 𝓝[>] (0:ℝ), U t) :
    ∃ a b L e, Range d a b L e ∧ ∀ t ∈ Ioo 0 e, U t := by
  obtain ⟨a,b,ha,_,hm⟩ := d.margins
  obtain ⟨C,hC,hc⟩ := d.speed_deriv 0
  obtain ⟨e,he,hh⟩ := Wall.small_iff.mpr (d.valid.and (hu.and (hm.and (Wall.small_iff.mp hc))))
  have hl := d.geo.length
  have hab : a ≤ b := by
    have ht := hh (e/2) ⟨half_pos he,half_lt_self he⟩
    exact (ht.2.2.1 (0,0,0) ⟨⟨le_rfl,zero_le_one⟩,le_rfl,d.range.1.le⟩).1.1.trans
      (ht.2.2.1 (0,0,0) ⟨⟨le_rfl,zero_le_one⟩,le_rfl,d.range.1.le⟩).1.2
  refine ⟨g.ell*a,g.ell*b,g.ell*C,e,⟨by positivity,mul_le_mul_of_nonneg_left hab hl.le,
    by positivity,he,fun t ht => (hh t ht).1,?_,?_⟩,fun t ht => (hh t ht).2.1⟩
  · intro t ht ρ hr I hi
    have hq (y : ℝ) := ((hh t ht).2.2.1 (ρ,y,I) ⟨hr,hi⟩).1
    have h₁ := (rate_cont d ht.1 hr hi).intervalIntegrable (μ:=volume) 0 g.ell
    have hw := intervalIntegral.integral_mono_on hl.le (intervalIntegrable_const (c:=a)) h₁
      (fun y _ => (hq y).1)
    have hv := intervalIntegral.integral_mono_on hl.le h₁ (intervalIntegrable_const (c:=b))
      (fun y _ => (hq y).2)
    simpa only [Approximation.Dpath,mem_Icc,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      using And.intro hw hv
  · intro u v hu hv hv' ρ hr I hi
    apply D_rise d hu hv hr hi
    intro t ht p hp
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      (hh t ⟨hu.trans ht.1,ht.2.trans hv'⟩).2.2.2 p hp

end Tangential.CylTrack
