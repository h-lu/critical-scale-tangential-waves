module
public import Proofs.CapField.Zoom

/-! Uniform bounds at every pure derivative order, including the edges of the cutoff. -/
@[expose] public noncomputable section
namespace Tangential.CapField
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall Wall.Layer WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

lemma cut_bounds {ζ : Line} (hc : Cutoff ζ r R) (j : ℕ) :
    ∃ D > 0, ∀ h ∈ Icc (0:ℝ) 1, ∀ s, |iteratedDeriv j (fun y => ζ (√h*y)) s| ≤ D := by
  obtain ⟨D,hD,hd⟩ := PhaseSeries.supported_bound hc.1 (PhaseSeries.compact_support hc) j
  refine ⟨D,hD,fun h hh s => ?_⟩
  rw [iteratedDeriv_comp_const_mul (contDiff_infty.mp hc.1 j),abs_mul,abs_pow,
    abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hh.2))).trans
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] using hd (√h*s)

lemma cut_bound {ζ : Line} (hc : Cutoff ζ r R) : ∃ D > 0, ∀ s, |ζ s| ≤ D := by
  obtain ⟨D,hD,hd⟩ := cut_bounds hc 0
  exact ⟨D,hD,fun s => by simpa using hd 1 (right_mem_Icc.mpr zero_le_one) s⟩

lemma mixed_null (i j : ℕ) : mixed 0 i j = 0 := by
  induction i with
  | zero =>
    induction j with
    | zero => rw [mixed_zero]
    | succ j hj => rw [next_y,hj,dy_zero]
  | succ i hi => rw [next_x,hi,dx_zero]

lemma time_formula (d : Built g c A I₀) (h : ℝ) (f : Field) (i : ℕ) (x : Pt) :
    mixed (value d h f) i 0 x = cut d h x * mixed (raw g h f) i 0 x := by
  simp only [mixed,value,Pi.mul_apply,cut,iteratedDeriv_zero,iteratedDeriv_const_mul_field]

lemma time_jets (d : Built g c A I₀) (hb : 0 < B) (i : ℕ) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ x, |mixed (value d h f) i 0 x| ≤ D := by
  obtain ⟨E,hE,he⟩ := cut_bound d.inner
  obtain ⟨D,hD,hd⟩ := raw_jets d hb i 0
  refine ⟨E*D,by positivity,?_⟩
  filter_upwards [hd,d.valid] with h ha hv f hf x
  rcases le_or_gt |√h*x.2| (1/2) with hx|hx
  · rw [time_formula,abs_mul]
    exact mul_le_mul (he _) (ha f hf x (inside hv (hx.trans (by norm_num)))) (abs_nonneg _) hE.le
  rw [(mixed_near (after d hx f) i 0).eq_of_nhds,mixed_null,Pi.zero_apply,abs_zero]
  positivity

lemma normal_formula (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed)
    (hx : |√h*x.2| ≤ 1) (j : ℕ) :
    mixed (value d h f) 0 j x = ∑ i ∈ Finset.range (j+1),
      (j.choose i : ℝ) * iteratedDeriv i (fun y => d.χ (√h*y)) x.2 *
        mixed (raw g h f) 0 (j-i) x := by
  have hc := d.inner.1.comp (f:=fun y => √h*y) (by fun_prop)
  have hu := cdy' (raw_smooth d.geo hf (inside hh hx))
  simp only [mixed,iteratedDeriv_zero]
  exact iteratedDeriv_mul ((contDiff_infty.mp hc j).contDiffAt) (hu.of_le (by simp))

lemma normal_jets (d : Built g c A I₀) (hb : 0 < B) (j : ℕ) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ x, |mixed (value d h f) 0 j x| ≤ D := by
  choose E hE he using cut_bounds d.inner
  choose D hD hd using raw_jets d hb 0
  let L := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * E i * D (j-i)
  have hl : 0 ≤ L := Finset.sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hE i).le) (hD _).le
  refine ⟨L+1,by positivity,?_⟩
  have ht := (eventually_all_finset (Finset.range (j+1))).mpr fun i _ => hd (j-i)
  filter_upwards [ht,d.valid,upper_sol d] with h ha hv hu f hf x
  rcases le_or_gt |√h*x.2| (1/2) with hx|hx
  · have hy := hx.trans (show (1:ℝ)/2 ≤ 1 by norm_num)
    rw [normal_formula hv (hf.smooth d.geo hu) hy]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (he i h ⟨hv.1.le,hv.2.1⟩ _) (Nat.cast_nonneg _))
      (ha i hi f hf _ (inside hv hy)) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hE i).le)
  rw [(mixed_near (after d hx f) 0 j).eq_of_nhds,mixed_null,Pi.zero_apply,abs_zero]
  positivity

end Tangential.CapField
