module
public import Proofs.CapInterp.Rescale

/-! At every fixed power threshold the free comparison has small metric error on bounded time windows. -/
@[expose] public noncomputable section
namespace Tangential.CapInterp
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CapField CapOrbit WaveTubeJets Wall

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {l η : ℝ} {V : ℕ → Line} {H : ℕ → ℝ} {b₀ : Bool}

def diff (d : Built g c A I₀) (h : ℝ) (f : Field) (I δ : ℝ) :=
  value d h f - free d h I δ

def potential (d : Built g c A I₀) (h : ℝ) (f : Field) (I δ : ℝ) : Field := fun x =>
  2*state d h x - value d h f x - free d h I δ x

lemma diff_reg (z : CylPath.Path d h 1 I) (hf : ContDiffOn ℝ ∞ f g.closed) (δ : ℝ) :
    ContDiff ℝ ∞ (diff d h f I δ) :=
  (reg z.valid hf).sub (free_reg z δ)

lemma both_jets (d : Built g c A I₀) (hb : 0 < B) (n : ℕ) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ I, CylPath.Path d h 1 I → ∀ δ b x, |partials b (diff d h f I δ) n x| ≤ D := by
  obtain ⟨C,hC,hc⟩ := time_jets d hb n
  obtain ⟨D,hD,hd⟩ := normal_jets d hb n
  obtain ⟨K,hK,hk⟩ := CapOrbit.jets d n 0
  obtain ⟨L,hL,hl⟩ := CapOrbit.jets d 0 n
  refine ⟨max (C+K) (D+L),lt_max_of_lt_left (by positivity),?_⟩
  filter_upwards [hc,hd,hk,hl,upper_sol d] with h hc hd hk hl ha f hf I z δ b x
  have hu := reg z.valid (hf.smooth d.geo ha)
  have hv := free_reg z δ
  cases b <;> simp only [partials,diff,Bool.false_eq_true,↓reduceIte,mixed_sub hu hv,Pi.sub_apply]
  · exact (abs_sub ..).trans ((add_le_add (hd _ hf x) (hl _ z δ x)).trans (le_max_right ..))
  exact (abs_sub ..).trans ((add_le_add (hc _ hf x) (hk _ z δ x)).trans (le_max_left ..))

lemma power_small (C : ℝ) (he : 0 < e) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ η, h^n ≤ η → C*h^(n+1) ≤ e*η := by
  have hu : ∀ᶠ h in 𝓝[>] (0:ℝ), C*h ≤ e :=
    (continuousAt_id.const_mul C).continuousWithinAt.eventually (ge_mem_nhds (by simpa))
  filter_upwards [hu,Jet.small_one] with h hc hh η hη
  rw [pow_succ,mul_comm (h^n),← mul_assoc]
  exact mul_le_mul hc hη (pow_nonneg hh.1.le _) he.le

lemma high (d : Built g c A I₀) (hb : 0 < B) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ I, CylPath.Path d h 1 I → ∀ δ b x,
        scale h^(8*(n+1)) * |partials b (diff d h f I δ) (8*(n+1)) x| ≤ h^n := by
  obtain ⟨D,hD,hd⟩ := both_jets d hb (8*(n+1))
  filter_upwards [hd,power_small D one_pos n] with h he ht f hf I z δ b x
  have hv := ht (h^n) le_rfl
  rw [one_mul] at hv
  rw [pow_mul,scale_eight z.pos,mul_comm]
  exact (mul_le_mul_of_nonneg_right (he f hf I z δ b x) (pow_nonneg z.pos.le _)).trans hv

lemma rays (hx : |x.1-t| ≤ R) (hl : l ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (b : Bool) : |(ray b x (l*y)).1-t| ≤ R+1 := by
  cases b
  · exact hx.trans (le_add_of_nonneg_right zero_le_one)
  change |x.1+l*y-t| ≤ _
  rw [add_sub_right_comm]
  exact (abs_add_le ..).trans (add_le_add hx (by
    rw [abs_of_nonneg (mul_nonneg hl.1 hy.1)]
    exact (mul_le_of_le_one_left hy.1 hl.2).trans hy.2))

lemma derivative_bound (d : Built g c A I₀) (hb : 0 < B) (n : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ I, CylPath.Path d h 1 I → ∀ δ η, h^n ≤ η → ∀ t R,
      (∀ x : Pt, |x.1-t| ≤ R+1 → |diff d h f I δ x| ≤ 2*η) →
      ∀ x : Pt, |x.1-t| ≤ R →
        let u := diff d h f I δ
        scale h ^ 2 * (|dx (dx u) x| + |dx u x| + |dy u x|) ≤ C*η := by
  obtain ⟨C,hC,hc⟩ := interpolate (show 2 ≤ 8*(n+1) by omega)
  refine ⟨C+C+C,by positivity,?_⟩
  filter_upwards [high d hb n,upper_sol d] with h ht ha f hf I z δ η he t R hr x hx
  have hp := scale_pos z.pos
  have hl := scale_le z.valid.2.1
  have hd (b : Bool) := hc _ (diff_reg z (hf.smooth d.geo ha) δ) x _ hp η
    ((pow_nonneg z.pos.le _).trans he) b
    (fun y hy => hr _ (rays hx ⟨hp.le,hl⟩ hy b)) (fun y => (ht f hf I z δ b y).trans he)
  have hk : scale h ^ 2 ≤ scale h := by rw [sq]; exact mul_le_of_le_one_right hp.le hl
  dsimp only
  rw [mul_add,mul_add,add_mul,add_mul]
  exact add_le_add (add_le_add (hd true).2
    ((mul_le_mul_of_nonneg_right hk (abs_nonneg _)).trans (hd true).1))
    ((mul_le_mul_of_nonneg_right hk (abs_nonneg _)).trans (hd false).1)

end Tangential.CapInterp
