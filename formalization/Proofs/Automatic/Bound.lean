module
public import Proofs.Automatic.Physical

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {A : ℝ → Field} {a C m : ℝ}

lemma q_bound (hg : g.Admissible) : ∃ K : ℝ, 0 < K ∧ ∀ x ∈ g.closed, |g.q x| ≤ K := by
  obtain ⟨K,hK⟩ := hg.compact.exists_bound_of_continuousOn hg.smooth_q.continuousOn
  exact ⟨max 1 K,one_pos.trans_le (le_max_left ..),fun _ hx => (hK _ hx).trans (le_max_right ..)⟩

lemma Peak.small_radius (b : Peak g A a C) (hu : b.h ≤ 1) (hm : 0 < m) (hl : m ≤ b.M) :
    b.r ≤ b.h / Real.sqrt m := by
  have hh := b.hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [b.r_sq,div_pow,Real.sq_sqrt hm.le]
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_of_le_one hh.le hu (by decide)) hm hl

lemma potential_bound (hg : g.Admissible) (hC : 0 < C) (hm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : Peak g A a C, b.h ≤ 1 →
      ∀ x ∈ g.closed, 2*b.p x ≤ K*m := by
  obtain ⟨B,hB,hb⟩ := q_bound hg
  refine ⟨2*(B+C)/m,by positivity,fun b hh x hx => ?_⟩
  rw [div_mul_cancel₀ _ hm.ne']
  exact mul_le_mul_of_nonneg_left ((b.bound hx).trans (add_le_add (hb x hx)
    (mul_le_of_le_one_right hC.le hh))) two_pos.le

lemma core_uniform (hg : g.Admissible) (hC : 0 < C) (hm : 0 < m) :
    ∃ t c : ℝ, 0 < t ∧ 0 < c ∧ ∀ b : Peak g A a C, b.h ≤ t → m ≤ b.M →
      ∃ x ∈ g.Ω, Core g.Ω b.r b.w x c := by
  obtain ⟨d⟩ := collar_exists (domain hg)
  obtain ⟨K,hK,hb⟩ := potential_bound (A:=A) (a:=a) hg hC hm
  have hp := Real.sqrt_pos.mpr hm
  refine ⟨min 1 (d.small * Real.sqrt m),amount K d.depth,lt_min one_pos (mul_pos d.sp hp),
    amount_pos hK d.dp,fun b ht hl => ?_⟩
  have hh := ht.trans (min_le_left ..)
  have hr := (b.small_radius hh hm hl).trans ((div_le_iff₀ hp).mpr (ht.trans (min_le_right ..)))
  obtain ⟨z,hz,hw⟩ := b.top
  apply d.core b.state hr hz hw hK
  intro y hy
  rw [b.p_val,div_le_iff₀ b.mp]
  exact (hb b hh y (subset_closure hy)).trans (mul_le_mul_of_nonneg_left hl hK.le)

theorem uniform_upper (hg : g.Admissible) (hC : 0 < C) :
    ∃ t M : ℝ, 0 < t ∧ 0 < M ∧ ∀ b : Peak g A a C, b.h ≤ t → b.M ≤ M := by
  obtain ⟨t,c,ht,hc,hb⟩ := core_uniform (A:=A) (a:=a) hg hC one_pos
  obtain ⟨_,d,_,hd,he⟩ := core_tests hc
  obtain ⟨K,_,hk⟩ := potential_bound (A:=A) (a:=a) hg hC one_pos
  refine ⟨min 1 t,max 1 (K/d),lt_min one_pos ht,one_pos.trans_le (le_max_left ..),
    fun b hh => ?_⟩
  rcases le_total b.M 1 with hl|hl
  · exact hl.trans (le_max_left ..)
  obtain ⟨x,_,hx⟩ := hb b (hh.trans (min_le_right ..)) hl
  obtain ⟨y,hy,_,hp⟩ := (he b.state hx).1
  have hq := hk b (hh.trans (min_le_left ..)) _ (subset_closure hy)
  rw [b.p_val,lt_div_iff₀ b.mp] at hp
  rw [mul_one] at hq
  exact ((le_div_iff₀' hd).mpr (hp.le.trans hq)).trans (le_max_right ..)

end Tangential.Wall.Automatic
