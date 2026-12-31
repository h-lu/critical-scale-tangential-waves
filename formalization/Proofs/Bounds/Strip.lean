module
public import Proofs.ReductionFull

/-! Sharp strip comparison below the transverse Dirichlet frequency. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff

lemma tau_pos : 0 < tau := mul_pos (by norm_num) Real.pi_pos

namespace Short
def barrier (T k : ℝ) : Line := fun t => Real.cos (k*(t-T/4))

lemma dbar (T k t : ℝ) :
    HasDerivAt (barrier T k) (-Real.sin (k*(t-T/4))*k) t := by
  unfold barrier; simpa using (((hasDerivAt_id' t).sub_const (T/4)).const_mul k).cos

lemma lap_bar (T k : ℝ) (x : Pt) :
    lap (liftLine (barrier T k)) x = -k^2 * barrier T k x.1 := by
  rw [lap_line,show deriv (barrier T k) =
    fun t => -Real.sin (k*(t-T/4))*k from funext fun t => (dbar _ _ t).deriv]
  have h := (((((hasDerivAt_id' x.1).sub_const (T/4)).const_mul k).sin).neg).mul_const k
  exact h.deriv.trans (by unfold barrier; ring)

variable {T k A B : ℝ} {f : Field}

lemma positive (hT : 0 < T) (hk : 0 < k) (h : k < tau/T) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ strip 0 (T/2), c ≤ barrier T k x.1 := by
  obtain ⟨t,ht,hs⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by positivity : 0 ≤ T/2))
    (show Continuous (barrier T k) by unfold barrier; fun_prop).continuousOn
  refine ⟨_, Real.cos_pos_of_mem_Ioo (x := k*(t-T/4)) ?_,fun x hx => hs (a := x.1) hx⟩
  rw [lt_div_iff₀ hT,tau] at h
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ht.1 hk.le,
    mul_le_mul_of_nonneg_left ht.2 hk.le]

lemma nonpos (hf : ContDiff ℝ 2 f) (hT : 0 < T) (hA : 0 ≤ A)
    (hs : A < (tau/T)^2) (hB : 0 ≤ B) (hb : ∀ x, f x ≤ B)
    (hz : ∀ x : Pt, x.1 = 0 ∨ x.1 = T/2 → f x ≤ 0)
    (he : ∀ x, 0 < f x → -A*f x ≤ lap f x) :
    ∀ x ∈ strip 0 (T/2), f x ≤ 0 := by
  obtain ⟨k,hk₁,hk₂⟩ := exists_between ((Real.sqrt_lt' (div_pos tau_pos hT)).mpr hs)
  have hk := lt_of_le_of_lt (Real.sqrt_nonneg _) hk₁
  have hk' := (Real.sqrt_lt' hk).mp hk₁
  obtain ⟨c,hc,hc'⟩ := positive hT hk hk₂
  let S := strip 0 (T/2)
  let g := liftLine (barrier T k)
  have hg : ContDiff ℝ 2 g := contDiff_line (by unfold barrier; fun_prop)
  have hp (x) (hx : x ∈ S) : 0 < g x := hc.trans_le (hc' x hx)
  intro y hy
  by_contra! hy'
  let m := sSup ((f/g) '' S)
  have hbd : BddAbove ((f/g) '' S) := by
    refine ⟨B/c,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact div_le_div₀ hB (hb x) hc (hc' _ hx)
  have hle (x) (hx : x ∈ S) : f x ≤ m*g x :=
    (div_le_iff₀ (hp x hx)).mp (le_csSup hbd (mem_image_of_mem _ hx))
  have hm : 0 < m := pos_of_mul_pos_left (hy'.trans_le (hle y hy)) (hp y hy).le
  have hk2 : 0 < k^2 := by positivity
  have hlt : A*m/k^2 < m := (div_lt_iff₀ hk2).mpr (by nlinarith)
  obtain ⟨b,hb₁,hb₂⟩ := exists_between hlt
  have hb' : 0 < b := lt_of_le_of_lt (by positivity) hb₁
  have hba : 0 < b*k^2-A*m := sub_pos.mpr ((div_lt_iff₀ hk2).mp hb₁)
  have hbg : ContDiff ℝ 2 (b • g) := hg.const_smul b
  have hall : ∀ x ∈ S, (f-b • g) x ≤ 0 := by
    refine compare_nonpos (closed_strip _ _) (hf.sub hbg).continuous.continuousOn
      (fun _ _ => (hf.sub hbg).contDiffAt) ⟨B,?_⟩ ?_ ?_
    · exact fun x hx => (sub_le_self _ (mul_pos hb' (hp x hx)).le).trans (hb x)
    · intro x hx hn
      refine sub_nonpos.mpr ((hz _ ?_).trans (mul_pos hb' (hp x hx)).le)
      exact or_iff_not_imp_left.mpr fun h => hx.2.eq_or_lt.resolve_right
        (fun r => hn (in_strip (hx.1.lt_of_ne (Ne.symm h)) r))
    · intro a ha
      refine ⟨(b*k^2-A*m)*c,mul_pos hba hc,fun x hx hx' => ?_⟩
      have hxs : x ∈ S := interior_subset hx
      have h1 : 0 < f x := by
        change a ≤ f x - b*g x at hx'
        linarith [mul_pos hb' (hp _ hxs)]
      have h2 := he x h1
      have h3 := mul_le_mul_of_nonneg_left (hle x hxs) hA
      have h4 := mul_le_mul_of_nonneg_left (show c ≤ g x from hc' x hxs) hba.le
      rw [lap_sub hf.contDiffAt hbg.contDiffAt,lap_smul,Pi.smul_apply,smul_eq_mul,
        show lap g x = -k^2 * g x from lap_bar _ _ _]
      linarith
  refine hb₂.not_ge (csSup_le ⟨_,mem_image_of_mem _ hy⟩ ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact (div_le_iff₀ (hp x hx)).mpr (sub_nonpos.mp (hall x hx))

end Short
end Tangential

