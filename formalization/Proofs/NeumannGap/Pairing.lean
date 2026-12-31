module
public import Proofs.NeumannGap.Direction

/-! A strictly positive truncated pairing with any increasing quotient. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

variable {f k U R : Line} {l a : ℝ}

def Ordered (f : Line) := ∀ ⦃x y : ℝ⦄, 0 ≤ x → x < y → 0 < f x → 0 ≤ f y

lemma Obstruction.positive (h : Obstruction U k f l a) (hk : Regular k) (hp : ∀ x, 0 < k x) :
    ∃ x, 0 ≤ x ∧ 0 < f x := by
  by_contra! hn
  have ha (s : ℝ) : f s ≤ 0 := by
    rcases le_total 0 s with hs|hs
    · exact hn s hs
    rw [← h.reg.even s]
    exact hn _ (neg_nonneg.mpr hs)
  have hi : Integrable (fun s => k s * f s) := hk.size.mass.integrable_mul h.reg.size.mass
  have hh : (∫ s, -(k s * f s)) = 0 := by
    rw [integral_neg,Rank.even_integral hi (by intro s; rw [hk.even,h.reg.even]),h.orth]
    ring
  have he := (integral_eq_zero_iff_of_nonneg_ae (f:=fun s => -(k s * f s))
    (Eventually.of_forall (fun s => neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (hp s).le (ha s)))) hi.neg).mp hh
  have hf : f =ᵐ[volume] 0 := by
    filter_upwards [he] with s hs
    exact (mul_eq_zero.mp (neg_eq_zero.mp hs)).resolve_left (hp s).ne'
  exact h.ne ((h.reg.diff.continuous.ae_eq_iff_eq volume continuous_zero).mp hf)

lemma Ordered.split (h : Ordered f) (hc : Continuous f) (hp : ∃ x, 0 ≤ x ∧ 0 < f x) :
    ∃ r, 0 ≤ r ∧ (∀ x ∈ Ico 0 r, f x ≤ 0) ∧ (∀ x ∈ Ioi r, 0 ≤ f x) ∧
      ∃ x, r < x ∧ 0 < f x := by
  let S := {s | 0 ≤ s ∧ 0 < f s}
  have hn : S.Nonempty := hp
  have hb : BddBelow S := ⟨0,fun _ hs => hs.1⟩
  refine ⟨sInf S,le_csInf hn (fun _ hs => hs.1),?_,?_,?_⟩
  · intro x hx
    exact le_of_not_gt (fun hh => hx.2.not_ge (csInf_le hb ⟨hx.1,hh⟩))
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := exists_lt_of_csInf_lt hn hy
    exact h hx.1 hxy hx.2
  obtain ⟨x,hx,hg⟩ := hp
  have ht := (hc.continuousAt (x:=x)).eventually (lt_mem_nhds hg)
  obtain ⟨y,hy,hh⟩ := ((show ∀ᶠ s in 𝓝[>] x, x < s from self_mem_nhdsWithin).and
    (ht.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨y,(csInf_le hb (show x ∈ S from ⟨hx,hg⟩)).trans_lt hy,hh⟩

def excess (f k R : Line) (c : ℝ) : Line := fun x => k x * f x * (R x - c)

lemma strict_pair (h : Ordered f) (hc : Continuous f) (hf : ∃ x, 0 ≤ x ∧ 0 < f x)
    (hk : Continuous k) (hp : ∀ x, 0 < k x) (hr : Continuous R) (hm : StrictMonoOn R (Ici 0)) :
    ∃ c δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, δ ≤ ∫ x in (0:ℝ)..t, excess f k R c x := by
  obtain ⟨r,hr₀,ha,hb,y,hy,hf'⟩ := h.split hc hf
  let g := excess f k R (R r)
  have hg : Continuous g := (hk.mul hc).mul (hr.sub continuous_const)
  have hn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ g s := by
    unfold g excess
    rcases lt_trichotomy s r with h|h|h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (hp s).le (ha s ⟨hs,h⟩))
        (sub_nonpos.mpr (hm hs hr₀ h).le)
    · rw [h,sub_self,mul_zero]
    exact mul_nonneg (mul_nonneg (hp s).le (hb s h)) (sub_nonneg.mpr (hm hr₀ hs h).le)
  have hy₀ := hr₀.trans_lt hy
  have hp' : 0 < g y := mul_pos (mul_pos (hp y) hf') (sub_pos.mpr (hm hr₀ hy₀.le hy))
  have hi : 0 < ∫ s in (0:ℝ)..y, g s := intervalIntegral.integral_pos hy₀
    hg.continuousOn (fun s hs => hn s hs.1.le) ⟨y,right_mem_Icc.mpr hy₀.le,hp'⟩
  refine ⟨R r,_,hi,?_⟩
  filter_upwards [eventually_ge_atTop y] with t ht
  change _ ≤ ∫ s in (0:ℝ)..t, g s
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 y) (hg.intervalIntegrable y t)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht fun u hu => hn u (hy₀.le.trans hu.1))

end Tangential.NeumannGap

