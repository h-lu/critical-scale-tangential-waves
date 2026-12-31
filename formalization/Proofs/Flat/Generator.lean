module
public import Proofs.Flat.Test

/-! The infinitesimal generator of horizontal shifts is the R2
distributional derivative on the open half-plane. -/
@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
variable {u v : M}

def Der (u v : M) := ∀ t : ℝ, HasDerivAt (fun s => T s u) (T t v) t

lemma Der.zero (h : Der u v) : HasDerivAt (fun s => T s u) v 0 := by
  simpa only [T_zero] using h 0

lemma test_primitive (h : W opened (1,0) u v) (φ : Test D) (t : ℝ) :
    HasDerivAt (fun s => ⟪(testL φ).toLp _,T s u⟫) ⟪(testL φ).toLp _,T t v⟫ t := by
  have hf : testOn D (φ.val ∘ slide (-t)) := shifted_test φ.property (-t)
  have he := (w_iff opened (loc (Lp.memLp u)) (loc (Lp.memLp v))).mp h _ hf
  simp only [← dx_eq (hf.1.differentiable (by simp) _),dx_slide,Function.comp_apply] at he
  have hh := test_deriv u φ t
  rw [test_pair v]
  simpa only [mul_comm] using (show HasDerivAt (fun s => ⟪(testL φ).toLp _,T s u⟫)
      (∫ p in D, v p*φ.val (slide (-t) p)) t by
    rw [he]; simpa only [mul_comm] using hh)

lemma fundamental (h : W opened (1,0) u v) (t : ℝ) :
    T t u - u = ∫ s in (0:ℝ)..t, T s v := by
  apply sub_eq_zero.mp
  apply test_total opened
  intro φ
  let e := (testL φ).toLp _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => test_primitive h φ s)
    ((continuous_const (y:=e) |>.inner (𝕜:=ℝ) (T_cont v)).intervalIntegrable 0 t)
  have hi := (innerSL ℝ e).intervalIntegral_comp_comm ((T_cont v).intervalIntegrable
    (μ:=volume) (0:ℝ) t)
  change (∫ s in (0:ℝ)..t, ⟪e,T s v⟫) = ⟪e,∫ s in (0:ℝ)..t,T s v⟫ at hi
  rw [T_zero] at he
  rw [inner_sub_right,inner_sub_right,← hi,he,sub_self]

lemma der_of_weak (h : W opened (1,0) u v) : Der u v := by
  have he : (fun s => T s u) = fun t => (∫ s in (0:ℝ)..t, T s v) + u :=
    funext fun t => sub_eq_iff_eq_add.mp (fundamental h t)
  intro t
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right ((T_cont v).intervalIntegrable _ _)
    ((T_cont v).stronglyMeasurableAtFilter _ _) (T_cont v).continuousAt).add_const _

lemma weak_of_deriv (h : HasDerivAt (fun s => T s u) v 0) : W opened (1,0) u v := by
  apply (w_iff opened (loc (Lp.memLp _)) (loc (Lp.memLp _))).mpr
  intro g hg
  let φ : Test D := ⟨g,hg⟩
  have hd := ((innerSL ℝ ((testL φ).toLp _)).hasFDerivAt.comp_hasDerivAt 0 h)
  have ht := hd.unique (test_deriv u φ 0)
  change ⟪(testL φ).toLp _,v⟫ = _ at ht
  rw [inner_eq (testL φ).coeFn_toLp EventuallyEq.rfl] at ht
  simp only [neg_zero,slide_zero,show φ.val = g from rfl,dx_eq (hg.1.differentiable (by simp) _)] at ht
  simpa only [mul_comm] using ht

lemma der_val (a : V) : Der (j a) (x a) :=
  der_of_weak ((weak_iff opened).mp (represents a).form.1).1

lemma Der.ibp {a b : M} (h : Der u v) (k : Der a b) : ⟪v,a⟫ = -⟪u,b⟫ := by
  have ht := (h.zero.inner (𝕜:=ℝ) k.zero)
  have he : (fun s => ⟪T s u,T s a⟫) = fun _ : ℝ => ⟪u,a⟫ :=
    funext fun s => (T s).inner_map_map _ _
  rw [he,T_zero,T_zero] at ht
  exact add_eq_zero_iff_eq_neg.mp ((add_comm ..).trans (ht.unique (hasDerivAt_const _ _)))

end Tangential.Wall.Flat
