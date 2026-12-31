module
public import Proofs.Bounds.Strip

/-! Use differences across all tangential reflection axes on the half-period.
The threshold below is exact, including the factor two in the angular frequency. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff

namespace Short
variable {V : Line} {W f g : Field} {B T : ℝ}

lemma compare (hV : IsUpper V) (ht : 0 < T)
    (hgap : 2*B-2*V 0 < (tau/T)^2) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hp : ∀ x, 0 < f x ∧ f x ≤ B) (hq : ∀ x, 0 < g x ∧ g x ≤ B)
    (he : ∀ x, -lap f x + 2 * V x.2 * f x = f x ^ 2)
    (he' : ∀ x, -lap g x + 2 * V x.2 * g x = g x ^ 2)
    (h : ∀ x : Pt, x.1 = 0 ∨ x.1 = T/2 → f x = g x) :
    ∀ x ∈ strip 0 (T/2), f x ≤ g x := by
  let A := max 0 (2*B-2*V 0)
  have ht' : A < (tau/T)^2 := max_lt (sq_pos_of_pos (div_pos tau_pos ht)) hgap
  have hB := (hp 0).1.le.trans (hp 0).2
  intro y hy
  refine sub_nonpos.mp (nonpos (f := f-g) (hf.sub hg) ht (le_max_left _ _) ht' hB
    (fun x => (sub_le_self _ (hq x).1.le).trans (hp x).2)
    (fun x hx => sub_nonpos.mpr (h x hx).le) ?_ y hy)
  intro x hx
  have hm : -A ≤ 2*V x.2-f x-g x := by
    unfold A
    linarith [le_max_right (0:ℝ) (2*B-2*V 0), (hp x).2, (hq x).2,hV.minimum x.2]
  rw [lap_sub hf.contDiffAt hg.contDiffAt]
  exact (mul_le_mul_of_nonneg_right hm hx.le).trans (by
    rw [Pi.sub_apply]; nlinarith [he x,he' x])

lemma reflect (hV : IsUpper V) (hw : PositiveCell V W) (hb : ∀ x, W x ≤ B)
    (ht : 0 < T) (hgap : 2*B-2*V 0 < (tau/T)^2) (hp : Period W T)
    (s z t : ℝ) (h : t ∈ Icc 0 (T/2)) : W (s,t+z) = W (s,-t+z) := by
  let f (a : ℝ) := affineX (swapField W) a z
  have hs (a) : ContDiff ℝ 2 (f a) := smooth_affineX (smooth_swap hw.1.1) _ _
  have hq (a) (x) : 0 < f a x ∧ f a x ≤ B := ⟨hw.2.2 _,hb _⟩
  have he {a : ℝ} (ha : a^2 = 1) (x : Pt) :
      -lap (f a) x + 2*V x.2*f a x = (f a x)^2 := by
    unfold f
    rw [lap_affineX (smooth_swap hw.1.1) ha,lap_swap]
    exact hw.1.2 _
  have hz (x : Pt) (hx : x.1 = 0 ∨ x.1 = T/2) : f 1 x = f (-1) x := by
    simp only [f,affineX,swapField,one_mul,neg_one_mul]
    rcases hx with hx|hx
    · simp [hx]
    rw [show x.1 + z = (-x.1+z)+T by linarith]
    exact congrFun hp (x.2,-x.1+z)
  have h1 := he (by norm_num : (1:ℝ)^2 = 1)
  have h2 := he (by norm_num : (-1:ℝ)^2 = 1)
  have hx : (t,s) ∈ strip 0 (T/2) := h
  have hh := le_antisymm (compare hV ht hgap (hs _) (hs _) (hq _) (hq _) h1 h2 hz _ hx)
    (compare hV ht hgap (hs _) (hs _) (hq _) (hq _) h2 h1 (fun x hx => (hz x hx).symm) _ hx)
  simpa only [f,affineX,swapField,one_mul,neg_one_mul] using hh

end Short

lemma not_varies_of_dy {f : Field} (hf : Differentiable ℝ f) (h : dy f = 0) :
    ¬ Varies f := by
  rintro ⟨s,z,t,hn⟩
  exact hn (is_const_of_deriv_eq_zero (f := fun a => f (s,a))
    (fun a => (slice_y hf (s,a)).differentiableAt) (fun a => congrFun h (s,a)) z t)

theorem PositiveCell.short_period {V : Line} {W : Field} {B T : ℝ}
    (hw : PositiveCell V W) (hV : IsUpper V) (hb : ∀ x, W x ≤ B)
    (ht : 0 < T) (hgap : 2*B-2*V 0 < (tau/T)^2) (hp : Period W T) : ¬ Varies W := by
  have hd := hw.1.1.differentiable (by decide)
  apply not_varies_of_dy hd
  funext ⟨s,z⟩
  have he : (fun t => W (s,t+z)) =ᶠ[𝓝 (0:ℝ)] (fun t => W (s,-t+z)) := by
    filter_upwards [Ioo_mem_nhds (show -(T/2) < 0 by linarith) (show 0 < T/2 by positivity)]
      with t ht'
    rcases le_total 0 t with h|h
    · exact Short.reflect hV hw hb ht hgap hp s z t ⟨h,ht'.2.le⟩
    simpa using (Short.reflect hV hw hb ht hgap hp s z (-t)
      ⟨neg_nonneg.mpr h,by linarith [ht'.1]⟩).symm
  have h1 : HasDerivAt (fun t => W (s,t+z)) (dy W (s,z)) 0 := by
    simpa using! (slice_y hd (s,0+z)).comp_of_eq (0:ℝ) ((hasDerivAt_id' _).add_const z) rfl
  have h2 : HasDerivAt (fun t => W (s,-t+z)) (-dy W (s,z)) 0 := by
    simpa using! (slice_y hd (s,-0+z)).comp_of_eq (0:ℝ) ((hasDerivAt_id' _).neg.add_const z) rfl
  change dy W (s,z) = 0
  linarith [h1.unique (h2.congr_of_eventuallyEq he)]

theorem Matched.short_period {V : Line} {U : Field} {B T : ℝ}
    (hu : Matched U) (hV : IsUpper V)
    (hb : ∀ W, PositiveCell V W → supAbs univ W ≤ B)
    (ht : 0 < T) (hgap : 2*B-2*V 0 < (tau/T)^2) (hp : Period U T) : ¬ Varies U := by
  rintro ⟨s,z,t,hne⟩
  have he : Matched (liftLine V - (liftLine V - U)) := by simpa
  rcases (hV.matched.reduction (fun x => (hV.pos x).le) _).mp he with hz|hw
  · rw [← sub_eq_zero.mp hz] at hne
    exact hne rfl
  have hp' : Period (liftLine V - U) T := by
    change liftLine V - shift U T = _
    rw [show shift U T = U from hp]
  exact hw.short_period hV (fun x => (le_abs_self _).trans
    ((hw.2.1.le_sup x).trans (hb _ hw))) ht hgap hp' ⟨s,z,t,fun h => hne (sub_right_inj.mp h)⟩

end Tangential

