module
public import Proofs.Plane.Reflect

/-! The good positions form a relatively open and closed subset of the
positive half-axis. Away from the moving plane the strict potential gap
absorbs small positive errors. Near the plane use the narrow strip lemma. -/
public noncomputable section
namespace Tangential.Moving
open Filter Set
open scoped Topology

variable {V : Line} {W : Field} {a b B d : ℝ}
variable (h : PositiveCell V W) (hV : IsUpper V)
include h hV

lemma rough (hB : ∀ x, W x ≤ B) (ha : 0 < a)
    (x : Pt) (hx : x ∈ right a) (he : 0 < err W a x) :
    -(2*B)*err W a x ≤ lap (err W a) x := by
  have ht : a < x.1 := (show a ≤ x.1 from hx).lt_of_ne (fun hh => he.ne' (err_zero W _ _ hh.symm))
  have hg := gap_pos hV ha ht
  rw [lap_err h]
  exact (mul_le_mul_of_nonneg_right
    (show -(2*B) ≤ 2*V x.1-W x-W (ref a x) by
      linarith [hB x,hB (ref a x),hV.pos x.1]) he.le).trans
    (le_add_of_nonneg_right (mul_nonneg (by linarith) (h.2.2 _).le))

lemma far (hB : ∀ x, W x ≤ B) (hb : 0 < b) (ha : b ≤ a)
    (hd : 0 < d) (hd' : d ≤ b) {x : Pt} (hx : x ∈ right (a+d))
    (he : 0 < err W a x) (h1 : err W a x ≤ V 0 / 2)
    (h2 : (2*B + V 0/2)*err W a x ≤ (deriv V b*d)*V 0) :
    V 0/2 * err W a x ≤ lap (err W a) x := by
  have hh := gap hV hb ha hd hd' (x := x) hx
  have hp := mul_pos (hV.increasing b hb) hd
  rw [lap_err h]
  rcases le_total (W (ref a x)) (V 0/2) with hw|hw
  · have hc : V 0/2 ≤ 2*V x.1-W x-W (ref a x) := by
      rw [err_eq] at h1
      linarith [hV.minimum x.1]
    exact (mul_le_mul_of_nonneg_right hc he.le).trans
      (le_add_of_nonneg_right (mul_nonneg (by linarith) (h.2.2 _).le))
  · have hc : -(2*B) ≤ 2*V x.1-W x-W (ref a x) := by
      linarith [hB x,hB (ref a x),hV.pos x.1]
    have hm := mul_le_mul hh hw (by linarith [hV.pos 0]) (hp.le.trans hh)
    nlinarith [mul_le_mul_of_nonneg_right hc he.le]

lemma good_interior (ha : 0 < a) (hg : a ∈ good W) : a ∈ interior (good W) := by
  obtain ⟨B,hM⟩ := h.2.1
  have hB : ∀ x, W x ≤ B := fun x => (le_abs_self _).trans (hM _ trivial)
  have hp : 0 < B := (h.2.2 0).trans_le (hB _)
  let b := a/2
  have hb : 0 < b := by unfold b; positivity
  let d := min b (Real.sqrt ((1/4)/(2*B)))
  have hd : 0 < d := lt_min hb (by positivity)
  have hdb : d ≤ b := min_le_left _ _
  have hcd : 2*B*d^2 ≤ 1/4 := by
    have hs : d^2 ≤ (1/4)/(2*B) := (Real.le_sqrt hd.le (by positivity)).mp (min_le_right _ _)
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*B)).mp hs
  obtain ⟨L,hL,hl⟩ := h.normal_lipschitz hV
  let E := fun t : ℝ => L * |2*a-2*t|
  have hc : Continuous E := by unfold E; fun_prop
  have hm := hV.pos 0
  have h1 : E a < V 0 / 2 := by simp [E,hm]
  have h2 : (2*B + V 0/2)*E a < (deriv V b*d)*V 0 := by
    have hh := hV.increasing b hb
    simp only [E,sub_self,abs_zero,mul_zero]
    positivity
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [eventually_gt_nhds (show b < a by unfold b; linarith),
    eventually_gt_nhds (show a-d < a by linarith),
    hc.continuousAt.eventually (gt_mem_nhds h1),
    (continuous_const.mul hc).continuousAt.eventually (gt_mem_nhds h2)] with t ht ht' he he'
  refine Narrow.nonpos (err_reg h t) hd (by positivity : 0 < 2*B) hcd
    ⟨B,fun x _ => err_bound h hB _ x⟩ (fun x hx => (err_zero W _ x hx).le)
    (rough h hV hB (hb.trans ht)) (by positivity : 0 < V 0/2) ?_
  intro x hx hpos
  have hs : a ≤ x.1 := by change t+d ≤ x.1 at hx; linarith
  have hw : err W t x ≤ E t := by
    have hgood := hg x hs
    rw [err_eq] at hgood
    have hl' := hl (2*a-x.1) (2*t-x.1) x.2
    rw [sub_sub_sub_cancel_right] at hl'
    rw [err_eq]
    exact (sub_le_sub (sub_nonpos.mp hgood) le_rfl).trans ((le_abs_self _).trans hl')
  exact far h hV hB hb ht.le hd hdb hx hpos (hw.trans he.le)
    ((mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*B+V 0/2)).trans he'.le)

theorem all_good : Ici (0:ℝ) ⊆ good W := by
  obtain ⟨B,hM⟩ := h.2.1
  have hB : ∀ x, W x ≤ B := fun x => (le_abs_self _).trans (hM _ trivial)
  have hp : 0 < B+1 := by linarith [h.2.2 0,hB 0]
  have hi := initial h hV hB (le_refl (B+1))
  have hc := good_closed h.1.1.continuous
  have ho : Ioi (0:ℝ) ⊆ interior (good W) := by
    apply isPreconnected_Ioi.subset_left_of_subset_union isOpen_interior hc.isOpen_compl
      (disjoint_left.mpr (fun _ hx hn => hn (interior_subset hx))) ?_
      ⟨B+1,hp,good_interior h hV hp hi⟩
    intro a ha
    by_cases h' : a ∈ good W
    · exact Or.inl (good_interior h hV ha h')
    exact Or.inr h'
  rw [← closure_Ioi]
  exact closure_minimal (ho.trans interior_subset) hc

end Tangential.Moving

