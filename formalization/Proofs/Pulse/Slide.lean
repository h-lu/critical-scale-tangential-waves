module
public import Proofs.Pulse.Reflect

/-! A last reflection plane exists. Any failure to advance a strict
comparison is confined to one compact set away from a narrow strip. -/
public noncomputable section
namespace Tangential.SlideZ
open Set Filter Moving
open scoped Topology ContDiff
variable {W : Field} {V : Line} {a : ℝ}
variable (hw : PositiveCell V W) (hV : IsUpper V) (hd : Decays W)
include hw hV

lemma compact_gap {d R : ℝ} (hd' : 0 < d)
    (hs : ∀ x : Pt, a < x.1 → error W a x < 0) :
    ∀ᶠ t in 𝓝 a, ∀ x ∈ right (t+d), mag (x.2,x.1) ≤ R → error W t x ≤ 0 := by
  let K := right (a+d/2) ∩ {x | rad2 0 x ≤ R^2}
  have hc : IsCompact K := (compact_rad2 _ _).inter_left (closed_right _)
  have hm : ∃ m : ℝ, m < 0 ∧ ∀ x ∈ K, error W a x ≤ m := by
    rcases K.eq_empty_or_nonempty with h|h
    · exact ⟨-1,by norm_num,by simp [h]⟩
    obtain ⟨p,hp,hmax⟩ := hc.exists_isMaxOn h (reg hw a).continuous.continuousOn
    have ha : a+d/2 ≤ p.1 := hp.1
    exact ⟨_,hs p (by linarith),fun _ hx => hmax hx⟩
  obtain ⟨m,hm,h⟩ := hm
  obtain ⟨L,_,hL⟩ := hw.tangent_lipschitz hV
  have he : Continuous (fun t : ℝ => L * |2*a-2*t|) := by fun_prop
  have hn : L * |2*a-2*a| < -m := by simpa using hm
  filter_upwards [eventually_gt_nhds (show a-d/2 < a by linarith),
    he.continuousAt.eventually (gt_mem_nhds hn)] with t ht hl
  intro x hx hx'
  have hx1 : t+d ≤ x.1 := hx
  have hx2 : x ∈ K := by
    refine ⟨show a+d/2 ≤ x.1 by linarith,?_⟩
    have h2 := pow_le_pow_left₀ (show 0 ≤ mag (x.2,x.1) from Real.sqrt_nonneg _) hx' 2
    change rad2 0 x ≤ R^2
    simpa [mag_sq,rad2,add_comm] using h2
  have hh := h x hx2
  have hh' := hL x.2 (2*a-x.1) (2*t-x.1)
  rw [sub_sub_sub_cancel_right] at hh'
  rw [value] at hh ⊢
  change L * |2*a-2*t| < -m at hl
  linarith [(abs_le.mp hh').2]

include hd
lemma interior_strict (hs : ∀ x : Pt, a < x.1 → error W a x < 0) :
    a ∈ interior (good (swapField W)) := by
  let C := 2*supAbs univ W
  have hp : 0 < C := mul_pos (by norm_num) hw.sup_pos
  let d := Real.sqrt ((1/4)/C)
  have hd' : 0 < d := by unfold d; positivity
  have hd2 : C*d^2 ≤ 1/4 := by
    rw [show d^2 = (1/4)/C from Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne']
  obtain ⟨R,hR⟩ := hd _ (half_pos (hV.pos 0))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [compact_gap hw hV (R := R) hd' hs] with t ht
  refine Narrow.nonpos (f := error W t) (reg hw t) hd' hp hd2 ⟨_,fun x _ => bound hw t x⟩
    (fun x hx => (edge W _ x hx).le) ?_ (hV.pos 0) ?_
  · intro x _ hx
    rw [eq hw]
    apply mul_le_mul_of_nonneg_right _ hx.le
    have hb (y : Pt) := (le_abs_self _).trans (hw.2.1.le_sup y)
    unfold coeff C
    linarith [hV.pos x.2,hb (x.2,x.1),hb (x.2,2*t-x.1)]
  · intro x hx he
    apply threshold hw hV _ _ he
    have hh : R < mag (x.2,x.1) := lt_of_not_ge (fun h => he.not_ge (ht x hx h))
    exact (le_abs_self _).trans (hR _ hh.le).le

omit hV in
lemma failure : (good (swapField W))ᶜ.Nonempty := by
  obtain ⟨R,hR⟩ := hd _ (hw.2.2 (0,0))
  let a := -(|R|+1)
  have ha : a < 0 := by unfold a; have := abs_nonneg R; linarith
  refine ⟨a,fun hg => ?_⟩
  have hh : error W a (0,0) ≤ 0 := hg (0,0) ha.le
  have ht : R ≤ mag (0,2*a) := by
    refine le_trans ?_ (snd_le_mag _)
    change R ≤ |2*a|
    linarith [neg_le_abs (2*a),le_abs_self R,show a = -(|R|+1) from rfl,abs_nonneg R]
  have hp := hR (0,2*a) ht
  rw [value] at hh
  simp only [sub_zero] at hh
  linarith [le_abs_self (W (0,2*a))]

theorem last :
    ∃ a, (∀ s z, W (s,z) = W (s,2*a-z)) ∧ Ici a ⊆ good (swapField W) := by
  let G := good (swapField W)
  obtain ⟨R,hR⟩ := hd _ (half_pos (hV.pos 0))
  have hb : BddAbove Gᶜ := ⟨R,fun _ hx => le_of_not_gt fun h =>
    hx (initial hw hV hR h.le)⟩
  let a := sSup Gᶜ
  have hG : Ioi a ⊆ G := by
    intro t ht
    exact not_not.mp fun hn => (mem_Ioi.mp ht).not_ge (le_csSup hb hn)
  have hc : IsClosed G := good_closed (smooth_swap hw.1.1).continuous
  have hg : Ici a ⊆ G := by rw [← closure_Ioi]; exact closure_minimal hG hc
  refine ⟨a,?_,hg⟩
  rcases alternative hw hV (hg self_mem_Ici) with h|h
  · exact h
  have hi : a ∈ interior G := interior_strict hw hV hd h
  have hm : a ∈ closure Gᶜ := csSup_mem_closure (failure hw hd) hb
  rw [closure_compl] at hm
  exact (hm hi).elim

end Tangential.SlideZ

