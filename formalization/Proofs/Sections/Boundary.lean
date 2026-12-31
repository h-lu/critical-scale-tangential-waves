module
public import Proofs.Sections.Profiles

/-! Passing the ordered comparison to coincident sections via repeated
mean value inequalities, with the axis handled by closure. -/
@[expose] public noncomputable section
namespace Tangential.Sections
open Set Filter
open scoped Topology ContDiff
variable {S : Set ℝ} {W u : Field} {s t z w a b : ℝ} {p q : Line}

def arbitrarily (p : Line) : Prop := ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo 0 ε, 0 ≤ p t
lemma arbitrarily.of_eventually (h : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ p t) : arbitrarily p := by
  intro ε hε
  obtain ⟨t,ht,hp⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hε)).and h).exists
  exact ⟨t,ht,hp⟩

lemma arbitrarily.next (h : arbitrarily p) (h0 : p 0 = 0)
    (hd : ∀ t, HasDerivAt p (q t) t) : arbitrarily q := by
  intro ε hε
  obtain ⟨t,ht,hp⟩ := h _ hε
  obtain ⟨z,hz,he⟩ := mv_step (fun t _ => hd t) ht.1
  rw [h0,sub_zero,sub_zero] at he
  exact ⟨z,⟨hz.1,hz.2.trans ht.2⟩,nonneg_of_mul_nonneg_right (hp.trans_eq he) ht.1⟩

lemma arbitrarily.at_zero (h : arbitrarily p) (hc : Continuous p) : 0 ≤ p 0 := by
  by_contra! hn
  have hh := (hc.continuousAt (x := 0)).eventually (gt_mem_nhds hn)
  obtain ⟨ε,hε,h₁⟩ := (nhdsGT_basis 0).eventually_iff.mp (hh.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,hp⟩ := h _ hε
  exact hp.not_gt (h₁ ht)

def combo (s t a b : ℝ) (u : Field) : Line := fun z => a*u (t,z) - b*u (s,z)
lemma combo_deriv (hu : Axial u) (s t a b z : ℝ) :
    HasDerivAt (combo s t a b u) (combo s t a b (dy u) z) z :=
  ((slice_y hu.diff (t,z)).const_mul a).fun_sub ((slice_y hu.diff (s,z)).const_mul b)
lemma combo_cont (hu : Axial u) (s t a b : ℝ) : Continuous (combo s t a b u) :=
  continuous_iff_continuousAt.mpr fun _ => (combo_deriv hu _ _ _ _ _).continuousAt

lemma combo_second (hu : Axial u) (h : arbitrarily (combo s t a b u))
    (h0 : combo s t a b u 0 = 0) (h1 : combo s t a b (dy u) 0 = 0) :
    0 ≤ combo s t a b (dy (dy u)) 0 :=
  ((h.next h0 (combo_deriv hu _ _ _ _)).next h1
    (combo_deriv hu.dy _ _ _ _)).at_zero (combo_cont hu.dy.dy _ _ _ _)

lemma combo_third (hu : Axial u) (h : arbitrarily (combo s t a b u))
    (h0 : combo s t a b u 0 = 0) (h1 : combo s t a b (dy u) 0 = 0)
    (h2 : combo s t a b (dy (dy u)) 0 = 0) :
    0 ≤ combo s t a b (dy (dy (dy u))) 0 :=
  combo_second hu.dy (h.next h0 (combo_deriv hu _ _ _ _)) h1 h2

def OrderedProduct (S : Set ℝ) (u : Field) :=
  ∀ x ∈ box S ×ˢ box S, x ∈ ordered true → Q u u x ≤ P u u x

lemma Ray.near (h : Ray S) : interior S ∈ 𝓝[>] (0:ℝ) := by
  rcases h with rfl|⟨b,h,rfl⟩
  · rw [interior_Ici]; exact self_mem_nhdsWithin
  rw [interior_Icc]; exact Ioo_mem_nhdsGT h

lemma OrderedProduct.axis (h : OrderedProduct S u) (hu : Axial u)
    (hs : 0 ≤ s) (ht : s < t) (hz : z ∈ interior S) (hw : w ∈ interior S) (hzw : z < w) :
    u (s,w)*u (t,z) ≤ u (s,z)*u (t,w) := by
  rcases hs.eq_or_lt with rfl|hs
  · have hc := hu.smooth.continuous
    have hm (v : ℝ) : Continuous (fun b => u (b,v)) := hc.comp (continuous_id.prodMk continuous_const)
    refine le_of_tendsto_of_tendsto
      (((hm w).continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul_const _)
      (((hm z).continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul_const _) ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with b hb
    exact h ((b,z),(t,w)) ⟨⟨hb.1,hz⟩,ht,hw⟩ ⟨hb.2,hzw⟩
  exact h ((s,z),(t,w)) ⟨⟨hs,hz⟩,hs.trans ht,hw⟩ ⟨ht,hzw⟩

lemma OrderedProduct.near (h : OrderedProduct S u) (hu : Axial u) (hS : Ray S)
    (hs : 0 ≤ s) (ht : s < t) (hw : w ∈ interior S) (hw' : 0 < w) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), u (s,w)*u (t,z) ≤ u (s,z)*u (t,w) := by
  filter_upwards [hS.near,Ioo_mem_nhdsGT hw'] with z hz hzw
  exact h.axis hu hs ht hz hw hzw.2

end Tangential.Sections

