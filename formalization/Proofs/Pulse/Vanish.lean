module
public import Proofs.Fourier.Lines

/-! Uniform continuity and finite mass imply uniform vanishing at infinity. -/
public noncomputable section
namespace Tangential
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
variable {f : Field} {V : Line}

lemma mag_sq (x : Pt) : mag x ^ 2 = x.1^2 + x.2^2 := by
  simp only [mag,dot2,← sq,Real.sq_sqrt (show 0 ≤ x.1^2 + x.2^2 by positivity)]

lemma fst_le_mag (x : Pt) : |x.1| ≤ mag x := by
  apply le_of_sq_le_sq _ (show 0 ≤ mag x from Real.sqrt_nonneg _)
  rw [mag_sq,sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
lemma snd_le_mag (x : Pt) : |x.2| ≤ mag x := by
  apply le_of_sq_le_sq _ (show 0 ≤ mag x from Real.sqrt_nonneg _)
  rw [mag_sq,sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)
lemma norm_le_mag (x : Pt) : ‖x‖ ≤ mag x := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (fst_le_mag x) (snd_le_mag x)
lemma mag_le_norm (x : Pt) : mag x ≤ 2*‖x‖ := by
  have h1 : |x.1| ≤ ‖x‖ := by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _
  have h2 : |x.2| ≤ ‖x‖ := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact le_max_right _ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mag_sq]
  nlinarith [sq_le_sq.mpr (h1.trans (le_abs_self _)),sq_le_sq.mpr (h2.trans (le_abs_self _))]

lemma decays_of_l2 (hf : UniformContinuous f) (hi : MemLp f 2) : Decays f := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hf (ε/2) (half_pos hε)
  let S := fun r : ℝ => {x : Pt | r ≤ ‖x‖}
  have he : (⋂ r, S r) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (lt_add_one ‖x‖).not_ge (mem_iInter.mp hx (‖x‖+1))
  have ht := tendsto_setIntegral_of_antitone
    (s := S) (fun _ => measurableSet_le measurable_const measurable_norm)
    (fun _ _ h _ hx => le_trans h hx) ⟨0,hi.integrable_sq.integrableOn⟩
  rw [he,setIntegral_empty] at ht
  have hm : 0 < volume.real (ball (0:Pt) δ) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr hδ)).ne'
      measure_ball_lt_top.ne
  obtain ⟨r,hr⟩ := (ht.eventually (gt_mem_nhds (show 0 < volume.real (ball (0:Pt) δ) *
    (ε/2)^2 from by positivity))).exists
  refine ⟨2*(r+δ),fun x hx => ?_⟩
  by_contra! h
  have hs : ball x δ ⊆ S r := by
    intro y hy
    rw [mem_ball,dist_comm,dist_eq_norm_sub] at hy
    change r ≤ ‖y‖
    linarith [norm_sub_norm_le x y,mag_le_norm x]
  have hh : ∀ y ∈ ball x δ, (ε/2)^2 ≤ f y ^ 2 := by
    intro y hy
    have hh := hd (mem_ball.mp hy)
    rw [Real.dist_eq,abs_sub_comm] at hh
    apply sq_le_sq.mpr
    rw [abs_of_pos (half_pos hε)]
    linarith [abs_sub_abs_le_abs_sub (f x) (f y)]
  have hh' := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      hi.integrable_sq.integrableOn measurableSet_ball hh
  rw [setIntegral_const,smul_eq_mul,Measure.real,Measure.addHaar_ball _ _ hδ.le,
    ← Measure.addHaar_ball volume (0:Pt) hδ.le] at hh'
  exact hr.not_ge (hh'.trans (setIntegral_mono_set hi.integrable_sq.integrableOn
    (Eventually.of_forall (fun y => sq_nonneg (f y))) (Eventually.of_forall fun _ => @hs _)))

lemma PositiveCell.tangent_lipschitz (h : PositiveCell V f) (hV : IsUpper V) :
    ∃ L : ℝ, 0 < L ∧ ∀ s z t : ℝ, |f (s,z)-f (s,t)| ≤ L * |z-t| := by
  have hh : NormalDecay (dy f) := NormalDecay.of_higher (h.higher hV 1).2.2
  obtain ⟨L,hL⟩ := hh.bounded
  have hp : 0 < L+1 := by linarith [(abs_nonneg _).trans (hL 0 trivial)]
  have aux (s z t : ℝ) (hst : t ≤ z) : |f (s,z)-f (s,t)| ≤ (L+1) * |z-t| := by
    rcases hst.eq_or_lt with rfl|hst
    · simp
    obtain ⟨r,_,he⟩ := mv_step (u := fun y => f (s,y)) (v := fun y => dy f (s,y))
      (fun y _ => slice_y (h.1.1.differentiable (by decide)) (s,y)) hst
    rw [he,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hL _ trivial).trans (lt_add_one _).le) (abs_nonneg _)
  refine ⟨L+1,hp,fun s z t => ?_⟩
  rcases le_total t z with ht|ht
  · exact aux _ _ _ ht
  rw [abs_sub_comm,abs_sub_comm z t]
  exact aux _ _ _ ht

lemma PositiveCell.uniformContinuous (h : PositiveCell V f) (hV : IsUpper V) :
    UniformContinuous f := by
  obtain ⟨B,hB,hb⟩ := h.normal_lipschitz hV
  obtain ⟨C,hC,hc⟩ := h.tangent_lipschitz hV
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  refine ⟨ε/(B+C),by positivity,fun x y hxy => ?_⟩
  rw [dist_eq_norm_sub,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
    Real.norm_eq_abs,lt_div_iff₀ (by positivity : 0 < B+C)] at hxy
  rw [Real.dist_eq]
  exact (abs_sub_le (f x) (f (y.1,x.2)) (f y)).trans_lt ((add_le_add
    (hb x.1 y.1 x.2) (hc y.1 x.2 y.2)).trans_lt (by
      rw [mul_comm,add_mul] at hxy
      exact lt_of_le_of_lt (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hB.le)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le)) hxy))

lemma Pulse.l2 (h : Pulse V f) (hV : IsUpper V) : MemLp f 2 := by
  have h0 : 0 < 2 * V 0 := by have := hV.pos 0; positivity
  apply (memLp_two_iff_integrable_sq h.1.1.1.continuous.aestronglyMeasurable).mpr
  apply (h.2.div_const (2*V 0)).mono' (h.1.1.1.continuous.pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),le_div_iff₀ h0,Pi.pow_apply]
  linarith [mul_le_mul_of_nonneg_right (hV.minimum x.1) (sq_nonneg (f x)),
    sq_nonneg (dx f x),sq_nonneg (dy f x)]

theorem Pulse.decays (h : Pulse V f) (hV : IsUpper V) : Decays f :=
  decays_of_l2 (h.1.uniformContinuous hV) (h.l2 hV)

end Tangential

