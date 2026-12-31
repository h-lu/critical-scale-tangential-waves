module
public import Proofs.Bounds.Peak

/-! Uniform amplitude for the entire class of positive bounded elliptic
deficits, without assuming any periodicity, decay in the second coordinate,
or attainment of the supremum. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff
variable {V : Line} {W : Field}

lemma PositiveCell.strictAntiOn (hw : PositiveCell V W) (hV : IsUpper V) (z : ℝ) :
    StrictAntiOn (fun s => W (s,z)) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (hw.1.1.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  rw [interior_Ici]
  exact fun s hs => (hw.normal hV).2.2 s z hs

lemma PositiveCell.le_axis (hw : PositiveCell V W) (hV : IsUpper V) (s z : ℝ) :
    W (s,z) ≤ W (0,z) := by
  have h := (hw.strictAntiOn hV z).antitoneOn self_mem_Ici (abs_nonneg s) (abs_nonneg s)
  rcases le_total 0 s with hs|hs
  · rwa [abs_of_nonneg hs] at h
  rw [abs_of_nonpos hs] at h
  exact ((hw.normal hV).2.1 s z).ge.trans h

lemma PositiveCell.approx_peak (hw : PositiveCell V W) (hV : IsUpper V) {a : ℝ}
    (ha : a < supAbs univ W) : ∃ z, a < W (0,z) := by
  by_contra! h
  refine ha.not_ge (csSup_le (univ_nonempty.image _) ?_)
  rintro _ ⟨⟨s,z⟩,_,rfl⟩
  change |W (s,z)| ≤ a
  rw [abs_of_pos (hw.2.2 _)]
  exact (hw.le_axis hV s z).trans (h z)

lemma PositiveCell.bound (hw : PositiveCell V W) (x : Pt) :
    W x ≤ supAbs univ W := (le_abs_self _).trans (hw.2.1.le_sup _)

lemma PositiveCell.sup_pos (hw : PositiveCell V W) : 0 < supAbs univ W :=
  (hw.2.2 0).trans_le (hw.bound _)

theorem IsUpper.amplitude_cap (hV : IsUpper V) :
    ∃ B : ℝ, 0 < B ∧ ∀ W, PositiveCell V W → supAbs univ W ≤ B := by
  let K := 2*1+(2*V 2+1)+1
  let δ := (8*K)⁻¹
  have hv := hV.pos 2
  have hk : 0 < K := by unfold K; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1/2 := by
    unfold δ
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    unfold K; linarith
  have hd2 : δ*K ≤ 1/8 := by
    unfold δ
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  refine ⟨max 1 (256*(2*V 1+18)^2/δ^2),by positivity,fun W hw => ?_⟩
  let M := supAbs univ W
  rcases le_total M 1 with hm|hm
  · exact le_max_of_le_left hm
  apply le_max_of_le_right
  have hM := hw.sup_pos
  obtain ⟨z,hz⟩ := hw.approx_peak hV (show M/2 < M by unfold M; linarith)
  let r := Real.sqrt (M⁻¹)
  have hr : 0 < r := Real.sqrt_pos.mpr (inv_pos.mpr hM)
  have hr1 : r^2*M = 1 := by
    rw [show r^2 = M⁻¹ from Real.sq_sqrt (inv_pos.mpr hM).le,inv_mul_cancel₀ hM.ne']
  have hr2 : r ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg r)]
  have hf := hw.shift z
  have h0 : M/2 ≤ shift W z (0,0) := by simpa [shift] using hz.le
  have hp := Box.peak hV hf hm (fun x => hw.bound _) hr hr1 h0 hd1 hd2
  have hc := (Box.peak_cost hf.1.1.continuous (mul_pos hr hd)
    ((mul_le_of_le_one_left hd.le hr2).trans hd1) hM hp).trans (Box.local_bound hV hf)
  rw [le_div_iff₀ (by positivity)]
  change (2*(r*δ))^2*(M^2/256) ≤ _ at hc
  change M*δ^2 ≤ _
  linarith only [hc,congrArg (fun a => a*M*δ^2) hr1]

end Tangential

