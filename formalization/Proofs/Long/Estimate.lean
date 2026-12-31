module
public import Proofs.Long.Center

/-! At large periods the boundary of a half-period strip controls a
normally decaying even chord field. For a periodic field the maximum
is always a local maximum on the plane, including at the seam. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {c : Cells} {D W Y : Field} {T ε : ℝ}

lemma Period.on_window (hp : Period D T) (ht : 0 < T) (p : Pt) :
    ∃ x ∈ window T, D p = D x := by
  obtain ⟨z,hz,he⟩ := (hp.fiber p.1).exists_mem_Ico ht p.2 (-(T/2))
  exact ⟨(p.1,z),abs_le.mpr ⟨hz.1,by linarith [hz.2]⟩,he⟩

lemma NormalDecay.window_peak (hd : NormalDecay D) (he : 0 ≤ ε)
    (hn : ¬Uniform (window T) D ε) :
    ∃ p ∈ window T, ε < |D p| ∧ ∀ x ∈ window T, |D x| ≤ |D p| := by
  unfold Uniform at hn
  push Not at hn
  obtain ⟨x,hx,hx'⟩ := hn
  obtain ⟨R,hR⟩ := hd.small_normal (he.trans_lt hx')
  have hs : |x.1| ≤ R := le_of_not_gt fun h => (hR x h.le).false
  have hk := (isCompact_Icc (a:=-R) (b:=R)).prod (isCompact_Icc (a:=-(T/2)) (b:=T/2))
  have hm : x ∈ Icc (-R) R ×ˢ Icc (-(T/2)) (T/2) := ⟨abs_le.mp hs,abs_le.mp hx⟩
  obtain ⟨p,hp,hmax⟩ := hk.exists_isMaxOn ⟨_,hm⟩ hd.1.abs.continuousOn
  have hh : |D x| ≤ |D p| := hmax hm
  refine ⟨p,abs_le.mpr hp.2,hx'.trans_le hh,fun y hy => ?_⟩
  rcases le_total |y.1| R with h|h
  · exact hmax ⟨abs_le.mp h,abs_le.mp hy⟩
  exact (hR _ h).le.trans hh

namespace Cells.Lines
variable (hc : c.Lines) (hq : c.PulseStatement)
include hc hq

theorem window_control :
    ∀ᶠ T in atTop, ∀ W Y D, ChordField c T W Y D → NormalDecay D → ∀ ε : ℝ, 0 ≤ ε →
      ((∀ p : Pt, |p.2| = T/2 → |D p| ≤ ε) ∨ Period D T) → Uniform (window T) D ε := by
  filter_upwards [hc.exclude_center hq,eventually_gt_atTop (0:ℝ)] with T h ht W Y D hd hD ε he ha
  by_contra hn
  obtain ⟨p,hp,hp',hm⟩ := hD.window_peak he hn
  have h0 := abs_pos.mp (he.trans_lt hp')
  let E := (D p)⁻¹ • D
  have hE := hd.smul (D p)⁻¹
  have he' : E p = 1 := inv_mul_cancel₀ h0
  have hu (x) (hx : x ∈ window T) : |E x| ≤ 1 := by
    simp only [E,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv]
    exact (inv_mul_le_iff₀ (he.trans_lt hp')).mpr (by rw [mul_one]; exact hm x hx)
  have hm' : IsLocalMax E p := by
    rcases ha with ha|ha
    · have h1 : |p.2| < T/2 := lt_of_le_of_ne hp fun hh => hp'.not_ge (ha p hh)
      have h2 : ∀ᶠ x in 𝓝 p, x ∈ window T :=
        (continuous_snd.abs.continuousAt (x:=p)).eventually (ge_mem_nhds h1)
      filter_upwards [h2] with x hx
      exact ((le_abs_self _).trans (hu _ hx)).trans_eq he'.symm
    refine Eventually.of_forall fun x => ?_
    obtain ⟨y,hy,hy'⟩ := ha.on_window ht x
    have hxy : E x = E y := by simp only [E,Pi.smul_apply,hy']
    exact hxy.le.trans (((le_abs_self _).trans (hu _ hy)).trans_eq he'.symm)
  have hL := lap_nonpos hE.reg.continuous.continuousAt hm'
  rw [hE.eq,show ((D p)⁻¹ • D) p = 1 from he',mul_one] at hL
  exact h _ _ _ hE hu _ hp hL he'

theorem periodic_zero :
    ∀ᶠ T in atTop, ∀ W Y D, ChordField c T W Y D → NormalDecay D → Period D T → D = 0 := by
  filter_upwards [hc.window_control hq,eventually_gt_atTop (0:ℝ)] with T h ht W Y D hd hD hp
  ext x
  obtain ⟨y,hy,he⟩ := hp.on_window ht x
  exact he.trans (abs_nonpos_iff.mp (h W Y D hd hD 0 le_rfl (.inr hp) y hy))

end Cells.Lines
end Tangential
