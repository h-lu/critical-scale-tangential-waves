module
public import Proofs.Radial.Estimate

/-! A comparison principle for a potential which can change sign.
Uniform strict positivity of a supersolution replaces compactness. -/
@[expose] public noncomputable section
namespace Tangential
open Set
variable {S : Set Pt} {f U : Field} {B : ℝ}

structure StrictBarrier (S : Set Pt) (U : Field) where
  g : Field
  a : ℝ
  c : ℝ
  ha : 0 < a
  hc : 0 < c
  smooth : ContDiff ℝ 2 g
  lower : ∀ x ∈ S, c ≤ g x
  gap : ∀ x ∈ S, lap g x ≤ (U x-a)*g x

lemma StrictBarrier.mono (h : StrictBarrier S U) {D : Set Pt} (hd : D ⊆ S) :
    Nonempty (StrictBarrier D U) :=
  ⟨⟨h.g,h.a,h.c,h.ha,h.hc,h.smooth,fun x hx => h.lower x (hd hx),fun x hx => h.gap x (hd hx)⟩⟩

theorem StrictBarrier.nonpos (h : StrictBarrier S U) (hs : IsClosed S) (hf : ContDiff ℝ 2 f)
    (hb : ∃ C : ℝ, ∀ x ∈ S, f x ≤ C)
    (hz : ∀ x ∈ S, x ∉ interior S → f x ≤ 0)
    (hB : 0 ≤ B) (hu : ∀ x ∈ S, -B ≤ U x)
    (he : ∀ x ∈ interior S, 0 < f x → U x * f x ≤ lap f x) :
    ∀ x ∈ S, f x ≤ 0 := by
  obtain ⟨C,hC⟩ := hb
  have hp (x) (hx : x ∈ S) : 0 < h.g x := h.hc.trans_le (h.lower _ hx)
  intro y hy
  by_contra! hn
  have hc := hn.trans_le (hC y hy)
  let m := sSup ((f/h.g) '' S)
  have hbd : BddAbove ((f/h.g) '' S) := by
    refine ⟨C/h.c,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact div_le_div₀ hc.le (hC x hx) h.hc (h.lower _ hx)
  have hle (x) (hx : x ∈ S) : f x ≤ m*h.g x :=
    (div_le_iff₀ (hp x hx)).mp (le_csSup hbd (mem_image_of_mem _ hx))
  have hm : 0 < m := pos_of_mul_pos_left (hn.trans_le (hle y hy)) (hp y hy).le
  have hk : 0 < B+h.a := add_pos_of_nonneg_of_pos hB h.ha
  have hlt : B*m/(B+h.a) < m := (div_lt_iff₀ hk).mpr (by nlinarith [h.ha])
  obtain ⟨b,hb₁,hb₂⟩ := exists_between hlt
  have hb' : 0 < b := lt_of_le_of_lt (by positivity) hb₁
  have hba := sub_pos.mpr ((div_lt_iff₀ hk).mp hb₁)
  have hbg : ContDiff ℝ 2 (b • h.g) := h.smooth.const_smul b
  have hall : ∀ x ∈ S, (f-b • h.g) x ≤ 0 := by
    refine compare_nonpos hs (hf.sub hbg).continuous.continuousOn
      (fun _ _ => (hf.sub hbg).contDiffAt) ⟨C,?_⟩ ?_ ?_
    · exact fun x hx => (sub_le_self _ (mul_pos hb' (hp x hx)).le).trans (hC x hx)
    · exact fun x hx hn => sub_nonpos.mpr ((hz x hx hn).trans (mul_pos hb' (hp x hx)).le)
    intro r hr
    refine ⟨_,mul_pos hba h.hc,fun x hx hx' => ?_⟩
    have hxs : x ∈ S := interior_subset hx
    change r ≤ f x - b*h.g x at hx'
    have h1 : 0 < f x := by linarith [mul_pos hb' (hp _ hxs)]
    have h2 := mul_le_mul_of_nonneg_right (hu x hxs) (hr.le.trans hx')
    have h3 := mul_le_mul_of_nonneg_left (hle x hxs) hB
    have h4 := mul_le_mul_of_nonneg_left (h.lower x hxs) hba.le
    have h5 := mul_le_mul_of_nonneg_left (h.gap x hxs) hb'.le
    rw [lap_sub hf.contDiffAt hbg.contDiffAt,lap_smul,Pi.smul_apply,smul_eq_mul]
    linarith only [he x hx h1,h2,h3,h4,h5]
  refine hb₂.not_ge (csSup_le ⟨_,mem_image_of_mem _ hy⟩ ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact (div_le_iff₀ (hp x hx)).mpr (sub_nonpos.mp (hall _ hx))

end Tangential

