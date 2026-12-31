module
public import Proofs.Local.Physical

/-! Pullback of arbitrary weak jets by a positive angular rescaling.
The weak identities use compact tests on the full covering plane. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set
variable {T L r : ℝ} {v : Jet} {f : Field}

def stretchHome (hr : 0 < r) : Pt ≃ₜ Pt where
  toFun := stretchPt r
  invFun := stretchPt r⁻¹
  left_inv := by  rintro ⟨x,y⟩; simp [stretchPt,inv_mul_cancel_left₀ hr.ne']
  right_inv := by  rintro ⟨x,y⟩; simp [stretchPt,mul_inv_cancel_left₀ hr.ne']
  continuous_toFun := continuous_fst.prodMk (continuous_const.mul continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_const.mul continuous_snd)

lemma map_stretch_plane (hr : 0 < r) :
    Measure.map (stretchPt r) volume = ENNReal.ofReal r⁻¹ • volume := by
  have hm := Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne'
  simp only [Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hr),smul_eq_mul] at hm
  rw [Measure.volume_eq_prod,stretchPt,← Measure.map_prod_map _ _ measurable_id
    (show Measurable (fun z => r*z) from measurable_const.mul measurable_id),Measure.map_id,hm,Measure.prod_smul_right]

lemma integral_stretch {μ ν : Measure Pt} (hr : 0 < r)
    (he : Measure.map (stretchPt r) μ = ENNReal.ofReal r⁻¹ • ν) (f : Field) :
    (∫ x, stretch r f x ∂μ) = r⁻¹ * ∫ x, f x ∂ν := by
  have hh := integral_map_equiv (μ:=μ) (stretchHome hr).toMeasurableEquiv f
  change (∫ x, f x ∂Measure.map (stretchPt r) μ) = _ at hh
  rw [he,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr hr).le,smul_eq_mul] at hh
  exact hh.symm

lemma integral_stretch_mul (hr : 0 < r) (f g : Field) :
    (∫ x, stretch r f x * g x) = r⁻¹ * ∫ x, f x * stretch r⁻¹ g x := by
  have he := integral_stretch hr (map_stretch_plane hr) (f * stretch r⁻¹ g)
  rw [stretch_mul,stretch_back hr] at he
  exact he

lemma stretch_loc (hr : 0 < r) (h : LocallyIntegrableOn f univ) :
    LocallyIntegrableOn (stretch r f) univ := by
  apply locallyIntegrableOn_univ.mpr
  change LocallyIntegrable (f ∘ (stretchHome hr)) volume
  rw [← locallyIntegrable_map_homeomorph,show (stretchHome hr : Pt → Pt) = stretchPt r from rfl,
    map_stretch_plane hr]
  intro p
  obtain ⟨s,hs,hi⟩ := locallyIntegrableOn_univ.mp h p
  exact ⟨s,hs,by rw [IntegrableOn,Measure.restrict_smul]; exact hi.smul_measure ENNReal.ofReal_ne_top⟩

def stretchJet (r : ℝ) : Jet →ₗ[ℝ] Jet where
  toFun v := (stretch r v.1,stretch r v.2.1,r • stretch r v.2.2)
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]; rfl
  map_smul' a v := by simp only [Prod.smul_fst,Prod.smul_snd,map_smul]; rw [smul_comm r a]; rfl

lemma WeakJet.stretch (h : WeakJet univ v) (hr : 0 < r) : WeakJet univ (stretchJet r v) := by
  refine ⟨stretch_loc hr h.1,stretch_loc hr h.2.1,?_,fun φ hφ => ?_⟩
  · apply locallyIntegrableOn_univ.mpr
    intro p
    obtain ⟨s,hs,hi⟩ := locallyIntegrableOn_univ.mp (stretch_loc hr h.2.2.1) p
    exact ⟨s,hs,hi.const_mul r⟩
  have ht : testOn univ (Tangential.stretch r⁻¹ φ) :=
    ⟨smooth_stretch hφ.1 _,hφ.2.1.comp_homeomorph (stretchHome (inv_pos.mpr hr)),subset_univ _⟩
  obtain ⟨hx,hy⟩ := h.2.2.2 _ ht
  simp only [Measure.restrict_univ,dx_stretch,dy_stretch,Pi.smul_apply,smul_eq_mul,
    mul_left_comm _ r⁻¹,integral_const_mul] at hx hy
  change (∫ x in univ, Tangential.stretch r v.2.1 x * φ x) =
      -(∫ x in univ, Tangential.stretch r v.1 x * dx φ x) ∧
    (∫ x in univ, r * Tangential.stretch r v.2.2 x * φ x) =
      -(∫ x in univ, Tangential.stretch r v.1 x * dy φ x)
  simp only [Measure.restrict_univ,mul_assoc,integral_const_mul,integral_stretch_mul hr,
    hx,hy,mul_neg,mul_inv_cancel_left₀ hr.ne',and_self]

lemma CellForm.stretch (h : CellForm (some T) v) (hr : 0 < r) (he : r*L = T) :
    CellForm (some L) (stretchJet r v) := by
  obtain ⟨ht,hp,hx,hy⟩ := h.2.2
  have hl := pos_of_mul_pos_right (he.symm ▸ ht : 0 < r*L) hr.le
  have hi : L2Cell (some T) (normalWeight*v.1) := (confined_iff.mp h.2.1).2
  have hi' : L2Cell (some T) v.2.1 := h.2.1.1.2.1
  have hi'' : L2Cell (some T) v.2.2 := h.2.1.1.2.2
  exact ⟨h.1.stretch hr,confined_iff.mpr ⟨⟨h.l2.stretch hr he,hi'.stretch hr he,
    (hi''.stretch hr he).const_smul _⟩,hi.stretch hr he⟩,hl,hp.stretch he,hx.stretch he,
    congrArg (r • ·) (hy.stretch he)⟩

end Tangential
