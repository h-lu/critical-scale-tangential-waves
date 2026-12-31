module
public import Proofs.AmplitudeFull

/-! Half-open strips give a disjoint partition up to the endpoints. The
measure used in R2 agrees with the half-open choice. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff

def belt (a b : ℝ) := {x : Pt | x.2 ∈ Ioc a b}

lemma belt_meas (a b : ℝ) : MeasurableSet (belt a b) :=
  measurable_snd measurableSet_Ioc

lemma belt_open (T : ℝ) : volume.restrict (belt 0 T) = volume.restrict (slab T) := by
  have he : belt 0 T = univ ×ˢ Ioc 0 T := by ext; simp [belt]
  rw [he]
  change (volume.prod volume).restrict _ = volume.restrict (region (some T))
  rw [← Measure.prod_restrict,Measure.restrict_univ,measure_region,spanZ,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

lemma belt_union {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) :
    belt a b ∪ belt b c = belt a c := by
  ext x
  exact Set.ext_iff.mp (Ioc_union_Ioc_eq_Ioc ha hb) x.2

lemma belt_disjoint (a b c : ℝ) : Disjoint (belt a b) (belt b c) :=
  disjoint_left.mpr (fun _ hx hy => hy.1.not_ge hx.2)

def move (r : ℝ) : Pt → Pt := fun x => (x.1,x.2+r)
lemma move_preserving (r : ℝ) : MeasurePreserving (move r) volume volume := by
  have h : move r = fun x => x+(0,r) := by ext <;> simp [move]
  rw [h]; exact measurePreserving_add_right _ _
lemma move_embedding (r : ℝ) : MeasurableEmbedding (move r) := by
  have h : move r = MeasurableEquiv.addRight ((0:ℝ),r) := by ext <;> simp [move]
  rw [h]; exact (MeasurableEquiv.addRight _).measurableEmbedding

lemma belt_preimage (a b r : ℝ) : move r ⁻¹' belt a b = belt (a-r) (b-r) := by
  ext x
  simp only [mem_preimage,move,belt,mem_ofPred_eq,mem_Ioc]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

lemma belt_integral (f : Field) (a b r : ℝ) :
    ∫ x in belt (a-r) (b-r), shift f r x = ∫ x in belt a b, f x := by
  rw [← belt_preimage]
  exact (move_preserving r).setIntegral_preimage_emb (move_embedding r) f _

lemma belt_integrable (f : Field) (a b r : ℝ) :
    IntegrableOn (shift f r) (belt (a-r) (b-r)) ↔ IntegrableOn f (belt a b) := by
  rw [← belt_preimage]
  exact ((move_preserving r).restrict_preimage (belt_meas a b)).integrable_comp_emb
    (move_embedding r)

variable {T : ℝ} {f : Field}
lemma Period.fiber (hp : Period f T) (s : ℝ) : Function.Periodic (fun z => f (s,z)) T :=
  fun z => congrFun hp (s,z)
lemma Period.smul_int (hp : Period f T) (n : ℤ) : Period f (n • T) :=
  funext fun x => ((hp.fiber x.1).zsmul n) x.2

lemma Period.locallyIntegrable (hp : Period f T) (ht : 0 < T) (hi : IntegrableOn f (slab T)) :
    LocallyIntegrable f volume := by
  have h : IntegrableOn f (belt 0 T) := by rwa [IntegrableOn,belt_open]
  have h' := (belt_integrable f 0 T T).mpr h
  rw [show Tangential.shift f T = _ from hp,zero_sub,sub_self] at h'
  have hg := h'.union h
  rw [belt_union (neg_nonpos.mpr ht.le) ht.le] at hg
  intro x
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico ht x.2 0
  have hu := (belt_integrable f (-T) T (-(n • T))).mpr hg
  rw [show Tangential.shift f (-(n • T)) = f by rw [← neg_smul]; exact hp.smul_int _] at hu
  refine ⟨_,?_,hu⟩
  have ho : x ∈ (Prod.snd : Field) ⁻¹' Ioo (-T - -(n • T)) (T - -(n • T)) := by
    exact ⟨by linarith [hn.1],by linarith [hn.2]⟩
  exact mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds ho)
    (fun _ h => ⟨h.1,h.2.le⟩)

lemma Allowed.locallyIntegrable {t : Option ℝ} (ha : Allowed t f)
    (hi : IntegrableOn f (region t)) : LocallyIntegrable f volume := by
  cases t with
  | none => exact (integrableOn_univ.mp hi).locallyIntegrable
  | some T => exact ha.2.locallyIntegrable ha.1 hi

lemma Allowed.local_l2 {t : Option ℝ} (ha : Allowed t f)
    (hi : MemLp f 2 (volume.restrict (region t))) (hl : LocallyIntegrableOn f univ)
    (K : Set Pt) (hk : IsCompact K) : MemLp f 2 (volume.restrict K) := by
  have he : Allowed t (fun x => f x^2) := by
    simp only [pow_two]
    exact ha.mul ha
  have hm := (locallyIntegrableOn_univ.mp hl).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hm.restrict).mpr
    ((he.locallyIntegrable hi.integrable_sq).integrableOn_isCompact hk)

end Tangential

