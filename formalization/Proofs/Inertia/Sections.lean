module
public import Proofs.Inertia.Laws

/-! Linearity of the section reflection for weak representatives, including all translates on the twist cover. -/
@[expose] public noncomputable section
namespace Tangential.Inertia
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap
open DeformMove

variable {Z W f g u v : Field} {T β : ℝ} {t : Option ℝ}

def Slices (f : Field) := ∀ᵐ z : ℝ, MemLp (fun s => f (s,z)) 2

lemma sections (hv : L2Cell t f) :
    ∀ᵐ z ∂volume.restrict (spanZ t), MemLp (fun s => f (s,z)) 2 := by
  unfold L2Cell at hv
  rw [measure_region] at hv
  filter_upwards [hv.aestronglyMeasurable.prodMk_right,hv.integrable_sq.prod_left_ae] with z hm hi
  exact (memLp_two_iff_integrable_sq hm).mpr hi

lemma plane_slices {w : Jet} (hw : CellForm none w) : Slices w.1 := by
  have h := sections hw.l2
  rwa [spanZ,Measure.restrict_univ] at h

lemma cover_slices (ht : 0 < T)
    (hf : ∀ a, L2Cell (some T) (shift f a)) : Slices f := by
  have h (n : ℤ) : ∀ᵐ z : ℝ, z - n • (T/2) ∈ Ioo (0:ℝ) T →
      MemLp (fun s => f (s,z)) 2 := by
    have hh := sections (hf (n • (T/2)))
    rw [spanZ,ae_restrict_iff' measurableSet_Ioo] at hh
    filter_upwards [(measurePreserving_sub_right volume (n • (T/2))).quasiMeasurePreserving.ae hh]
      with z hz hm
    simpa only [shift,sub_add_cancel] using hz hm
  filter_upwards [ae_all_iff.mpr h] with z hz
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ioc (half_pos ht) z 0
  exact hz n ⟨hn.1,hn.2.trans_lt (by linarith)⟩

lemma complex_slices {w : CJet} (h : TwistDomain T β w) :
    Slices (reJet w).1 ∧ Slices (imJet w).1 :=
  ⟨cover_slices h.1 (fun a => (slide_domain h a).real.2.1.1),
    cover_slices h.1 (fun a => (slide_domain h a).imag.2.1.1)⟩

lemma slices_Z (hz : UnitFrame W Z) (z : ℝ) : MemLp (fun s => Z (s,z)) 2 := by
  have hc := hz.smooth.continuous.comp (continuous_id.prodMk (continuous_const (y:=z)))
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  simp only [Function.comp_apply,id_eq,sq]
  exact unit_int hz.unit z

lemma Slices.proj_add (hf : Slices f) (hg : Slices g) (hz : UnitFrame W Z) :
    proj Z (f+g) =ᵐ[volume] proj Z f + proj Z g := by
  filter_upwards [hf,hg] with z hu hv
  simp only [proj,Pi.add_apply,add_mul]
  exact integral_add (hu.integrable_mul (slices_Z hz _)) (hv.integrable_mul (slices_Z hz _))

def Link (Z f u : Field) := u =ᵐ[volume] reflect Z f

lemma Link.add (h : Link Z f u) (k : Link Z g v) (hz : UnitFrame W Z)
    (hf : Slices f) (hg : Slices g) : Link Z (f+g) (u+v) := by
  have hh : ∀ᵐ p : Pt, proj Z (f+g) p.2 = (proj Z f + proj Z g) p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (hf.proj_add hg hz)
  filter_upwards [h,k,hh] with p hp hq hr
  simp only [Pi.add_apply,hp,hq,reflect,hr]
  ring

lemma Link.smul (h : Link Z f u) (a : ℝ) : Link Z (a • f) (a • u) := by
  filter_upwards [h] with p hp
  simp only [Pi.smul_apply,smul_eq_mul,hp,reflect,proj,mul_assoc,integral_const_mul]
  ring

lemma Slices.smul (h : Slices f) (a : ℝ) : Slices (a • f) :=
  h.mono fun _ hz => hz.const_smul a

end Tangential.Inertia

