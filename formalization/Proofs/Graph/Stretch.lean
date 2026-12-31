module
public import Proofs.Graph.Multiply

/-! Physical rescaling in the tangential variable, including the
Jacobian of the change of strip for arbitrary mass representatives. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin MeasureTheory Filter Set Rates
open scoped Topology ContDiff
variable {T L r : ℝ} {f g : Field}

def stretchPt (r : ℝ) : Pt → Pt := Prod.map id (fun z => r*z)
def stretch (r : ℝ) : Field →ₗ[ℝ] Field where
  toFun f := f ∘ stretchPt r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma stretch_apply (r : ℝ) (f : Field) (p : Pt) : stretch r f p = f (p.1,r*p.2) := rfl
lemma stretch_comp (r s : ℝ) (f : Field) : stretch r (stretch s f) = stretch (s*r) f := by
  ext x
  simp [stretch_apply,mul_assoc]
@[simp] lemma stretch_one (f : Field) : stretch 1 f = f := by ext x; simp [stretch_apply]
lemma stretch_inv (hr : 0 < r) (f : Field) : stretch r⁻¹ (stretch r f) = f := by
  rw [stretch_comp,mul_inv_cancel₀ hr.ne',stretch_one]
lemma Period.stretch (h : Period f T) (hr : r*L = T) : Period (Tangential.stretch r f) L := by
  subst T
  ext x
  simp only [Tangential.stretch_apply,Tangential.shift,mul_add]
  exact congrFun h (x.1,r*x.2)
lemma smooth_stretch {n : ℕ∞ω} (h : ContDiff ℝ n f) (r : ℝ) : ContDiff ℝ n (stretch r f) :=
  h.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
lemma dx_stretch (r : ℝ) (f : Field) : dx (stretch r f) = stretch r (dx f) := rfl
lemma dy_stretch (r : ℝ) (f : Field) : dy (stretch r f) = r • stretch r (dy f) := by
  ext x
  simp only [dy,stretch_apply,Pi.smul_apply]
  rw [deriv_comp_mul_left (f:=fun t => f (x.1,t))]
lemma ddy_stretch (r : ℝ) (f : Field) :
    dy (dy (stretch r f)) = r^2 • stretch r (dy (dy f)) := by
  rw [dy_stretch,dy_smul,dy_stretch,smul_smul,sq]
lemma A_stretch (V : Line) (r : ℝ) (f : Field) :
    A V (stretch r f) = stretch r (A V f + (r^2-1) • K f) := by
  ext p
  simp only [A,lap,dx_stretch,ddy_stretch,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,stretch_apply,
    Pi.mul_apply,K,liftLine,smul_eq_mul]
  ring

lemma Core.stretch (hf : Core T f) (hr : r*L = T) : Core L (Tangential.stretch r f) := by
  refine ⟨hf.period.stretch hr,fun n => ?_⟩
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => smooth_stretch hf.smooth r,fun b hb => ?_⟩
    obtain ⟨C,hC,h⟩ := (hf.high 0).base.2 b hb
    exact ⟨C,hC,fun i p => h i (p.1,r*p.2)⟩
  | succ n ih =>
    refine ⟨ih hf,ih hf.first,?_⟩
    simp only [dy_stretch]
    exact Higher.mul Rapid.add Growth.mul_rapid (higher_const Unit r n) (ih hf.second)

lemma measurable_stretch (r : ℝ) : Measurable (stretchPt r) :=
  measurable_id.prodMap (measurable_const.mul measurable_id)

lemma map_stretch (hr : 0 < r) (he : r*L = T) :
    Measure.map (stretchPt r) (volume.restrict (region (some L))) =
      ENNReal.ofReal r⁻¹ • volume.restrict (region (some T)) := by
  have hm := Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne'
  simp only [Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hr),smul_eq_mul] at hm
  have hs : (fun z : ℝ => r*z) ⁻¹' Ioo 0 T = Ioo 0 L := by
    subst T
    ext z
    simp only [mem_preimage,mem_Ioo,mul_lt_mul_iff_right₀ hr,mul_pos_iff_of_pos_left hr]
  have hm' : Measurable (fun z : ℝ => r*z) := measurable_const.mul measurable_id
  rw [measure_region,measure_region,spanZ,spanZ,stretchPt,← Measure.map_prod_map _ _ measurable_id
    hm',Measure.map_id,← hs,← Measure.restrict_map
    hm' measurableSet_Ioo,hm,Measure.restrict_smul,
    Measure.prod_smul_right]

lemma L2Cell.stretch (hf : L2Cell (some T) f) (hr : 0 < r) (he : r*L = T) :
    L2Cell (some L) (Tangential.stretch r f) := by
  apply MemLp.comp_of_map _ (measurable_stretch r).aemeasurable
  rw [map_stretch hr he]
  exact hf.smul_measure ENNReal.ofReal_ne_top

lemma massNorm_stretch (hf : L2Cell (some T) f) (hr : 0 < r) (he : r*L = T) :
    N L (stretch r f) = Real.sqrt r⁻¹ * N T f := by
  have hm : MemLp f 2 ((volume.restrict (region (some L))).map (stretchPt r)) := by
    rw [map_stretch hr he]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hk := integral_map (measurable_stretch r).aemeasurable hm.integrable_sq.aestronglyMeasurable
  rw [map_stretch hr he,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at hk
  exact (congrArg Real.sqrt hk.symm).trans (Real.sqrt_mul (by positivity) _)

lemma InMass.stretch {F : ℕ → Field} (hf : InMass (some T) F f) (hr : 0 < r) (he : r*L = T) :
    InMass (some L) (fun n => Tangential.stretch r (F n)) (Tangential.stretch r f) := by
  apply of_norm (fun n => (hf.l2 n).stretch hr he) (hf.last.stretch hr he)
  simp_rw [← map_sub, massNorm_stretch ((hf.l2 _).sub hf.last) hr he]
  simpa using hf.diff.const_mul (Real.sqrt r⁻¹)

end Tangential

