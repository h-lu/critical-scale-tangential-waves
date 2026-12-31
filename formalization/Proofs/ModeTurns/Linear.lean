module
public import Proofs.ModeTurns.Mark

/-! The eigen-equation and the physical Cauchy map are linear on representatives. -/
@[expose] public noncomputable section
namespace Tangential.ModeTurns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation Turns
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R r u f v : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {x y : space b} {n : ℕ}


section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ} {J : E →L[ℝ] F}
  {z w : E}

lemma linear (hz : RayMin.Eigen B J z a) (hw : RayMin.Eigen B J w a) (l k : ℝ) :
    RayMin.Eigen B J (l • z + k • w) a := by
  intro y
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hz y,hw y,
    inner_add_left,real_inner_smul_left]
  ring

end

lemma Reads.linear (hf : Reads b S η a x f) (hv : Reads b S η a y v) (l k : ℝ) :
    Reads b S η a (l • x + k • y) (l • f + k • v) := by
  refine ⟨(hf.regular.smul l).add (hv.regular.smul k),?_,
    ModeTurns.linear (E:=space b) (F:=Target g) hf.eigen hv.eigen _ _⟩
  simp only [map_add,map_smul]
  exact (Lp.coeFn_add ..).trans (((Lp.coeFn_smul l _).trans (hf.rep.const_smul l)).add
    ((Lp.coeFn_smul k _).trans (hv.rep.const_smul k)))

lemma project_linear (b : Setup g h R) (hr : TubeLap.Profile g h r)
    (hf : Regular g f) (hv : Regular g v) (l k : ℝ) :
    g.projected h r (l • f + k • v) = l • g.projected h r f + k • g.projected h r v := by
  rw [project_add b hr (hf.smul l) (hv.smul k),project_smul,project_smul]

lemma data_linear (b : Setup g h R) (hf : Regular g f) (hv : Regular g v) (l k η t : ℝ) :
    g.pData h R (l • f + k • v) η t =
      l • g.pData h R f η t + k • g.pData h R v η t := by
  have hu := (MomentSize.scalar b (TubeLap.base b) hf).smooth.differentiable (by simp) t
  have hw := (MomentSize.scalar b (TubeLap.base b) hv).smooth.differentiable (by simp) t
  have he : deriv (l • g.projected h R f + k • g.projected h R v) t =
      l * deriv (g.projected h R f) t + k * deriv (g.projected h R v) t :=
    ((hu.hasDerivAt.const_mul l).add (hw.hasDerivAt.const_mul k)).deriv
  ext1 <;> simp only [Geometry.pData,project_linear b (TubeLap.base b) hf hv,
    project_linear b (TubeLap.base b).x hf hv,he,Pi.add_apply,Pi.smul_apply,Prod.smul_fst,
    Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  ring

end Tangential.ModeTurns
