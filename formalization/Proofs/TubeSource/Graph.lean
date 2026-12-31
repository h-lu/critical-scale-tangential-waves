module
public import Proofs.TubeSource.Driver

/-! Polarization on Sobolev classes, with the second jet reconstructed in the Neumann graph. -/
@[expose] public noncomputable section
namespace Tangential.TubeSource
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}
  {q : Line} {y : ℝ}

variable {x y z t : graph g.Ω} {i j : Jet} {s : Double}

def bil (S : Wall.System g h u) (a : ℝ) (x y : graph g.Ω) :=
  S.B x y - (a+S.offset)*⟪J g.Ω x,J g.Ω y⟫

lemma symmetric (S : Wall.System g h u) (a : ℝ) (x y : graph g.Ω) :
    bil S a x y = bil S a y x := by
  rw [bil,bil,S.symm x y,real_inner_comm (J g.Ω x) (J g.Ω y)]

lemma split_second (S : Wall.System g h u) (a : ℝ) (x y z : graph g.Ω) :
    bil S a x ((2:ℝ) • y - z) = 2 * bil S a x y - bil S a x z := by
  simp only [bil,map_sub,map_smul,inner_sub_right,real_inner_smul_right,smul_eq_mul]
  ring

lemma mode_pair (S : Wall.System g h u) (hw : g.reflectedMode h u R η a w)
    (hs : g.reflectedD h R s) (hx : Rep x w.1) (hy : Rep y w.2)
    (hz : Rep z s.1) (ht : Rep t s.2) :
    mean η (bil S a x z) (bil S a y t) = 0 := by
  have he := hw.2.2 s hs
  have h₁ := TubeWeak.polar S hx hz a
  have h₂ := TubeWeak.polar S hy ht a
  simp only [Geometry.reflectedForm,Geometry.reflectedMass,mean,Prod.fst_add,Prod.snd_add] at he
  unfold TubeWeak.power at h₁ h₂
  unfold mean bil
  linarith only [he,h₁,h₂,congrArg (η * ·) h₁,congrArg (η * ·) h₂]

lemma diff_rep (hx : Rep x i) (hz : Rep z j) :
    Rep ((2:ℝ) • x - z) ((2:ℝ) • i - j) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using (hx.smul 2).add (hz.smul (-1))

lemma identify (b : TubeWeak.State g h R V η w) (hx : Rep x w.1) (hy : Rep y w.2)
    (hz : Rep z (jet (part g h R w.1.1))) : y = (2:ℝ) • z - x := by
  apply J_injective b.setup.geo.isOpen
  apply Lp.ext
  exact hy.val.trans ((TubeMoment.represents b).trans (diff_rep hz hx).val.symm)

lemma eliminate (S : Wall.System g h u)
    (he : mean η (bil S a x z) (bil S a y ((2:ℝ) • t - z)) = 0)
    {p : graph g.Ω} (hy : y = (2:ℝ) • p - x) :
    bil S a x z = (1-η) * (bil S a z p - bil S a y t) := by
  have hb : bil S a y z = 2 * bil S a z p - bil S a x z := by
    rw [symmetric S a y z,hy,split_second,symmetric S a z x]
  rw [mean,split_second,hb] at he
  linarith only [he]

end Tangential.TubeSource
