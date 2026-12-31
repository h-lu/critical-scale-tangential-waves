module
public import Proofs.PowerSelect.Subsequence

/-! Freeze the coefficients and the transverse axis at the common observation centers. -/
@[expose] public noncomputable section
namespace Tangential.PowerSelect
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection LevelPower Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field}
  {c : Cells} {A : ℝ → Field} {B t C : ℝ} {H E : Steps} {U F : Solutions}
  {X Y : ℕ → Solutions} {P : ℕ → ℕ → Line}

open Deformation ModeAxis

structure Focus (g : Geometry) (c : Cells) where
  A : ℝ → Field
  B : ℝ
  H : Steps
  U : Solutions
  F : Solutions
  t : ℝ
  C : ℝ
  d : ℝ
  E : Steps
  X : ℕ → Solutions
  Y : ℕ → Solutions
  P : ℕ → ℕ → Line
  data : LevelPower.Sequence g c A B H U F t C d E X Y P
  K : ℝ
  size : 0 < K
  L : Steps
  Z : Steps
  row : ∀ n, Sample g (H n) (U n) (C+1) K n (X n) (Y n) (L n) (Z n)
  y : ℝ
  center : TubeLimit.Center g H L y
  ρ : ℝ
  pos : 0 < ρ
  W : Field
  R : Field
  matched : Matched (c.U W)
  axis : Direction c W R
  tests : Tests g ρ H L (ModeAxis.fields g H U 0) F (Deformation.potential c W) R

theorem focus (hp : Possible g c A B) : Nonempty (Focus g c) := by
  obtain ⟨H,U,F,t,C,d,E,X,Y,P,e⟩ := hp
  obtain ⟨K,hK,N,hN,L,Z,y,hy,hr⟩ := samples e
  have e₁ := subseq e hN
  obtain ⟨i,hi,W,hw,hm⟩ := TubeLimit.extract e₁.geo e₁.upper e₁.size e₁.data hy
  have b := subseq e₁ hi
  have hd : TubeLimit.Center g ((H ∘ N) ∘ i) (L ∘ i) y :=
    ⟨e.geo,fun n => (b.small n).pos,b.data.1,hy.comp hi.tendsto_atTop⟩
  obtain ⟨_,R,hR,ht⟩ := b.sections.2.2 id strictMono_id y _ hd.center W hw
  have hρ := positive e.geo e.planar.1 y
  have hv := (ModeWeak.coefficients e.planar hm hR).1
  have hs (n) : ContDiffOn ℝ ∞ (ModeAxis.fields g ((H ∘ N) ∘ i) ((U ∘ N) ∘ i) 0 n) g.Ω := by
    refine (((b.solution n).potential_smooth e.geo).mono subset_closure).congr fun x _ => ?_
    simp only [ModeAxis.fields,TubeWeak.pot,Pi.zero_apply,sub_zero]
  have hlim := ModeAxis.limit (T:=0) hd e.planar.1 e.upper tendsto_const_nhds hw
  have hq := ModeAxis.tests hd hρ b.small b.setup b.sections e.bound b.walls hs ht hlim
    (ModeWeak.continuous_potential hv)
  exact ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,b,K,hK,L ∘ i,Z ∘ i,
    fun n => prefix_sample (hi.id_le _) (hr (i n)),y,hd,_,hρ,W,R,hm,hR,hq⟩⟩

end Tangential.PowerSelect
