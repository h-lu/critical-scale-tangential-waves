module
public import Proofs.LevelMode.Bound

/-! Unweighted peaks and the shifted potential for bounded negative modes. -/
@[expose] public noncomputable section
namespace Tangential.LevelMode
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelAxis
open TubeWeak TubeSource ModeDecay ModePeak
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a B K d C L : ℝ} {R f u : Field} {v : Jet}
  {A : ℝ → Field} {H E : Steps} {U F R₀ : Solutions}

open ModeBounds ModeAxis Wall.Blowup

lemma uniform (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B H U) (hr : g.Sections c A H U R₀) (hK : 0 < K)
    (he : ∀ n, |E n| ≤ K) :
    ∃ b : ModePeak.Bounds 1, ∀ᶠ n in atTop, ∀ w, g.reflectedMode (H n) (U n) (R₀ n) 0 (E n) w →
      ∃ f, ClassicalMode g (H n) (R₀ n) (fields g H U E n) 0 w f ∧
        ModePeak.Regular g (H n) (fields g H U E n) f b := by
  obtain ⟨D,hD,hd⟩ := layer_size hB hu
  obtain ⟨d,C,hc,hC,hw⟩ := ModeDecay.bounds hg hD
  have hv : ∀ᶠ n in atTop, Walls g (H n) (fields g H U E n) d (C+K) := by
    filter_upwards [hs.2,hs.1.eventually hd] with n hn ht
    exact change_wall (hw _ hn.1.1 _ (ht _ hn) 0 (by norm_num)) (he n)
  have hk := add_pos hC hK
  obtain ⟨a,M,ha,hM,hm⟩ := bundle_eventually hg hs.1 hr hk hv
  obtain ⟨k,hk',hf⟩ := uniform_source hg ha hM
  obtain ⟨N,hN,hp⟩ := ModePeak.select hg hc hk ha hk' (one_pos : (0:ℝ)<1)
  refine ⟨⟨d,C+K,a,k,N,hc,hk,ha,hk',hN,one_pos⟩,?_⟩
  filter_upwards [hs.1.eventually hp,hs.1.eventually (ModePeak.step hg),hs.2,hr.1,hv,hm]
    with n hq ht hn hR hv' hm' w hw'
  obtain ⟨f,m⟩ := realize hg hn.1 hR hw'
  have he' := hf m (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hm'
  exact ⟨f,m,ht,m.smooth,hv',he',fun {_} u => hq m hw'.2.1 hv' he' u⟩

def shift (c : Cells) (W : Field) (ρ a : ℝ) : Field :=
  fun x => Deformation.potential c W x - (ρ^2)⁻¹ * a

lemma potential {Y : Steps} {y : ℝ} {W : Field} (m : TubeLimit.Center g H Y y)
    (hc : c.Lines) (hu : g.Upper c A) (ht : Tendsto E atTop (𝓝 a))
    (hf : LocalSmooth (TubeLimit.seen g A H Y U) W) :
    Follows (potentials g (g.b c y) H Y (fields g H U E)) (shift c W (g.b c y) a) := by
  intro x X hx
  have he := ModeAxis.limit m hc hu (T:=fun _ => 0) tendsto_const_nhds hf x X hx
  refine (he.sub (ht.const_mul (((g.b c y)^2)⁻¹))).congr fun n => ?_
  simp only [potentials,fields,ModeScale.potential,Pi.smul_apply,smul_eq_mul,ModeScale.read,
    Geometry.tubeField,pot,sub_zero,mul_sub]

end Tangential.LevelMode
