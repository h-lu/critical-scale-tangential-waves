module
public import Proofs.CylNear.Section

/-! Extracting arbitrarily accurate local equations from a putative pair of small levels. -/
@[expose] public noncomputable section
namespace Tangential.CylNear
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize CylReturn CylLow CylFlat

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {S : System c T M V} {v : Pt}


lemma tiny (hh : 0 < h) (hi : 0 < I) (hl : 0 < L) (ht : 1 ≤ L/h)
    (hd : 0 < D) (he : 0 < e) (he₁ : e ≤ 1/L) (he₂ : e ≤ ε/(D*L)) :
    e*gapScale h I ∈ Icc (0:ℝ) 1 ∧ D*(e*gapScale h I)*√(L/h) ≤ ε := by
  have hg := gap_pos hh hi
  have hu := (scales hh hi hl).2.1
  have hs : √(L/h) ≤ L/h := by
    rw [sqrt_le_iff]
    exact ⟨zero_le_one.trans ht,by nlinarith⟩
  have hx := (le_mul_of_one_le_left hg.le ht).trans hu
  refine ⟨⟨by positivity,(mul_le_mul_of_nonneg_left hx he.le).trans ((le_div_iff₀ hl).mp he₁)⟩,?_⟩
  calc
    _ = e*D*(√(L/h)*gapScale h I) := by ring
    _ ≤ e*D*L := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hs hg.le).trans hu) (by positivity)
    _ ≤ ε := by rw [mul_assoc]; exact (le_div_iff₀ (by positivity)).mp he₂

lemma sections (d : Built g c A I₀) (hP : 0 < P) (hfail : ¬ Isolated d P) :
    ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ r : ℝ,
      ∃ x : Section d B R, x.h ≤ ε ∧ x.radius = r ∧ x.loss = ε := by
  obtain ⟨a,L,C,ha,hl,hc,hctl⟩ := controlled d
  obtain ⟨B,hB,hb⟩ := CylSize.uniform d
  let D := sizeConst a L C
  have hD : 0 < D := sizeConst_pos ha hl hc
  obtain ⟨U,hU,hproj⟩ := CylReturn.uniform d hP hD
  refine ⟨B,(25+4*L)/a,hB,by positivity,?_⟩
  intro ε hε r
  have he := hε.1
  have hg := d.geo.length
  let e := min (ε/U) (min (1/g.ell) (ε/(D*g.ell)))
  have he' : 0 < e := by unfold e; positivity
  by_contra h
  apply hfail
  refine ⟨e,he',?_⟩
  filter_upwards [hctl,hb,hproj e he',CylFlat.reduce d hD r he,
    simple_twist d,area_estimate d,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds he)]
    with h₀ hS hE hQ hW hK hA hh ρ I n z hp δ i j hi hj h₁ h₂
  by_contra hne
  obtain ⟨S,ctl⟩ := hS ρ I n z δ
  have hb' := hE ρ I z.toPath
  have hi' := (Real.rpow_pos_of_pos z.pos P).trans_le hp
  obtain ⟨hs,hf⟩ := tiny z.pos hi' hg ctl.long hD he'
    ((min_le_right ..).trans (min_le_left ..)) ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨f,u,w,hm,ho⟩ := two z hb' ctl ha hl hc hs hi hj hne h₁ h₂
  obtain ⟨s,hs',t,ht,ht'⟩ := peak ctl ha hl w (hf.trans hε.2) hm
  have H := hQ ρ I n z hp δ S f u w.source w.smooth w.mass w.error ho
  obtain ⟨v,hv⟩ := hW ρ I z.toPath δ S a L C ctl _ _ _ w
  have hu : U*e ≤ ε := (le_div_iff₀' hU).mp (min_le_left ..)
  exact h ⟨⟨h₀,ρ,I,δ,n,z,hb',s,t,hs',ht,f,u,v,w.smooth,w.sup,ht',hK ρ I z.toPath,
    hA ρ I z.toPath δ,r,ε,fun p => (w.force p).trans hf,hv,fun q hq v hv =>
      (H q hq v hv).trans (mul_le_mul_of_nonneg_right hu (size_nonneg ..))⟩,hh,rfl,rfl⟩

end Tangential.CylNear
