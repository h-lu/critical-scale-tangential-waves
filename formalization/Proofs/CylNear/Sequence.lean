module
public import Proofs.CylNear.Small

/-! Simultaneous compactness of the normal location, arclength, action and moving phase. -/
@[expose] public noncomputable section
namespace Tangential.CylNear
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize CylReturn CylLow CylFlat

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {S : System c T M V} {v : Pt}


namespace Section
variable (q : Section d B R)

def arc := q.h*q.t
def tilt := phase d q.h q.ρ q.I q.δ q.t
lemma angle_exists : ∃ m : ℤ, q.tilt - m • tau ∈ Icc (0:ℝ) tau := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico tau_pos q.tilt 0
  rw [zero_add] at hm
  exact ⟨m,Ico_subset_Icc_self hm⟩

def turns : ℤ := q.angle_exists.choose
def angle := q.tilt - q.turns • tau
def parameters := (q.s,q.ρ,q.arc,q.I,q.angle)
def box (g : Geometry) (I₀ R : ℝ) :=
  Icc (-R) R ×ˢ Icc (0:ℝ) 1 ×ˢ Icc 0 g.ell ×ˢ Icc 0 I₀ ×ˢ Icc (0:ℝ) tau
lemma compact (g : Geometry) (I₀ R : ℝ) : IsCompact (box g I₀ R) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))

lemma mem : q.parameters ∈ box g I₀ R := by
  refine ⟨q.normal,q.z.slope,⟨mul_nonneg q.z.pos.le q.tangent.1,?_⟩,q.z.act,
    q.angle_exists.choose_spec⟩
  exact (le_div_iff₀' q.z.pos).mp q.tangent.2

end Section

structure Limit (q : ℕ → Section d B R) (s ρ y I α : ℝ) : Prop where
  slope : ρ ∈ Icc (0:ℝ) 1
  act : I ∈ Icc 0 I₀
  small : Tendsto (fun j => (q j).h) atTop (𝓝[>] 0)
  error : Tendsto (fun j => (q j).loss) atTop (𝓝 0)
  radius : Tendsto (fun j => (q j).radius) atTop atTop
  normal : Tendsto (fun j => (q j).s) atTop (𝓝 s)
  rho : Tendsto (fun j => (q j).ρ) atTop (𝓝 ρ)
  base : Tendsto (fun j => (q j).arc) atTop (𝓝 y)
  action : Tendsto (fun j => (q j).I) atTop (𝓝 I)
  angle : Tendsto (fun j => (q j).angle) atTop (𝓝 α)

lemma Limit.subseq {q : ℕ → Section d B R} {α : ℝ} (H : Limit q s ρ y I α)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) : Limit (q ∘ σ) s ρ y I α :=
  ⟨H.slope,H.act,H.small.comp hσ.tendsto_atTop,H.error.comp hσ.tendsto_atTop,
    H.radius.comp hσ.tendsto_atTop,H.normal.comp hσ.tendsto_atTop,H.rho.comp hσ.tendsto_atTop,
    H.base.comp hσ.tendsto_atTop,H.action.comp hσ.tendsto_atTop,H.angle.comp hσ.tendsto_atTop⟩

theorem sequence (d : Built g c A I₀) (hP : 0 < P) (hfail : ¬ Isolated d P) :
    ∃ B R, ∃ q : ℕ → Section d B R, ∃ s ρ y I α, Limit q s ρ y I α := by
  obtain ⟨B,R,_,_,he⟩ := sections d hP hfail
  choose q hq using fun j : ℕ => he (1/((j:ℝ)+1)) ⟨by positivity,
    div_le_self one_pos.le (by simp)⟩ j
  have hh : Tendsto (fun j => (q j).h) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun j => (q j).z.pos.le)
      (fun j => (hq j).1) tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j => (q j).z.pos⟩
  have hl : Tendsto (fun j => (q j).loss) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun j => (hq j).2.2.symm
  have hr : Tendsto (fun j => (q j).radius) atTop atTop :=
    tendsto_natCast_atTop_atTop.congr fun j => (hq j).2.1.symm
  obtain ⟨⟨s,ρ,y,I,α⟩,hm,σ,hσ,ht⟩ := (Section.compact g I₀ R).tendsto_subseq
    (fun j => (q j).mem)
  exact ⟨B,R,q ∘ σ,s,ρ,y,I,α,hm.2.1,hm.2.2.2.1,hh.comp hσ.tendsto_atTop,
    hl.comp hσ.tendsto_atTop,hr.comp hσ.tendsto_atTop,ht.fst_nhds,ht.snd_nhds.fst_nhds,ht.snd_nhds.snd_nhds.fst_nhds,
    ht.snd_nhds.snd_nhds.snd_nhds.fst_nhds,ht.snd_nhds.snd_nhds.snd_nhds.snd_nhds⟩

end Tangential.CylNear
