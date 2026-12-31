module
public import Proofs.SelectEntry.Read

/-! Using the arclength period to reduce the section condition to a compact interval. -/
@[expose] public noncomputable section
namespace Tangential.SelectEntry
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample SelectCell SelectAverage SelectLaw

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {T K ε I₁ α : ℝ} {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

def Near (d : Built g c A I₀) (h : ℝ) (f : Field) (I₁ ε y : ℝ) :=
  ∃ Z : Pt, action Z ≤ I₁ ∧
    2 * ‖CapProject.read d h f (y/h) - CapSpace.sheet d h (1,y,Z)‖ ≤ ε

lemma near_period (hh : d.Valid h) (f : Field) (I₁ ε : ℝ) :
    Function.Periodic (Near d h f I₁ ε) g.ell := by
  intro y
  simp only [Near,add_div,CapProject.read_period d hh.1 f (y/h),
    CapProject.sheet_period]

lemma enter (hh : d.Valid h) (ha : g.Solution h (A h)) (hf : Bounded g A B h f)
    (hi : I₁ ≤ I₀) (he : ∀ y ∈ Icc 0 g.ell, Near d h f I₁ ε y) :
    d.approx.SectionTube g h I₁ ε f := by
  intro t
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico d.geo.length (h*t) 0
  rw [zero_add] at hk
  have ht := he _ (Ico_subset_Icc_self hk)
  rw [(near_period hh f I₁ ε).sub_zsmul_eq] at ht
  obtain ⟨Z,hZ,hc⟩ := ht
  have hx := (CapField.regular hh (hf.smooth d.geo ha)).square t
  have hy := CapSpace.sheet_sq hh (CapEmbed.in_zone (h*t) (hZ.trans hi))
  rw [mul_div_cancel_left₀ _ hh.1.ne'] at hc
  exact ⟨Z,hZ,hx,hy,(CapSpace.compare hx hy).2.trans hc⟩

lemma approach (w : Zoom d B L U Y y W) (hi : I ∈ Icc 0 I₀)
    (hi' : I ≤ I₁) (hw : W = CapEmbed.cell c (g.jy y I) α) (he : 0 < ε) :
    ∀ᶠ n in atTop, Near d (L n) (data A L U n) I₁ ε (Y n) := by
  have hr := read_limit w hi hw
  have hz := PhaseDisk.act_eq hi.1 α
  have hs := sheet_limit d w.seq w.center (hz.trans_le hi.2)
  have ht := ((hr.sub hs).norm.const_mul 2)
  rw [sub_self,norm_zero,mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds he)] with n hn
  exact ⟨polar I α,hz.trans_le hi',hn⟩

end Tangential.SelectEntry
