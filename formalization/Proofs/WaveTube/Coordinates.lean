module
public import Proofs.CylOrder.Gap
public import Proofs.ReflectLift.Jet

/-! Coordinates of the physical tube in units of h in both directions. -/
@[expose] public noncomputable section
namespace Tangential.WaveTube
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}


def slow (h : ℝ) (x : Pt) : Pt := (h*x.2,x.1)
def fast (h : ℝ) (p : Pt) : Pt := (p.2,p.1/h)
def place (g : Geometry) (h : ℝ) (x : Pt) := chart g h (slow h x)
def jac (g : Geometry) (h : ℝ) (x : Pt) := factor g h (slow h x)
def strip (g : Geometry) (h : ℝ) := {x : Pt | |h*x.1| < g.r₀}
def tile (g : Geometry) (h : ℝ) := normalSet g h ×ˢ Ioo 0 (g.ell/h)

lemma invert (hh : 0 < h) (x : Pt) : fast h (slow h x) = x := by
  simp [fast,slow,hh.ne']
lemma back (hh : 0 < h) (p : Pt) : slow h (fast h p) = p := by
  simp [slow,fast,mul_div_cancel₀ _ hh.ne']

def change (hh : 0 < h) : Pt ≃ₜ Pt where
  toFun := slow h
  invFun := fast h
  left_inv := invert hh
  right_inv := back hh
  continuous_toFun := by unfold slow; fun_prop
  continuous_invFun := by unfold fast; fun_prop

lemma strip_open : IsOpen (strip g h) :=
  isOpen_lt (continuous_const.mul continuous_fst).abs continuous_const
lemma tile_measurable : MeasurableSet (tile g h) := normal_open.measurableSet.prod measurableSet_Ioo
lemma tile_strip (hx : x ∈ tile g h) : x ∈ strip g h := hx.1
lemma tile_slab : tile g h ⊆ slab (g.ell/h) := fun _ h => h.2
lemma tile_iff : x ∈ tile g h ↔ x ∈ slab (g.ell/h) ∧ x ∈ strip g h :=
  ⟨fun hx => ⟨hx.2,hx.1⟩,fun hx => ⟨hx.2,hx.1⟩⟩

lemma place_smooth (hg : g.Admissible) (h : ℝ) : ContDiff ℝ ∞ (place g h) :=
  (chart_smooth hg h).comp (f:=slow h) (by unfold slow; fun_prop)
lemma jac_pos (hg : g.Admissible) (hx : x ∈ strip g h) : 0 < jac g h x :=
  factor_pos hg (p:=slow h x) hx
lemma into (hg : g.Admissible) (hx : x ∈ strip g h) : place g h x ∈ zone g :=
  maps hg (x:=slow h x) hx
lemma inside (hg : g.Admissible) (hx : x ∈ strip g h) : place g h x ∈ g.Ω :=
  zone_subset hg (into hg hx)
lemma distance_eq (hg : g.Admissible) (hx : x ∈ strip g h) :
    g.distCurve (place g h x) = |h*x.1| := distance hg (p:=slow h x) hx
lemma place_period (hg : g.Admissible) (hh : 0 < h) (x : Pt) :
    place g h (x.1,x.2+g.ell/h) = place g h x := by
  rw [place,place,slow,slow,slide g hh,chart_period hg]
lemma represent (hg : g.Admissible) (hh : 0 < h) (hx : x ∈ zone g) :
    ∃ z ∈ strip g h, place g h z = x := by
  obtain ⟨p,hp,rfl⟩ := ReflectLift.coordinates (h:=h) ⟨hg,hh⟩ hx
  exact ⟨fast h p,hp,by rw [place,back hh]⟩

lemma near (hv : d.Valid h) (hx : |√h*x.1| ≤ 2) : x ∈ strip g h := by
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hx
  have hq := mul_le_mul_of_nonneg_left hx (sqrt_nonneg h)
  rw [← mul_assoc,mul_self_sqrt hv.1.le,mul_comm _ (2:ℝ)] at hq
  change |h*x.1| < g.r₀
  rw [abs_mul,abs_of_pos hv.1]
  exact hq.trans_lt hv.2.2.1

end Tangential.WaveTube
