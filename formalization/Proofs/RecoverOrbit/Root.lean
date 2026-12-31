module
public import Proofs.RecoverOrbit.Angle

/-! Existence of a nearby exact root inside the prescribed power cutoff and the outer margin. -/
@[expose] public noncomputable section
namespace Tangential.RecoverOrbit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry PhaseDisk CylPath CapOrbit CapTrack CapDrift CapFinish WaveParam

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D K L M J e ε η I₁ I₂ α β μ q m : ℝ} {f u v : Field}
  {z : ℝ → Pt} {Y : Coordinates} {X : Pt} {i j : ℕ} {b₀ : Waves}

open Quantized

lemma invert {F : Line} (hd : Decrease F I₀ a C) (hx : I ∈ Icc 0 I₀)
    (hy : J ∈ Icc 0 I₀) : a * |I-J| ≤ |F I - F J| := by
  rcases le_total I J with he|he
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
    exact (hd.secant hx.1 hy.2 he).1.trans (le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr he),abs_sub_comm (F I)]
  exact (hd.secant hy.1 hx.2 he).1.trans (le_abs_self _)

lemma positive_last (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < d.approx.Dh g h I₀ := by
  obtain ⟨a,C,ha,hC,hb⟩ := d.margins
  filter_upwards [d.valid,hb] with h hv hh
  have hz : Path d h 1 I₀ := ⟨hv,right_mem_Icc.mpr zero_le_one,right_mem_Icc.mpr d.range.1.le⟩
  exact Arc.length_positive hz.rate_smooth.continuous
    (fun y => ha.trans_le (hh (1,y,I₀) ⟨hz.slope,hz.act⟩).1.1) d.geo.length

lemma natural {i : ℤ} (hh : 0 < h) (hi : 0 < tau*(i:ℝ)*h) :
    ∃ n : ℕ, 1 ≤ n ∧ tau*(i:ℝ)*h = tau*n*h := by
  have ht : 0 < tau := by unfold tau; positivity
  have hp := pos_of_mul_pos_right (pos_of_mul_pos_left hi hh.le) ht.le
  have hz : 0 < i := by exact_mod_cast hp
  lift i to ℕ using hz.le
  exact ⟨i,by omega,by simp⟩

lemma solve (d : Built g c A I₀) (hh : 0 < h)
    (hd : Decrease (d.approx.Dh g h) I₀ a C) (hu : 0 < d.approx.Dh g h I₀)
    (hi : h^P ≤ J) (hj : J ≤ I₂) (hb : I₂ < I₀) (he : h^(P+1) ≤ h^P/2)
    (h₁ : e ≤ a/2*h^P) (h₂ : e ≤ a*(I₀-I₂)) {i : ℤ}
    (hi' : |d.approx.Dh g h J - tau*(i:ℝ)*h| ≤ e) :
    ∃ n I, (waves d).Root g I₀ (P+1) h n I ∧ a*|I-J| ≤ e := by
  have hj' : J ∈ Icc 0 I₀ := ⟨(Real.rpow_pos_of_pos hh P).le.trans hi,hj.trans hb.le⟩
  have hp := (Real.rpow_pos_of_pos hh (P+1)).le
  have hv := he.trans ((half_le_self (Real.rpow_pos_of_pos hh P).le).trans hi)
  obtain ⟨ha,ht⟩ := abs_le.mp hi'
  have hm : tau*(i:ℝ)*h ∈ Icc (d.approx.Dh g h I₀) (d.approx.Dh g h (h^(P+1))) := by
    constructor
    · linarith only [ht,h₂,(hd.secant hj'.1 le_rfl hj'.2).1,mul_le_mul_of_nonneg_left hj hd.pos.le]
    linarith only [ha,h₁,(hd.secant hp hj'.2 hv).1,mul_le_mul_of_nonneg_left hi hd.pos.le,
      mul_le_mul_of_nonneg_left he hd.pos.le]
  obtain ⟨n,hn,hn'⟩ := natural hh (hu.trans_le hm.1)
  obtain ⟨I,hI,_⟩ := (hd.solve hp (hv.trans hj'.2)).mp hm
  refine ⟨n,I,⟨hn,hI.1,hI.2.trans hn'⟩,(invert hd ⟨hp.trans hI.1.1,hI.1.2⟩ hj').trans ?_⟩
  rw [hI.2,abs_sub_comm]
  exact hi'

theorem root (w : Selection d I₁ I₂ B) (hb : I₂ < I₀) (hp : 0 < P) :
    AllOrders fun e h => ∀ u, near w h u → h^P ≤ initial w h u →
      ∃ n I, (waves d).Root g I₀ (P+1) h n I ∧ |I-initial w h u| ≤ e := by
  intro m hm
  obtain ⟨a,C,ha,hC,hd⟩ := d.frequency.decrease d.geo
  let q := P+m+1
  have hq : 0 < q := by unfold q; positivity
  have hP : P < q := by unfold q; linarith
  have hm' : m < q := by unfold q; linarith
  filter_upwards [turn w hp q hq,w.uniform,positive_last d,hd,Wall.Jet.small_one,
    scale 1 (half_pos one_pos) (lt_add_one P),scale 1 (half_pos ha) hP,
    (tendsto_power hq).eventually (ge_mem_nhds (mul_pos ha (sub_pos.mpr hb))),scale 1 ha hm']
    with h ht hw hu hd hh h₀ h₁ h₂ h₃ u hU hi
  obtain ⟨i,hi'⟩ := ht u hU hi
  simp only [one_mul] at h₀ h₁ h₃
  obtain ⟨n,I,hn,he⟩ := solve d hh.1 (hd 1 (right_mem_Icc.mpr zero_le_one)) hu hi
    ((hw u hU).2 0).le hb (by linarith only [h₀]) h₁ h₂ hi'
  exact ⟨n,I,hn,le_of_mul_le_mul_left (he.trans h₃) ha⟩

end Tangential.RecoverOrbit
