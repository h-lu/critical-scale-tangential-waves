module
public import Proofs.RecoverOrbit.Threshold

/-! Uniform tracking over the whole stretched period before imposing an action lower bound. -/
@[expose] public noncomputable section
namespace Tangential.RecoverOrbit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry PhaseDisk CylPath CapOrbit CapTrack CapDrift CapFinish WaveParam

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D K L M J e ε η I₁ I₂ α β μ q m : ℝ} {f u v : Field}
  {z : ℝ → Pt} {Y : Coordinates} {X : Pt} {i j : ℕ} {b₀ : Waves}

lemma loss_sq (hL : 0 < L) (he : 0 < e) (hh : h ∈ Ioc (0:ℝ) 1) (I₀ : ℝ) :
    loss I₀ L (e/h) * h^2 ≤ loss I₀ L e := by
  have hp := hh.1
  have ht : loss I₀ L (e/h) * h^2 = 4*(h+L*(2*bound I₀*e)*bound I₀)*e := by
    unfold loss
    field_simp
  rw [ht]
  unfold loss
  gcongr
  exact hh.2

lemma long_loss (hL : 0 < L) (he : 0 < e) (I₀ m : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), loss I₀ L (e/h) * h^(m+1+2) ≤ h^m := by
  filter_upwards [Wall.Jet.small_one,reduce (loss I₀ L e) (lt_add_one m)] with h hh ht
  rw [Real.rpow_add hh.1,Real.rpow_two,mul_comm (h^(m+1)),← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (loss_sq hL he hh _) (by have := hh.1; positivity)) ht

variable (w : Selection d I₁ I₂ B)

lemma disk_path :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, near w h u →
      Path d h 1 (initial w h u) ∧ disk (w.Y h u) I₀ ∧ Differentiable ℝ (w.Y h u) := by
  filter_upwards [projected w,d.valid] with h hp hv u hu
  have hd : disk (w.Y h u) I₀ := fun t => ((hp u hu).2.2 t).1.1.le
  exact ⟨path hv (hd _),hd,(hp u hu).1.differentiable (by simp)⟩

lemma tracks :
    AllOrders fun e h => ∀ u, near w h u → ∀ t, |t| ≤ g.ell/h →
      ‖w.Y h u t - model w h u t‖ ≤ e := by
  intro m hm
  obtain ⟨L,hL,hl⟩ := rate_bound d
  filter_upwards [disk_path w,controlled w (m+1+2) (by positivity),hl,
    long_loss hL d.geo.length I₀ m] with h hw he ht hl u hu t hT
  obtain ⟨hx,hz,hd⟩ := hw u hu
  exact (CapTrack.compare hx hd hz (fun t => (he u hu t).1) hL ht
    (y:=0) rfl (model_start w h u) (by simpa only [sub_zero] using hT)).trans hl

lemma follows :
    AllOrders fun e h => ∀ u, near w h u → ∀ x : Pt, |x.1| ≤ g.ell/h →
      |CapField.value d h (deficit A h u) x - free d h (initial w h u) (arg w h u) x| ≤ e := by
  intro m hm
  obtain ⟨K,hK,hk⟩ := profile_bound d
  filter_upwards [disk_path w,controlled w (m+1) (by positivity),tracks w (m+1) (by positivity),
    hk,reduce (1+K) (lt_add_one m)] with h hw he ht hk hr u hu x hx
  obtain ⟨hp,hz,_⟩ := hw u hu
  have hl := hk (h*x.1) x.2 _ (model w h u x.1) (hz x.1)
    ((zed_act hp.act.1 _ _ _ _).trans_le hp.act.2)
  rw [free_eq]
  rw [add_mul,one_mul] at hr
  exact (abs_sub_le _ (d.W h (1,h*x.1,x.2,w.Y h u x.1)) _).trans
    ((add_le_add ((he u hu x.1).2 x.2) (hl.trans
      (mul_le_mul_of_nonneg_left (ht u hu x.1 hx) hK.le))).trans hr)

lemma almost :
    AllOrders fun e h => ∀ u, near w h u →
      ‖polar (initial w h u) (d.approx.Dh g h (initial w h u)/h+arg w h u) -
        polar (initial w h u) (arg w h u)‖ ≤ e := by
  intro m hm
  filter_upwards [tracks w m hm,projected w,d.valid] with h ht hp hv u hu
  have hl := div_pos d.geo.length hv.1
  have he := ht u hu _ (le_of_eq (abs_of_pos hl))
  rw [model_end w hv.1,show w.Y h u (g.ell/h) = w.Y h u 0 by simpa using (hp u hu).2.1 0,
    norm_sub_rev] at he
  rw [show polar (initial w h u) (arg w h u) = w.Y h u 0 from represent _]
  exact he

end Tangential.RecoverOrbit
