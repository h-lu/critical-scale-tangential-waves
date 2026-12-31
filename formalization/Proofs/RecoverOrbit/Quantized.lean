module
public import Proofs.RecoverOrbit.Move

/-! Joint recovery of a root and an approximate profile on an entire period. -/
@[expose] public noncomputable section
namespace Tangential.RecoverOrbit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry PhaseDisk CylPath CapOrbit CapTrack CapDrift CapFinish WaveParam

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D K L M J e ε η I₁ I₂ α β μ q m : ℝ} {f u v : Field}
  {z : ℝ → Pt} {Y : Coordinates} {X : Pt} {i j : ℕ} {b₀ : Waves}

lemma budget (hm : 0 < m) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I J : ℝ, |I-J| ≤ h^(2*(m+1)+1) →
      2*|I-J| ≤ (h^(m+1))^2 ∧ |I-J| ≤ h*h^(m+1) ∧ |I-J| ≤ h^m := by
  filter_upwards [reduce 2 (lt_add_one (2*(m+1))),Wall.Jet.small_one] with h he hh I J hi
  refine ⟨(mul_le_mul_of_nonneg_left hi zero_le_two).trans ?_,hi.trans ?_,hi.trans ?_⟩
  · rw [mul_comm (2:ℝ) (m+1),Real.rpow_mul hh.1.le,Real.rpow_two] at he
    rwa [mul_comm (2:ℝ) (m+1)]
  · rw [mul_comm h,← Real.rpow_add_one hh.1.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by linarith)
  exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by linarith)

theorem quantized (w : Selection d I₁ I₂ B) (hb : I₂ < I₀) (hp : 0 < P) :
    AllOrders fun e h => ∀ u, near w h u → h^P ≤ initial w h u →
      ∃ n I, (waves d).Root g I₀ (P+1) h n I ∧ |I-initial w h u| ≤ e ∧
        ∀ x : Pt, |x.1| ≤ g.ell/h →
          |CapField.value d h (deficit A h u) x - free d h I (arg w h u) x| ≤ e := by
  intro m hm
  obtain ⟨L,hL,hl⟩ := rate_bound d
  obtain ⟨K,hK,hk⟩ := profile_bound d
  let T := K*(1+bound I₀*(L*g.ell))
  filter_upwards [root w hb hp (2*(m+1)+1) (by positivity),follows w (m+1) (by positivity),
    disk_path w,hl,hk,budget hm,reduce (1+T) (lt_add_one m)] with h hr ht hv hl hk he hs u hu hi
  obtain ⟨n,I,hn,hI⟩ := hr u hu hi
  have hz := (hv u hu).1
  have hc : Circuit d h 1 I n := WaveTrial.circuit hz.valid hn
  obtain ⟨h₁,h₂,h₃⟩ := he I _ hI
  refine ⟨n,I,hn,h₃,fun x hx => ?_⟩
  have hu' := move hc.toPath hz hL hl hK hk (Real.rpow_pos_of_pos hz.pos (m+1)) h₁ h₂ (arg w h u) hx
  rw [abs_sub_comm] at hu'
  rw [add_mul,one_mul] at hs
  exact (abs_sub_le _ _ _).trans ((add_le_add (ht u hu x hx) hu').trans hs)

end Tangential.RecoverOrbit
