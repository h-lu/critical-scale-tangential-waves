module
public import Proofs.IndexLimit.Persist

/-! Repeated upper bounds and local bracketing of arbitrarily long blocks by a fixed number per period. -/
@[expose] public noncomputable section
namespace Tangential.IndexLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut IndexBlock

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z D α β : ℝ}
    {p : Data} {F : ℕ → Data} {φ : ℕ → ℕ} {X : ℕ → Pt}

def Attains (F : ℕ → Data) (A k ε : ℝ) :=
  ∃ T ≥ A, ∃ i j : ℕ, (k-ε)*T ≤ (i:ℝ) ∧ (j:ℝ) ≤ (k+ε)*T ∧
    ∀ᶠ s in atTop, (F s).Lower 0 T i ∧ (F s).Upper 0 T j

lemma counts (hT : 0 < T) (hb : 0 ≤ b) (hε : 0 < ε) (D A : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ A ≤ b+m*T ∧ D ≤ ε*(b+m*T) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (max (A/T) ((D/ε)/T)))
  have h₁ := (max_lt_iff.mp hm)
  have h₂ := (max_lt_iff.mp h₁.2)
  have h₃ := (div_lt_iff₀ hT).mp h₂.1
  have h₄ := (div_lt_iff₀ hε).mp ((div_lt_iff₀ hT).mp h₂.2)
  exact ⟨m,by exact_mod_cast (show (0:ℝ) < m from h₁.1),by linarith,
    by linarith [mul_nonneg hε.le hb]⟩

namespace Near
variable (w : Near F U)
include w

lemma upper_many (hp : Period U P) (ht : 0 < P) (hd : 0 < δ)
    (h : IndexStrip.Rank P U δ n) (m : ℕ) :
    ∀ᶠ k in atTop, (F k).Upper 0 (m*P) (m*n) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact Eventually.of_forall fun _ => Data.Upper.empty _ le_rfl
  | succ m ih =>
    have hh : shift U (m*P) = U := Repeat.repeat_period hp rfl
    have hm : Matched (shift U (m*P)) := hh.symm ▸ w.matched
    have hw : IndexStrip.Rank P (shift U (m*P)) δ n := by rwa [hh]
    filter_upwards [ih,(w.slide _ hm).upper hd hw] with k hk hk'
    have hl := Data.upper_at one_pos hk'
    rw [one_mul] at hl
    rw [Nat.cast_succ,add_mul,one_mul,Nat.succ_mul]
    exact hk.add hl (by positivity) (by linarith)

lemma zero_tail (h : ∀ x, a ≤ x.2 → 0 < U x) (ha : 0 ≤ a) :
    ∀ᶠ k in atTop, (F k).Upper a T 0 := by
  obtain ⟨e,D,he,_,hb⟩ := w.bounded
  obtain ⟨R,_,hR⟩ := zone he D 0
  have hl : ∀ᶠ k in atTop, ∀ x ∈ rect R 0 T, a ≤ x.2 → 0 ≤ (F k).lo x := by
    refine compact (P:=fun p x => a ≤ x.2 → 0 ≤ p.lo x) R T ?_
    intro φ hφ X x hx
    rcases lt_or_ge x.2 a with ht|ht
    · filter_upwards [((continuous_snd.tendsto x).comp hx).eventually (gt_mem_nhds ht)] with k hk he
      exact (hk.not_ge he).elim
    have hm := (w.along φ hφ X x hx).2.2.1
    filter_upwards [hm.eventually (lt_mem_nhds (mul_pos (by norm_num : (0:ℝ)<2) (h x ht)))]
      with k hk _ using hk.le
  filter_upwards [hb,hl] with k hk hh
  refine Data.Upper.nonneg fun x hx => ?_
  obtain ⟨h₁,h₂,h₃⟩ := hk.confine x hx.1
  refine ⟨he.le.trans h₁,he.le.trans h₂,?_⟩
  rcases lt_or_ge |x.1| R with hs|hs
  · exact hh x ⟨hs,ha.trans_lt hx.2.1,hx.2.2⟩ hx.2.1.le
  exact (hR _ hs).trans h₃

end Near

end Tangential.IndexLimit
