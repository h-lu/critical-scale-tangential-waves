module
public import Proofs.IndexLimit.Wave

/-! At the lower line use one extra subcritical piece. A single pulse contributes only a bounded cost. -/
@[expose] public noncomputable section
namespace Tangential.IndexLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut IndexBlock

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z D α β : ℝ}
    {p : Data} {F : ℕ → Data} {φ : ℕ → ℕ} {X : ℕ → Pt}

lemma Near.flat (w : Near F (liftLine c.lower)) (hc : c.Lines) (hε : 0 < ε) (A₀ : ℝ) :
    Attains F A₀ (2/c.LStar) ε := by
  have hp := hc.LStar_pos
  obtain ⟨m,hm,ha,he⟩ := counts hp (b:=0) le_rfl hε (2+(2/c.LStar)*0+(1:ℕ)) A₀
  obtain ⟨hl,hu⟩ := defect hp hm (b:=0) le_rfl 1 he
  rw [zero_add] at ha hl hu
  obtain ⟨Y,hY⟩ := flat_grid hc (m:=m) (n:=2*m-2) rfl (by omega)
  have hB := buffer hY
  rw [Cells.U_w₀] at hB
  let N : ℕ := 1+m*2
  let l := (m:ℝ)*c.LStar/N
  have hm' : 0 < m := by omega
  have hN : 0 < (N:ℝ) := by unfold N; positivity
  have h₁ : 0 < l := by unfold l; positivity
  have h₂ : 2*l < c.LStar := by
    unfold l
    rw [← mul_div_assoc,div_lt_iff₀ hN]
    unfold N
    push_cast
    linarith only [hp]
  obtain ⟨δ,hd,hr⟩ := IndexStrip.flat hc h₁ h₂
  have hh := w.upper_many (P:=l) rfl h₁ hd hr N
  rw [show (N:ℝ)*l = m*c.LStar from mul_div_cancel₀ _ hN.ne',mul_one] at hh
  exact ⟨_,ha,_,_,hl,hu,(w.lower hB).and hh⟩

lemma Near.tail (w : Near F U) (hc : c.Lines) (hb : 0 < b)
    (h : ∀ x, b ≤ x.2 → 0 < U x) (hε : 0 < ε) (A₀ : ℝ) :
    Attains F A₀ 0 ε := by
  obtain ⟨n,hn⟩ := w.remainders hc hb
  let T := max A₀ (max b (n/ε))
  have ht : b ≤ T := (le_max_left ..).trans (le_max_right ..)
  have hp : 0 < T := hb.trans_le ht
  have hu := (div_le_iff₀' hε).mp (show (n:ℝ)/ε ≤ T from
    (le_max_right ..).trans (le_max_right ..))
  refine ⟨T,le_max_left ..,0,n,?_,by rwa [zero_add],?_⟩
  · rw [Nat.cast_zero,zero_sub,neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hε.le hp.le)
  filter_upwards [hn,w.zero_tail (T:=T) h hb.le] with i hi hk
  exact ⟨Data.Lower.zero _ _ _,by simpa only [add_zero] using ((hi 0 b hb.le (by simp)).add hk hb.le ht)⟩

lemma Near.pulse (w : Near F (c.U W)) (hc : c.Planar) (hw : W = 0 ∨ Translate W c.Q)
    (hε : 0 < ε) (A₀ : ℝ) : Attains F A₀ 0 ε := by
  rcases hw with rfl|⟨a,rfl⟩
  · refine w.tail hc.1 one_pos (fun x _ => ?_) hε A₀
    simpa only [Cells.U,sub_zero,liftLine] using hc.1.isUpper.pos x.1
  have hq := hc.2.2.2.1
  have hd := ((hq.1 _).mp (((hq.2.1 _).mpr rfl).1)).2
  obtain ⟨R,hR⟩ := hd _ (hc.1.isUpper.pos 0)
  refine w.tail hc.1 (zero_lt_one.trans_le (le_max_left 1 (R-a))) (fun x hx => ?_) hε A₀
  have he : R ≤ mag (x.1,x.2+a) :=
    le_trans (by linarith [(le_max_right 1 (R-a)).trans hx] : R ≤ x.2+a)
      ((le_abs_self _).trans (snd_le_mag (x.1,x.2+a)))
  exact sub_pos.mpr (((le_abs_self _).trans_lt (hR _ he)).trans_le (hc.1.isUpper.minimum _))

end Tangential.IndexLimit
