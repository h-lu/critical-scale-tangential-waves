module
public import Proofs.Orbits.Fade
public import Proofs.WaveFull

/-! A uniform positive lower bound for all nontrivial periods gives
least periods and the plane classification up to the periodic case. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {V : Line} {c : Cells} {W : Field} {T L : ℝ}

lemma IsUpper.period_floor (hV : IsUpper V) :
    ∃ d : ℝ, 0 < d ∧ ∀ W, PositiveCell V W → Varies W →
      ∀ T : ℝ, 0 < T → Period W T → d ≤ T := by
  obtain ⟨B,hB,hb⟩ := hV.amplitude_cap
  have hp := Real.sqrt_pos.mpr (show 0 < 2*B by positivity)
  refine ⟨tau / Real.sqrt (2*B),div_pos tau_pos hp,fun W hw hv T ht he => ?_⟩
  by_contra! hh
  have hl : Real.sqrt (2*B) < tau/T := by
    rw [lt_div_iff₀ ht,mul_comm]; exact (lt_div_iff₀ hp).mp hh
  have hk := pow_lt_pow_left₀ hl hp.le (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt (by positivity)] at hk
  exact hw.short_period hV (B:=B)
    (fun x => (le_abs_self _).trans ((hw.2.1.le_sup _).trans (hb W hw))) ht
    (by linarith only [hk,hV.pos 0]) he hv

lemma closed_periods (h : Continuous W) : IsClosed {t | Period W t} := by
  have he : {t | Period W t} = ⋂ x : Pt, {t | W (x.1,x.2+t) = W x} := by
    ext t
    simp only [mem_ofPred_eq,mem_iInter,Period,funext_iff,shift]
  rw [he]
  exact isClosed_iInter fun x => isClosed_eq
    (h.comp (continuous_const.prodMk (continuous_const.add continuous_id))) continuous_const

lemma PositiveCell.least_of_period (hw : PositiveCell V W) (hV : IsUpper V) (hv : Varies W)
    (ht : 0 < T) (hp : Period W T) : ∃ L, Least W L := by
  obtain ⟨d,hd,h⟩ := hV.period_floor
  let S := Ici d ∩ {t | Period W t}
  have hc : IsClosed S := isClosed_Ici.inter (closed_periods hw.1.1.continuous)
  have hl := hc.isLeast_csInf ⟨T,h _ hw hv _ ht hp,hp⟩ ⟨d,fun _ hs => hs.1⟩
  exact ⟨_,hd.trans_le hl.1.1,hl.1.2,fun t ht hp => hl.2 ⟨h _ hw hv _ ht hp,hp⟩⟩

lemma Least.unique (h : Least W T) (k : Least W L) : T = L :=
  le_antisymm (h.2.2 _ k.1 k.2.1) (k.2.2 _ h.1 h.2.1)

lemma Least.repeat (h : Least W T) (hl : 0 < L) (hp : Period W L) :
    ∃ n : ℕ, 1 ≤ n ∧ L = n*T := by
  obtain ⟨m,hm⟩ := h.integer hp
  have hpos := pos_of_mul_pos_left (hm ▸ hl : 0 < (m:ℝ)*T) h.1.le
  have hm' : 0 < m := by exact_mod_cast hpos
  exact ⟨m.toNat,by omega,by rwa [← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg hm'.le]⟩

lemma Cells.Lines.line_of_constant (hc : c.Lines) (hw : PositiveCell c.upper W) (hv : ¬ Varies W) :
    W = liftLine c.w₀ := by
  let f := fun s => W (s,0)
  have he : W = liftLine f := funext fun x => not_ne_iff.mp fun h => hv ⟨x.1,x.2,0,h⟩
  rw [he] at hw ⊢
  rw [(hc.deficit.positive_lift_iff hc.isUpper _).mp hw]

theorem Cells.Lines.orbit_alternatives (hc : c.Lines) (hw : PositiveCell c.upper W) :
    W = liftLine c.w₀ ∨ Pulse c.upper W ∨
      ∃ T, Least W T ∧ InfiniteIndex (c.U W) ∧ ¬ MeasureTheory.MemLp (dy W) 2 := by
  by_cases hv : Varies W
  · right
    by_cases h : Aperiodic W
    · exact Or.inl (h.pulse hc hw)
    unfold Aperiodic at h
    push Not at h
    obtain ⟨T,ht,hp⟩ := h
    obtain ⟨L,hl⟩ := hw.least_of_period hc.isUpper hv ht hp
    exact Or.inr ⟨L,hl,hw.infinite hc.isUpper ht hp,hl.not_memLp hw.1.1⟩
  exact Or.inl (hc.line_of_constant hw hv)

end Tangential
