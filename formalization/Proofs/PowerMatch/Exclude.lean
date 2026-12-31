module
public import Proofs.PowerMatch.Chain

/-! A varying index failing the symmetric trial bound would violate frozen spectral comparison. -/
@[expose] public noncomputable section
namespace Tangential.PowerMatch
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerWindow PowerSpace PowerForm

variable {g : Geometry} {c : Cells} {T B C M D₀ : ℝ} {e : Focus g c}
  {q : Line} {n N l : ℕ}


theorem exclude (e : Focus g c) : False := by
  obtain ⟨P⟩ := Wall.Layer.patch_exists e.data.geo
  obtain ⟨M,hM,hq⟩ := guards e.pos
  obtain ⟨B,C,hB,hC,h⟩ := PowerAxis.accuracy e
  let L := allowance e M B C
  have hL : 0 < L := positive e M C hB
  have hg : Tendsto (fun l : ℕ => (4:ℝ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine PowerRank.exclude e (mul_pos hL (PowerFull.base_pos e)) (half_pos e.pos) ?_
  filter_upwards [hg.eventually (eventually_ge_atTop (4:ℝ)),
    hg.eventually (eventually_ge_atTop (8*powerSize e.K 0 0/e.t))] with l hl hh N
  have ht : 1 ≤ (4:ℝ)^l := le_trans (by norm_num) hl
  have ha : 8*powerSize e.K 0 0 ≤ e.t*(4:ℝ)^l := by
    rw [mul_comm e.t]
    exact (div_le_iff₀ e.data.pos).mp hh
  obtain ⟨n,hr,hc⟩ := ((PowerFull.rows P e N l).and (h (4^l) (by positivity))).exists
  have b := hq (4^l) ht
  have he : PowerSpace.budget (L*PowerFull.base e) N l =
      allowance e M B C*PowerSpace.budget (PowerFull.base e) N l := by
    unfold L PowerSpace.budget
    ring
  refine ⟨PowerFull.X P e b n,PowerPure.Y P e b n,?_,PowerFull.initial P e hl b ha n⟩
  rw [loss,he]
  exact chain P ht hM hB hC b hc hr

theorem trials {A : ℝ → Field} {H : Steps} {U F : Solutions}
    (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B H U) (hr : g.Sections c A H U F)
    (i : ℕ → ℕ) (hi : ∀ n, 1 ≤ i n)
    (he : Tendsto (fun n => g.eigenvalue (H n) (U n) (i n)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, LevelSplit.Trials g (H n) (U n) (F n) ε (i n) := by
  by_contra hn
  obtain ⟨e⟩ := focus (LevelPower.reduce hc hg hu hB hs hr i hi he ε hε hn)
  exact exclude e

end Tangential.PowerMatch
