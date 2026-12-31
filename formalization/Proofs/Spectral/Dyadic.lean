module
public import Proofs.Spectral.Compute
public import Proofs.Certificate.Dyadic

/-! The same slice of the same signed product, with dyadic division. -/
@[expose] public section
namespace Tangential.Spectral.Dyadic
open Certificate

def win (v : Int) (n : Nat) :=
  Certificate.Dyadic.low (Certificate.Dyadic.down (2*v) (bits*n)) (bits*25+1)

theorem win_eq (v : Int) (n : Nat) : win v n = window v n := by
  have h (k : Nat) : Int.ofNat (2^(k+1)) = 2 * Int.ofNat (2^k) := by
    rw [Nat.pow_succ, Nat.mul_comm _ 2]
    rfl
  rw [win, Certificate.Dyadic.low_eq, Certificate.Dyadic.down_eq, window, digits, digits, h]

def row (q : Query) (j : Nat) : Slice :=
  let n := q.off + q.s*j
  ⟨win q.x n, win q.y n, win q.z n, q.d⟩

def query (q : Query) (u : Table) (n : Nat) :=
  every (fun j => testRow (row q j) (fetch u j)) n

theorem query_eq (q : Query) (u : Table) (n : Nat) : query q u n = testQuery q u n := by
  simp only [query, testQuery, row, Query.row, win_eq]

def inputs (p : Plan) (g : Grid) (l : Table) :=
  decide (0 < p.lo) && decide (4500 ≤ p.lo * Int.ofNat p.height) && decide (p.n ≤ 200) &&
  admissible g l && query (first g l) p.b (2*p.height) &&
  query (second g l) p.c (2*p.height)

theorem inputs_eq (p : Plan) (g : Grid) (l : Table) : inputs p g l = p.inputs g l := by
  simp only [inputs, Plan.inputs, query_eq]

end Tangential.Spectral.Dyadic
