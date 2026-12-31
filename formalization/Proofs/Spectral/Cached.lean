module
public import Proofs.Spectral.Compute

/-! The precomputed integer rows are witnesses. Their equalities to
the original sums are verified individually before use. -/
@[expose] public section
namespace Tangential.Spectral

structure Rows where
  B : List Int
  F : List Int

def Rows.b (x : Rows) (i : Nat) := x.B[i]?.getD 0
def Rows.f (x : Rows) (i : Nat) := x.F[i]?.getD 0

namespace Plan

def cachedGram (p : Plan) (x : Rows) (i : Nat) :=
  sumZ (fun l => weight l*comp p.b l i * x.b l - p.root l i * x.f l) p.n

def cachedResidual (p : Plan) (x : Rows) (i : Nat) :=
  9*scale*(p.diag i * codes i + x.b i) -
    scale*word (comp p.c i) p.n + p.vec i*word p.vec p.n + p.cachedGram x i

def cached (p : Plan) (x : Rows) (i : Nat) :=
  decide (x.b i = word (comp p.b i) p.n) &&
  decide (x.f i = word (p.root i) p.n) &&
  decide ((p.diag i).natAbs ≤ 10^18) && testWord (p.cachedResidual x i) p.n

def batch (p : Plan) (x : Rows) (a m : Nat) := every (fun i => p.cached x (a+i)) m

end Plan
end Tangential.Spectral
