module
public import Std

public section

/-!
# Uniform sparsity for the moving-modulus recurrence A096535

The two coordinates of state n are the terms at n and n+1. The modulus
in the update is n+2. In [s,s+X), visits counts each index at most once
when the term lies within K of i·r/q for some r in {0,...,q}. The set
of indices that hit a fixed value or a fixed grid has upper Banach
density zero. Whether every nonnegative integer recurs infinitely
often remains open.

This independent specification is used only for statement comparison.
-/
namespace CarryEnd

@[expose] def fibPair : Nat → Nat × Nat :=
  Nat.rec (motive := fun _n => Nat × Nat) (0,1)
    (fun _n p => (p.2, p.1 + p.2))

end CarryEnd

namespace CarryBridge

@[expose] def state : Nat → Int × Int :=
  Nat.rec (motive := fun _n => Int × Int) (1,1)
    (fun n v => (v.2, (v.1+v.2) % ((n:Int)+2)))

@[expose] def seq (i : Int) : Int := (state i.toNat).1

@[expose] def F (n : Nat) : Int := ((CarryEnd.fibPair n).1:Int)

end CarryBridge

namespace ReturnWindow
open CarryBridge

@[expose] def interval (s : Int) (X : Nat) : List Int :=
  Nat.rec (motive := fun _n => Int → List Int)
    (fun _s => []) (fun _n tail a => a :: tail (a+1)) X s

@[expose] def gridAt (q K : Nat) (i : Int) : Bool :=
  (List.range (q+1)).any (fun r =>
    decide (-((q:Int)*K) ≤ (q:Int)*seq i - i*r ∧
            (q:Int)*seq i - i*r ≤ (q:Int)*K))

@[expose] def visits (s X q K : Nat) : Nat :=
  ((interval s X).filter (gridAt q K)).length

@[expose] def occurrences (s X k : Nat) : Nat :=
  ((interval s X).filter (fun i => decide (seq i = (k:Int)))).length

@[expose] def cap (q : Int) (g : Nat) : Nat := (4*q*q+1).toNat+8*g

@[expose] def cutoff (w : Nat) (q K : Int) : Nat := ((2*K+5)*(q*F w)).toNat

theorem gridSparsity (q K : Nat) (qp : 1 ≤ q) (r : Nat) :
    ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X → ∀ s : Nat, r * visits s X q K < X := by sorry

theorem valueSparsity (k r : Nat) :
    ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X → ∀ s : Nat, r * occurrences s X k < X := by sorry

theorem translatedBound (q K g : Nat) (qp : 1 ≤ q)
    (big : 2*(q:Int)*(2*(K:Int)+9) < (2:Int)^g) (s X w : Nat) :
    visits s X q K ≤ cutoff w q K + cap q g * ((X+w)/(w+1)) := by sorry

theorem logBound (q K g : Nat) (qp : 1 ≤ q)
    (big : 2*(q:Int)*(2*(K:Int)+9) < (2:Int)^g) (s X : Nat) (pos : 0 < X) :
    (X.log2 + 1) * visits s X q K ≤ cap q g * X := by sorry

theorem windowBound (q K g : Nat) (qp : 1 ≤ q)
    (big : 2*(q:Int)*(2*(K:Int)+9) < (2:Int)^g) (s w : Nat)
    (late : cutoff w q K ≤ s) :
    visits s (w+1) q K ≤ cap q g := by sorry

end ReturnWindow
