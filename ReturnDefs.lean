module
public import CarryBridge

public section

/-!
Integer version of the return-window argument.
Throughout this file intervals have inclusive, absolute endpoints.
-/
namespace ReturnWindow
open CarryBridge

@[expose] def Near (q K i : Int) : Prop :=
  ∃ r : Int, 0 ≤ r ∧ r ≤ q ∧
    -(q*K) ≤ q*seq i - i*r ∧ q*seq i - i*r ≤ q*K

@[expose] def Bounded (s t K : Int) (f : Int → Int) : Prop :=
  ∀ i, s ≤ i → i ≤ t → -K ≤ f i ∧ f i ≤ K

@[expose] def Rec (s t : Int) (f g : Int → Int) : Prop :=
  ∀ i, s ≤ i → i+2 ≤ t → f i + f (i+1) - f (i+2) = g i

@[expose] def carry (D i : Int) : Int := D * bit (i+2)
@[expose] def err (D : Int) (z : Int → Int) (i : Int) : Int := D * seq i - i*z i

@[expose] def Grid (s t D q K : Int) (z : Int → Int) : Prop :=
  ∀ i, s ≤ i → i ≤ t → Near q K i → D ∣ q*z i

@[expose] def Band (s t D : Int) (z : Int → Int) : Prop :=
  ∀ i, s ≤ i → i ≤ t → 0 ≤ z i ∧ z i ≤ D

@[expose] def ModPeriod (s t D p : Int) (z : Int → Int) : Prop :=
  ∀ i, s ≤ i → i+p ≤ t → D ∣ z (i+p) - z i

structure Frame (s t D q K : Int) (z : Int → Int) : Prop where
  s2 : 2 ≤ s
  st : s < t
  pos : 0 < D
  qpos : 0 < q
  kn : 0 ≤ K
  recZ : Rec s t z (carry D)
  band : Band s t D z
  small : Bounded s t ((2*K+9)*D) (err D z)
  grid : Grid s t D q K z

@[expose] def HitList (s t q K : Int) (xs : List Int) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ i ∈ xs, s ≤ i ∧ i ≤ t ∧ Near q K i

end ReturnWindow
