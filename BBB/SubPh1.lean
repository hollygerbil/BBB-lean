import BBB.SubLay
import BBB.SubRound

/-!
# Canonical configurations of the 46-state machine

A four-pair phase marker precedes a unary counter. After the 01 delimiter
the program pairs store the logical countdown bits directly, low bit first.
-/

namespace BBB.Sub

/-- The phase marker, nearest pair first. -/
def marker : Phase → List Pr
  | .init => [Sp, uP false, Sp, fuelP]
  | .mid => [Sp, fuelP, Sp, fuelP]
  | .last => [Sp, blank, Sp, fuelP]

def leftPart (p : Phase) (c : ℕ) : List Pr :=
  List.replicate c (uP false) ++ marker p

def ready (p : Phase) (c : ℕ) (P : List Bool) (x : Bool)
    (F : ℕ) (b : ℤ) : GCfg (Fin 46) :=
  zc .O b (fuelP :: leftPart p c)
    (P.map uP ++ blank :: uP x :: List.replicate F fuelP) false

/-- At D the first flag has already been raised, including on exhaustion. -/
def Dtail (f : ℕ) : List Pr :=
  uP (decide (0 < f)) :: List.replicate (f - 1) fuelP

end BBB.Sub
