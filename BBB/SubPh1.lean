import BBB.SubLay
import BBB.SubRound

/-!
# Canonical configurations of the 45-state machine

In the last phase a four-pair marker precedes the unary counter. After the 01 delimiter
the program pairs store the logical countdown bits directly, low bit first.
-/

namespace BBB.Sub

/-- The phase marker, nearest pair first. -/
def marker : Phase → List Pr
  | .init => []
  | .last => [blank, Sp, Sp, fuelP]

def leftPart (p : Phase) (c : ℕ) : List Pr :=
  Sp :: (List.replicate c Sp ++ marker p)

def ready (p : Phase) (c : ℕ) (P : List Bool) (x : Bool)
    (F : ℕ) (b : ℤ) : GCfg (Fin 45) :=
  zc .O b (fuelP :: leftPart p c)
    (P.map uP ++ blank :: uP x :: List.replicate F fuelP) false

/-- At D the first flag has already been raised, including on exhaustion. -/
def Dtail (f : ℕ) : List Pr :=
  uP (decide (0 < f)) :: List.replicate (f - 1) fuelP

end BBB.Sub
