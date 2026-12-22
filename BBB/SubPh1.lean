import BBB.SubLay

/-!
# Canonical configurations of the 50-state machine

The left prefix is a phase bit, a fixed pair and a unary counter.
After the delimiter 01 there is a permanent zero, the complemented
program (least significant bit first), a 00 pair and the initial queue.
The queue's first value is false if the last pair was unavailable.
-/

namespace BBB.Sub

def K (m : ℕ) (b : ℤ) : GCfg (Fin 50) :=
  zc .AG b [] (blank :: Sp :: List.replicate (m - 1) fuelP) true

/-- Left prefix, nearest pair first. -/
def leftPart (flag : Bool) (c : ℕ) : List Pr :=
  List.replicate c (uP false) ++ [Sp, uP flag]

def ready (flag : Bool) (c : ℕ) (P : List Bool) (x : Bool) (F : ℕ) (b : ℤ) :
    GCfg (Fin 50) :=
  zc .O b (uP false :: fuelP :: leftPart flag c)
    ((P.map Bool.not).map uP ++ blank :: uP x :: List.replicate F fuelP) false

end BBB.Sub
