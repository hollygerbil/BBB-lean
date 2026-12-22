import BBB.SubLay

/-!
# Canonical configurations of the 47-state machine

The three phase markers follow a blank pair. Old markers to the left
remain untouched. The complemented program starts immediately after 01.
-/

namespace BBB.Sub

inductive Phase
  | init | mid | last
deriving DecidableEq

def Phase.next : Phase → Phase
  | .init => .mid
  | _ => .last

def K (m : ℕ) (G : List Pr) (b : ℤ) : GCfg (Fin 47) :=
  zc .AG b (blank :: G) (blank :: List.replicate m fuelP) true

/-- Marker, nearest pair first. -/
def marker : Phase → List Pr
  | .init => [blank, Sp, Sp, blank]
  | .mid => [blank, blank, Sp, Sp, blank]
  | .last => [blank, uP false, blank, Sp, Sp, blank]

def leftPart (p : Phase) (c : ℕ) (G : List Pr) : List Pr :=
  List.replicate c (uP false) ++ marker p ++ G

def ready (p : Phase) (c : ℕ) (P : List Bool) (x : Bool)
    (F : ℕ) (G : List Pr) (b : ℤ) : GCfg (Fin 47) :=
  zc .O b (fuelP :: leftPart p c G)
    ((P.map Bool.not).map uP ++ blank :: uP x :: List.replicate F fuelP) false

end BBB.Sub
