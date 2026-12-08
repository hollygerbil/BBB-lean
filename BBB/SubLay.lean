import BBB.SubZip

/-!
# sub100: quiet runs, walk lemmas, step tactic, layout pieces

Designed by Claude (Anthropic) under Alon Yuval's direction.

`Rq c c'`: some run from `c` to `c'` that never visits the beep state; `Ra c c'`: some run.
Continuation-style single steps `cFR cFL cVR cVL` (and `m`-versions for states that keep the
symbol), the tactic `stp`, right walks `wR` (start at the `f` of the first walked pair, end at
the `f` of the first other pair) and left walks `wL` (entered by a left move from an `f` cell,
end at the `v` of the first other pair).
-/

namespace BBB
namespace Sub

def Rq (c c' : GCfg (Fin 84)) : Prop := ∃ n, RR c c' n false

def Ra (c c' : GCfg (Fin 84)) : Prop := ∃ n e, RR c c' n e

theorem Rq.refl (c : GCfg (Fin 84)) : Rq c c := ⟨0, RR.refl c⟩

theorem Rq.trans {a b c : GCfg (Fin 84)} (h1 : Rq a b) (h2 : Rq b c) : Rq a c := by
  obtain ⟨n, h1⟩ := h1; obtain ⟨m, h2⟩ := h2; exact ⟨n + m, h1.trans' h2⟩

theorem Rq.ra {a b : GCfg (Fin 84)} (h : Rq a b) : Ra a b := by
  obtain ⟨n, h⟩ := h; exact ⟨n, false, h⟩

theorem Ra.trans {a b c : GCfg (Fin 84)} (h1 : Ra a b) (h2 : Ra b c) : Ra a c := by
  obtain ⟨n, e, h1⟩ := h1; obtain ⟨m, e', h2⟩ := h2; exact ⟨n + m, _, h1.trans h2⟩

theorem zc_eq {q : Q} {b : ℤ} {l r l' r' : List Pr} {s : Bool}
    (h1 : l.reverse ++ r = l'.reverse ++ r') (h2 : l.length = l'.length) :
    zc q b l r s = zc q b l' r' s := by
  simp only [zc, h1, h2]

/-! ## Single steps, continuation style -/

theorem cFR {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {w : Bool} {c : GCfg (Fin 84)}
    (h : δr q p.1 = some (w, true, q')) (hq : q ≠ .Ff1)
    (k : Rq (zc q' b l ((w, p.2) :: r) true) c) : Rq (zc q b l (p :: r) false) c := by
  have := sFR (b := b) (l := l) (r := r) h; rw [bf hq] at this
  exact Rq.trans ⟨1, this⟩ k

theorem cFL {q q' : Q} {b : ℤ} {l r : List Pr} {p p' : Pr} {w : Bool} {c : GCfg (Fin 84)}
    (h : δr q p.1 = some (w, false, q')) (hq : q ≠ .Ff1)
    (k : Rq (zc q' b l (p' :: (w, p.2) :: r) true) c) : Rq (zc q b (p' :: l) (p :: r) false) c := by
  have := sFL (b := b) (l := l) (r := r) (p' := p') h; rw [bf hq] at this
  exact Rq.trans ⟨1, this⟩ k

theorem cVR {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {w : Bool} {c : GCfg (Fin 84)}
    (h : δr q p.2 = some (w, true, q')) (hq : q ≠ .Ff1)
    (k : Rq (zc q' b ((p.1, w) :: l) r false) c) : Rq (zc q b l (p :: r) true) c := by
  have := sVR (b := b) (l := l) (r := r) h rfl; rw [bf hq] at this
  exact Rq.trans ⟨1, this⟩ k

theorem cVL {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {w : Bool} {c : GCfg (Fin 84)}
    (h : δr q p.2 = some (w, false, q')) (hq : q ≠ .Ff1)
    (k : Rq (zc q' b l ((p.1, w) :: r) false) c) : Rq (zc q b l (p :: r) true) c := by
  have := sVL (b := b) (l := l) (r := r) h; rw [bf hq] at this
  exact Rq.trans ⟨1, this⟩ k

/-- Moves that keep the symbol, for a symbolic cell. -/
theorem cFRm {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {c : GCfg (Fin 84)}
    (h : ∀ x, δr q x = some (x, true, q')) (hq : q ≠ .Ff1)
    (k : Rq (zc q' b l (p :: r) true) c) : Rq (zc q b l (p :: r) false) c :=
  cFR (h p.1) hq k

theorem cFLm {q q' : Q} {b : ℤ} {l r : List Pr} {p p' : Pr} {c : GCfg (Fin 84)}
    (h : ∀ x, δr q x = some (x, false, q')) (hq : q ≠ .Ff1)
    (k : Rq (zc q' b l (p' :: p :: r) true) c) : Rq (zc q b (p' :: l) (p :: r) false) c :=
  cFL (h p.1) hq k

theorem cVRm {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {c : GCfg (Fin 84)}
    (h : ∀ x, δr q x = some (x, true, q')) (hq : q ≠ .Ff1)
    (k : Rq (zc q' b (p :: l) r false) c) : Rq (zc q b l (p :: r) true) c :=
  cVR (h p.2) hq k

theorem cVLm {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {c : GCfg (Fin 84)}
    (h : ∀ x, δr q x = some (x, false, q')) (hq : q ≠ .Ff1)
    (k : Rq (zc q' b l (p :: r) false) c) : Rq (zc q b l (p :: r) true) c :=
  cVL (h p.2) hq k

/-- Rows that write a constant, for a symbolic cell. -/
theorem cFRc {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {w : Bool} {c : GCfg (Fin 84)}
    (h : ∀ x, δr q x = some (w, true, q')) (hq : q ≠ .Ff1)
    (k : Rq (zc q' b l ((w, p.2) :: r) true) c) : Rq (zc q b l (p :: r) false) c :=
  cFR (h p.1) hq k

theorem cFLc {q q' : Q} {b : ℤ} {l r : List Pr} {p p' : Pr} {w : Bool} {c : GCfg (Fin 84)}
    (h : ∀ x, δr q x = some (w, false, q')) (hq : q ≠ .Ff1)
    (k : Rq (zc q' b l (p' :: (w, p.2) :: r) true) c) : Rq (zc q b (p' :: l) (p :: r) false) c :=
  cFL (h p.1) hq k

theorem cVRc {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {w : Bool} {c : GCfg (Fin 84)}
    (h : ∀ x, δr q x = some (w, true, q')) (hq : q ≠ .Ff1)
    (k : Rq (zc q' b ((p.1, w) :: l) r false) c) : Rq (zc q b l (p :: r) true) c :=
  cVR (h p.2) hq k

theorem cVLc {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {w : Bool} {c : GCfg (Fin 84)}
    (h : ∀ x, δr q x = some (w, false, q')) (hq : q ≠ .Ff1)
    (k : Rq (zc q' b l ((p.1, w) :: r) false) c) : Rq (zc q b l (p :: r) true) c :=
  cVL (h p.2) hq k

theorem allB {q q' : Q} {f : Bool → Bool} {d : Bool} (h0 : δr q false = some (f false, d, q'))
    (h1 : δr q true = some (f true, d, q')) : ∀ x, δr q x = some (f x, d, q') := by
  intro x; cases x
  · exact h0
  · exact h1

theorem allK {q q' : Q} {w d : Bool} (h0 : δr q false = some (w, d, q'))
    (h1 : δr q true = some (w, d, q')) : ∀ _x : Bool, δr q _x = some (w, d, q') := by
  intro x; cases x
  · exact h0
  · exact h1

/-- One step: a concrete row, or a row that keeps a symbolic cell / writes a constant. -/
macro "stp" : tactic => `(tactic| first
  | refine cFR (by rfl) (by decide) ?_
  | refine cFL (by rfl) (by decide) ?_
  | refine cVR (by rfl) (by decide) ?_
  | refine cVL (by rfl) (by decide) ?_
  | refine cFRm (allB (f := id) (by rfl) (by rfl)) (by decide) ?_
  | refine cFLm (allB (f := id) (by rfl) (by rfl)) (by decide) ?_
  | refine cVRm (allB (f := id) (by rfl) (by rfl)) (by decide) ?_
  | refine cVLm (allB (f := id) (by rfl) (by rfl)) (by decide) ?_
  | refine cFRc (allK (by rfl) (by rfl)) (by decide) ?_
  | refine cFLc (allK (by rfl) (by rfl)) (by decide) ?_
  | refine cVRc (allK (by rfl) (by rfl)) (by decide) ?_
  | refine cVLc (allK (by rfl) (by rfl)) (by decide) ?_)

/-! ## Walks -/

theorem wR {X Xv : Q} {b : ℤ} (g : Pr → Pr) (hX : X ≠ .Ff1) (hXv : Xv ≠ .Ff1)
    (xs l r : List Pr) (h : ∀ p ∈ xs, δr X p.1 = some ((g p).1, true, Xv) ∧
      δr Xv p.2 = some ((g p).2, true, X)) :
    Rq (zc X b l (xs ++ r) false) (zc X b ((xs.map g).reverse ++ l) r false) :=
  ⟨_, walkR g hX hXv xs l r h⟩

/-- Right walk followed by more. -/
theorem kR {X Xv : Q} {b : ℤ} (g : Pr → Pr) (hX : X ≠ .Ff1) (hXv : Xv ≠ .Ff1)
    {xs l r : List Pr} {c : GCfg (Fin 84)} (h : ∀ p ∈ xs, δr X p.1 = some ((g p).1, true, Xv) ∧
      δr Xv p.2 = some ((g p).2, true, X))
    (k : Rq (zc X b ((xs.map g).reverse ++ l) r false) c) : Rq (zc X b l (xs ++ r) false) c :=
  (wR g hX hXv xs l r h).trans k

/-- Left walk over `rys` (nearest first), entered by `Y` at the `f` of `z`. -/
theorem wL {Xv : Q} {X : Pr → Q} {b : ℤ} (g : Pr → Pr) (hXv : Xv ≠ .Ff1)
    (hX : ∀ x, X x ≠ .Ff1) :
    ∀ (rys : List Pr) {Y : Q} {z : Pr} {w : Bool} (q : Pr) (l r : List Pr),
    δr Y z.1 = some (w, false, Xv) → Y ≠ .Ff1 →
    (∀ x ∈ rys, δr Xv x.2 = some ((g x).2, false, X x) ∧ δr (X x) x.1 = some ((g x).1, false, Xv)) →
    Rq (zc Y b (rys ++ q :: l) (z :: r) false)
      (zc Xv b l (q :: (rys.map g).reverse ++ (w, z.2) :: r) true)
  | [], Y, z, w, q, l, r, hY, hYq, _ => by
    have := sFL (b := b) (l := l) (r := r) (p' := q) hY; rw [bf hYq] at this
    simp only [List.nil_append, List.map_nil, List.reverse_nil]; exact ⟨1, this⟩
  | x :: xs, Y, z, w, q, l, r, hY, hYq, h => by
    obtain ⟨h1, h2⟩ := h x (by simp)
    have s1 := sFL (b := b) (l := xs ++ q :: l) (r := r) (p' := x) hY
    rw [bf hYq] at s1
    have s2 := sVL (b := b) (l := xs ++ q :: l) (r := (w, z.2) :: r) h1
    rw [bf hXv] at s2
    have s3 := wL (b := b) g hXv hX xs (Y := X x) (z := (x.1, (g x).2)) (w := (g x).1) q l
      ((w, z.2) :: r) h2 (hX x) (fun y hy => h y (by simp [hy]))
    have := (Rq.trans ⟨1, s1⟩ ⟨1, s2⟩).trans s3
    simpa using this

/-- Left walk followed by more. -/
theorem kL {Y Xv : Q} {X : Pr → Q} {b : ℤ} (g : Pr → Pr) (hXv : Xv ≠ .Ff1)
    (hX : ∀ x, X x ≠ .Ff1) {rys : List Pr} {z : Pr} {w : Bool} {q : Pr} {l r : List Pr}
    {c : GCfg (Fin 84)} (hY : δr Y z.1 = some (w, false, Xv)) (hYq : Y ≠ .Ff1)
    (h : ∀ x ∈ rys, δr Xv x.2 = some ((g x).2, false, X x) ∧ δr (X x) x.1 = some ((g x).1, false, Xv))
    (k : Rq (zc Xv b l (q :: (rys.map g).reverse ++ (w, z.2) :: r) true) c) :
    Rq (zc Y b (rys ++ q :: l) (z :: r) false) c :=
  (wL g hXv hX rys q l r hY hYq h).trans k

/-- Left walk that may visit the beep state. -/
theorem wLa {Xv : Q} {X : Pr → Q} {b : ℤ} (g : Pr → Pr) :
    ∀ (rys : List Pr) {Y : Q} {z : Pr} {w : Bool} (q : Pr) (l r : List Pr),
    δr Y z.1 = some (w, false, Xv) →
    (∀ x ∈ rys, δr Xv x.2 = some ((g x).2, false, X x) ∧ δr (X x) x.1 = some ((g x).1, false, Xv)) →
    Ra (zc Y b (rys ++ q :: l) (z :: r) false)
      (zc Xv b l (q :: (rys.map g).reverse ++ (w, z.2) :: r) true)
  | [], Y, z, w, q, l, r, hY, _ => by
    have := sFL (b := b) (l := l) (r := r) (p' := q) hY
    simp only [List.nil_append, List.map_nil, List.reverse_nil]; exact ⟨1, _, this⟩
  | x :: xs, Y, z, w, q, l, r, hY, h => by
    obtain ⟨h1, h2⟩ := h x (by simp)
    have s1 := sFL (b := b) (l := xs ++ q :: l) (r := r) (p' := x) hY
    have s2 := sVL (b := b) (l := xs ++ q :: l) (r := (w, z.2) :: r) h1
    have s3 := wLa (b := b) g xs (Y := X x) (z := (x.1, (g x).2)) (w := (g x).1) q l
      ((w, z.2) :: r) h2 (fun y hy => h y (by simp [hy]))
    have := (Ra.trans ⟨1, _, s1⟩ ⟨1, _, s2⟩).trans s3
    simpa using this

/-! ## Layout pieces -/

/-- Read bit / committed bit / dead pair (`rP true`) / fuel (`rP true`). -/
notation "rP" => Prod.mk false
/-- Unread bit / data / C bit. -/
notation "uP" => Prod.mk true
notation "fuelP" => ((false, true) : Pr)
notation "Sp" => ((true, true) : Pr)

theorem Rq.of_l {q : Q} {b : ℤ} {l l' r : List Pr} {s : Bool} {c : GCfg (Fin 84)}
    (h : Rq (zc q b l' r s) c) (e : l = l') : Rq (zc q b l r s) c := e ▸ h

theorem Rq.of_r {q : Q} {b : ℤ} {l r r' : List Pr} {s : Bool} {c : GCfg (Fin 84)}
    (h : Rq (zc q b l r' s) c) (e : r = r') : Rq (zc q b l r s) c := e ▸ h

theorem Rq.fin {q : Q} {b : ℤ} {l r l' r' : List Pr} {s : Bool} (e1 : l = l') (e2 : r = r') :
    Rq (zc q b l r s) (zc q b l' r' s) := e1 ▸ e2 ▸ Rq.refl _

theorem Ra.of_l {q : Q} {b : ℤ} {l l' r : List Pr} {s : Bool} {c : GCfg (Fin 84)}
    (h : Ra (zc q b l' r s) c) (e : l = l') : Ra (zc q b l r s) c := e ▸ h

/-! ## Walk hypotheses, piece by piece -/

theorem fa_map {f : Bool → Pr} {H : Pr → Prop} (h : ∀ c, H (f c)) (L : List Bool) :
    ∀ p ∈ L.map f, H p := by
  intro p hp; obtain ⟨c, -, rfl⟩ := List.mem_map.1 hp; exact h c

theorem fa_rep {x : Pr} {H : Pr → Prop} (h : H x) (n : ℕ) : ∀ p ∈ List.replicate n x, H p := by
  intro p hp; rw [(List.mem_replicate.1 hp).2]; exact h

theorem fa_rev {xs : List Pr} {H : Pr → Prop} (h : ∀ p ∈ xs, H p) : ∀ p ∈ xs.reverse, H p :=
  fun p hp => h p (List.mem_reverse.1 hp)

theorem fa_app {xs ys : List Pr} {H : Pr → Prop} (h1 : ∀ p ∈ xs, H p) (h2 : ∀ p ∈ ys, H p) :
    ∀ p ∈ xs ++ ys, H p := by
  intro p hp; rcases List.mem_append.1 hp with h | h
  · exact h1 p h
  · exact h2 p h

theorem fa_cons {x : Pr} {xs : List Pr} {H : Pr → Prop} (h1 : H x) (h2 : ∀ p ∈ xs, H p) :
    ∀ p ∈ x :: xs, H p := by
  intro p hp; rcases List.mem_cons.1 hp with rfl | h
  · exact h1
  · exact h2 p h

theorem fa_nil {H : Pr → Prop} : ∀ p ∈ ([] : List Pr), H p := by simp

/-- Discharge a walk hypothesis over a list built from maps, replicates, reverses. -/
macro "fa" : tactic => `(tactic| repeat (first
  | exact fa_nil
  | refine fa_app ?_ ?_
  | refine fa_cons ?_ ?_
  | refine fa_rev ?_
  | refine fa_rep ?_ _
  | refine fa_map ?_ _
  | (intro c; cases c <;> exact ⟨rfl, rfl⟩)
  | exact ⟨rfl, rfl⟩
  | (intro c; rfl)
  | rfl))

theorem hyp0L {Xv X : Q} (h1 : ∀ c, δr Xv c = some (c, false, X))
    (h2 : δr X false = some (false, false, Xv)) {ys : List Pr} (h : ∀ y ∈ ys, y.1 = false) :
    ∀ x ∈ ys, δr Xv x.2 = some ((id x).2, false, (fun _ => X) x) ∧
      δr ((fun _ => X) x) x.1 = some ((id x).1, false, Xv) := by
  intro x hx; refine ⟨h1 x.2, ?_⟩; simp only [id, h x hx]; exact h2

theorem hyp0R {X Xv : Q} (h1 : δr X false = some (false, true, Xv))
    (h2 : ∀ c, δr Xv c = some (c, true, X)) {ys : List Pr} (h : ∀ y ∈ ys, y.1 = false) :
    ∀ p ∈ ys, δr X p.1 = some ((id p).1, true, Xv) ∧ δr Xv p.2 = some ((id p).2, true, X) := by
  intro x hx; refine ⟨?_, h2 x.2⟩; simp only [id, h x hx]; exact h1

/-- Crossing a nonempty block of `f = 0` pairs: the first by `X1`, the rest by `X2`/`X2v`
(rows of `X1` and `X2` on `0` agree), writing `wf` on every `f`. -/
theorem cross {X1 X2 X2v : Q} {wf : Bool} {b : ℤ} (h1 : δr X1 false = some (wf, true, X2v))
    (h2 : δr X2 false = some (wf, true, X2v)) (hv : ∀ c, δr X2v c = some (c, true, X2))
    (q1 : X1 ≠ .Ff1) (q2 : X2 ≠ .Ff1) (q3 : X2v ≠ .Ff1) {Y0 l r : List Pr} (hne : Y0 ≠ [])
    (hf : ∀ y ∈ Y0, y.1 = false) {c : GCfg (Fin 84)}
    (k : Rq (zc X2 b ((Y0.map (fun y => (wf, y.2))).reverse ++ l) r false) c) :
    Rq (zc X1 b l (Y0 ++ r) false) c := by
  obtain ⟨y, Yt, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hy : y.1 = false := hf y (by simp)
  obtain ⟨y1, y2⟩ := y
  simp only at hy; subst hy
  refine cFR h1 q1 ?_
  refine cVR (hv y2) q3 ?_
  refine kR (X := X2) (Xv := X2v) (fun y => (wf, y.2)) q2 q3 ?_ ?_
  · intro p hp
    have : p.1 = false := hf p (by simp [hp])
    exact ⟨by rw [this]; exact h2, hv p.2⟩
  · refine Rq.of_l k ?_
    simp

/-- `kR` with the states inferred (hypothesis first). -/
theorem kR' {X Xv : Q} {b : ℤ} (g : Pr → Pr) {xs l r : List Pr} {c : GCfg (Fin 84)}
    (h : ∀ p ∈ xs, δr X p.1 = some ((g p).1, true, Xv) ∧ δr Xv p.2 = some ((g p).2, true, X))
    (hX : X ≠ .Ff1) (hXv : Xv ≠ .Ff1)
    (k : Rq (zc X b ((xs.map g).reverse ++ l) r false) c) : Rq (zc X b l (xs ++ r) false) c :=
  (wR g hX hXv xs l r h).trans k

/-- `cross` with the states inferred (hypotheses first). -/
theorem cross' {X1 X2 X2v : Q} {wf : Bool} {b : ℤ} (h1 : δr X1 false = some (wf, true, X2v))
    (hv : ∀ c, δr X2v c = some (c, true, X2)) (h2 : δr X2 false = some (wf, true, X2v))
    (q1 : X1 ≠ .Ff1) (q2 : X2 ≠ .Ff1) (q3 : X2v ≠ .Ff1) {Y0 l r : List Pr} (hne : Y0 ≠ [])
    (hf : ∀ y ∈ Y0, y.1 = false) {c : GCfg (Fin 84)}
    (k : Rq (zc X2 b ((Y0.map (fun y => (wf, y.2))).reverse ++ l) r false) c) :
    Rq (zc X1 b l (Y0 ++ r) false) c :=
  cross h1 h2 hv q1 q2 q3 hne hf k

theorem zc_blank2 (q : Q) (b : ℤ) (l r : List Pr) (side : Bool) :
    zc q b l (r ++ [(false, false)]) side = zc q b l r side := by
  rw [zc_eq (l' := l) (r' := r ++ [blank]) (by simp [blank]) rfl]
  unfold zc
  rw [show l.reverse ++ (r ++ [blank]) = (l.reverse ++ r) ++ [blank] by simp, tapeOf_blank]

theorem glast (L : List Bool) (a : Bool) : (L ++ [a]).getLast? = some a := by simp

theorem rep_cons (d : ℕ) (a : Pr) (X : List Pr) :
    a :: (List.replicate d a ++ X) = List.replicate d a ++ a :: X := by
  rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc,
    List.singleton_append]

end Sub
end BBB
