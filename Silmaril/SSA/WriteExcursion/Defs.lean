module

public import Silmaril.SSA.HavocDerivations.Response.Defs

/-! # An exact two-cell test for changing a written value

Independent work in Neel Krishnaswami's concurrent *ssa-v2*,
`notes/concurrent/equations.md` §§4.7–4.8 at
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md).
-/

@[expose] public section
noncomputable section

namespace SSA.WriteExcursion

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
local notation "T" => thr A
variable {Γ : Ctx sig} {k : sig.LTy}

abbrev Key (Γ : Ctx sig) := Tm sig .pure Γ (.base .loc)
abbrev Word (Γ : Ctx sig) := Tm sig .pure Γ (.base .val)

/-- Forget the unit variable bound by the write. -/
abbrev put (y : Key Γ) (v : Word Γ) (s : CTm T Γ k .reg) : CTm T Γ k .reg :=
  .op SEOp.write (.pair y v) s.wk

/-- Release the cell at x and refill it with arbitrary contents. -/
abbrev reset (x : Key Γ) (s : CTm T Γ k .reg) : CTm T Γ k .reg :=
  CTm.havoc (ptAny x) s

/-- Write v on y, reset x, then write u on y. This restores y when u was its initial word. -/
abbrev visit (x y : Key Γ) (u v : Word Γ) (s : CTm T Γ k .reg) : CTm T Γ k .reg :=
  put y v (reset x (put y u s))

abbrev done : CTm T Γ (.arr .unit) .reg := .app .stoup .unit

abbrev retTy (P : CAssn T Γ) : LTyR (thr A).parts Γ (.arr .unit) :=
  .arr .unit P.wk .none

/-- The two keys must differ at each inhabited input. -/
abbrev start (x y : Key Γ) (a u : Word Γ) : CAssn T Γ :=
  (liftA T (pt x a)).star (liftA T (pt y u))

/-- Contents are known only on y. -/
abbrev known (x y : Key Γ) (u : Word Γ) : CAssn T Γ :=
  (liftA T (ptAny x)).star (liftA T (pt y u))

/-- Ownership of both cells with no contents specified. -/
abbrev owned (x y : Key Γ) : CAssn T Γ :=
  (liftA T (ptAny x)).star (liftA T (ptAny y))

/-- One original equation. No extra resource. Both contents are
specified on entry. The exit promises ownership only. -/
def Test (A : Type) [DecidableEq A] [Infinite A] (b : Bool)
    (x y : Key Γ) (a u v : Word Γ) : Prop :=
  CDer (specs A) (eff A) (ax A)
    (.eqReg b (retTy (owned x y)) (visit x y u v done) (reset x done) (start x y a u))

/-- Commute-havoc from u to v with the split suffix typing.
The suffix retains the response and can rely on the updated contents. -/
def Exchange (A : Type) [DecidableEq A] [Infinite A] (b : Bool)
    (x y : Key Γ) (u v : Word Γ) : Prop :=
  ∀ (F : CAssn (thr A) Γ) (k : sig.LTy) (L : LTyR (thr A).parts Γ k)
    (r : CTm (thr A) (.unit :: Γ) k .reg) (ε : Fx),
    CDer (specs A) (eff A) (ax A)
      (.reg .part L.wk r (input (ptAny x).wk (((specs A).sp .write).postAt (.pair y v) .unit) F.wk) ε) →
    CDer (specs A) (eff A) (ax A)
      (.eqReg b L (reset x (.op SEOp.write (.pair y v) r))
        (.op SEOp.write (.pair y v) (CTm.havoc (ptAny x).wk r)) (input (ptAny x) (pt y u) F))

/-- Exchange at the split contract for an unrestricted reset of x. The
write argument need not be syntactically a pair. Entry includes the
standard precondition and an arbitrary concurrent frame. -/
def Schema (A : Type) [DecidableEq A] [Infinite A] (b : Bool) : Prop :=
  ∀ (Γ : Ctx sig) (x : Key Γ) (a : Tm sig .pure Γ (sig.esrc .write))
    (e : Tm sig .pure Γ .unit) (F : CAssn (thr A) Γ) (k : sig.LTy)
    (L : LTyR (thr A).parts Γ k) (r : CTm (thr A) (.unit :: Γ) k .reg) (ε : Fx),
    CDer (specs A) (eff A) (ax A)
      (.reg .part L.wk r (input (ptAny x).wk (((specs A).sp .write).postAt a e) F.wk) ε) →
    CDer (specs A) (eff A) (ax A)
      (.eqReg b L (reset x (.op SEOp.write a r))
        (.op SEOp.write a (CTm.havoc (ptAny x).wk r))
        (input (ptAny x) (((specs A).sp .write).preAt a e) F))

/-- The two addresses are fixed. Every written word can depend on the caller's
pure parameters. The operations return unit and the suffix runs after them. -/
inductive History (Γ : Ctx sig)
  | stop
  | store (v : Word Γ) (more : History Γ)
  | havoc (more : History Γ)

namespace History

/-- The word at the last reset, if there is one, and the final word.
A leading reset sees the incoming word when no later reset occurs. -/
def summary (h : History Γ) (u : Word Γ) : Option (Word Γ) × Word Γ :=
  match h with
  | .stop => (none, u)
  | .store v more => more.summary v
  | .havoc more =>
    let a := more.summary u
    (some (a.1.getD u), a.2)

/-- Each reset exhales and refills x. Every store writes y. -/
def run (h : History Γ) (x y : Key Γ) (s : CTm (thr A) Γ k .reg) : CTm (thr A) Γ k .reg :=
  match h with
  | .stop => s
  | .store v more => put y v (more.run x y s)
  | .havoc more => reset x (more.run x y s)

/-- At most two writes and one full reset. -/
def normal (x y : Key Γ) (a : Option (Word Γ) × Word Γ) (s : CTm (thr A) Γ k .reg) :
    CTm (thr A) Γ k .reg :=
  match a.1 with
  | none => put y a.2 s
  | some v => visit x y a.2 v s

end History

universe i

/-- A relational observation of a straight-line history. X may include auxiliary
state of arbitrary size. Fix one entry experiment and one final observation. -/
structure Observer (Γ : Ctx sig) (X : Type i) where
  initial : X → Prop
  finish : X → Prop
  /-- The first word indexes the existing content, the second the written word. -/
  store : Word Γ → Word Γ → X → X → Prop
  /-- The word indexes y when the observer processes a complete reset of x. -/
  havoc : Word Γ → X → X → Prop

namespace Observer

variable {X : Type i}

/-- Existential acceptance from a given state and current word. -/
def accepts (O : Observer Γ X) (h : History Γ) (u : Word Γ) (p : X) : Prop :=
  match h with
  | .stop => O.finish p
  | .store v more => ∃ q, O.store u v p q ∧ O.accepts more v q
  | .havoc more => ∃ q, O.havoc u p q ∧ O.accepts more u q

def sees (O : Observer Γ X) (h : History Γ) (u : Word Γ) : Prop :=
  ∃ p, O.initial p ∧ O.accepts h u p

/-- An interpretation validating the original equations must in particular
respect these unit-return comparisons. Derivations may use the entire table.
No sufficiency for validity of other judgments is claimed. -/
def Respects (O : Observer Γ X) (A : Type) [DecidableEq A] [Infinite A]
    (b : Bool) (x y : Key Γ) (a u : Word Γ) : Prop :=
  ∀ h g : History Γ, CDer (specs A) (eff A) (ax A)
    (.eqReg b (retTy (owned x y)) (h.run x y done) (g.run x y done) (start x y a u)) →
    (O.sees h u ↔ O.sees g u)

/-- After writing v, resetting x and writing w, insertion of one reset
destroys every completion by the single final write of z. -/
def Loses (O : Observer Γ X) (u v w z : Word Γ) : Prop :=
  ∃ p q r t, O.initial p ∧ O.store u v p q ∧ O.havoc v q r ∧ O.store v w r t ∧
    O.accepts (.store z .stop) w t ∧ ¬ O.accepts (.havoc (.store z .stop)) w t

end Observer

end SSA.WriteExcursion
