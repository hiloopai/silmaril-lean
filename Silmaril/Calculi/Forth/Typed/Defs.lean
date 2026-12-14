module

public import Silmaril.Calculi.Forth.Defs

/-! # Stack types and finite expansions of dictionary Forth -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed

abbrev Shape (T : Type) := List T

/-- A transformation of a top-first prefix, polymorphic in the remaining shape. -/
structure Effect (T : Type) where
  input : Shape T
  output : Shape T
  deriving Repr, DecidableEq

/-- Cell sorts need not partition the runtime alphabet. A primitive may
have multiple profiles, for example one for each instantiation of swap. -/
structure Spec (A P T : Type) where
  cell : T → A → Prop
  lit : A → T
  literal : ∀ a, cell (lit a) a
  flag : T → Prop
  prim : P → Effect T → Prop

abbrev Signatures (N T : Type) := N → Option (Effect T)

variable {A N P T : Type}

/-- Evidence of a particular instantiation. The tail is available to folds. -/
structure Profile (accepts : Effect T → Prop) (i o : Shape T) where
  effect : Effect T
  valid : accepts effect
  tail : Shape T
  input : i = effect.input ++ tail
  output : o = effect.output ++ tail

variable (S : Spec A P T) (sig : Signatures N T)

abbrev PrimType (p : P) := Profile (S.prim p)
abbrev CallType (n : N) := Profile (fun e => sig n = some e)

/-- Exact shape of a concrete stack. -/
inductive Fits : Shape T → List A → Prop where
  | nil : Fits [] []
  | cons {t a ts xs} : S.cell t a → Fits ts xs → Fits (t :: ts) (a :: xs)

abbrev Stack (i : Shape T) := {xs : List A // Fits S i xs}

/-- A branch consumes a flag. Both named calls see the same remaining
stack and must agree on the entire result shape. -/
inductive Instruction : Word A N P → Shape T → Shape T → Type where
  | lit (a : A) {s} : Instruction (.lit a) s (S.lit a :: s)
  | prim {p i o} (h : PrimType S p i o) : Instruction (.prim p) i o
  | call {n i o} (h : CallType sig n i o) : Instruction (.call n) i o
  | branch {l r t i o} (ok : S.flag t) (yes : CallType sig l i o) (no : CallType sig r i o) :
      Instruction (.branch l r) (t :: i) o

inductive HasType : Code A N P → Shape T → Shape T → Type where
  | nil {i} : HasType [] i i
  | cons {w ws i j o} (first : Instruction S sig w i j) (rest : HasType ws j o) :
      HasType (w :: ws) i o

/-- Each public signature resolves to a body checked at the minimal
prefix. Calls in these bodies can use the whole signature table. -/
def DictTyped (dict : Dictionary A N P) : Prop :=
  ∀ n e, sig n = some e → ∃ ws, dict n = some ws ∧ Nonempty (HasType S sig ws e.input e.output)

/-- Finite, intrinsically typed expansion. The code index retains the
original names. A call carries its actual body, and both arms of each
branch are expanded. No recursion assumption enters the fold. -/
inductive Finite (dict : Dictionary A N P) : Code A N P → Shape T → Shape T → Type where
  | skip {i} : Finite dict [] i i
  | seq {xs ys i j o} (f : Finite dict xs i j) (g : Finite dict ys j o) :
      Finite dict (xs ++ ys) i o
  | lit (a : A) {i} : Finite dict [.lit a] i (S.lit a :: i)
  | prim {p i o} (h : PrimType S p i o) : Finite dict [.prim p] i o
  | call {n ws i o} (found : dict n = some ws) (body : Finite dict ws i o) :
      Finite dict [.call n] i o
  | branch {l r t i o} (ok : S.flag t)
      (yes : Finite dict [.call l] i o) (no : Finite dict [.call r] i o) :
      Finite dict [.branch l r] (t :: i) o

universe u

/-- Operations on shape-indexed arrows. Named calls use their expanded
body. Interpreting a branch needs a choice operation in the target. -/
structure Algebra (H : Shape T → Shape T → Type u) where
  skip (i : Shape T) : H i i
  seq {i j o : Shape T} : H i j → H j o → H i o
  lit (a : A) (i : Shape T) : H i (S.lit a :: i)
  prim (p : P) {i o : Shape T} : PrimType S p i o → H i o
  branch {t i o} : S.flag t → H i o → H i o → H (t :: i) o

variable {S sig} {i o : Shape T} {d : Dictionary A N P} {ws : Code A N P}

def Finite.erase (_ : Finite S d ws i o) : Code A N P := ws

def Finite.fold {H : Shape T → Shape T → Type u} (alg : Algebra S H) {ws : Code A N P} {i o : Shape T} :
    Finite S d ws i o → H i o
  | .skip => alg.skip _
  | .seq f g => alg.seq (f.fold alg) (g.fold alg)
  | .lit a => alg.lit a _
  | .prim h => alg.prim _ h
  | .call _ f => f.fold alg
  | .branch h f g => alg.branch h (f.fold alg) (g.fold alg)

end Silmaril.Calculi.Forth.Typed
