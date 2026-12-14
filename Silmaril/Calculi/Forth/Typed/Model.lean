module

public import Silmaril.Calculi.Forth.Typed.Defs

/-! # Ordinary monadic interpretation of finite Forth expansions -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed

universe v
variable {A N P T : Type} {S : Spec A P T} {t : T} {i o : Shape T}

def Stack.push (a : A) (xs : Stack S i) : Stack S (S.lit a :: i) :=
  ⟨a :: xs.val, .cons (S.literal a) xs.property⟩

def Stack.pop : Stack S (t :: i) → {a : A // S.cell t a} × Stack S i
  | ⟨[], h⟩ => nomatch h
  | ⟨a :: xs, h⟩ =>
    (⟨a, by cases h; assumption⟩, ⟨xs, by cases h; assumption⟩)

/-- A primitive has an interpretation at every allowed profile and tail. -/
abbrev Handler (S : Spec A P T) (m : Type → Type v) :=
  ∀ (p : P) {i o}, PrimType S p i o → Stack S i → m (Stack S o)

variable {m : Type → Type v} [Monad m]

/-- No iteration, machine configuration or fuel is used. Only the
selected branch contributes effects. -/
def kleisli (test : A → Bool) (h : Handler S m) :
    Algebra S (fun i o => Stack S i → m (Stack S o)) where
  skip _ := pure
  seq f g xs := f xs >>= g
  lit a _ xs := pure (xs.push a)
  prim := h
  branch _ f g xs :=
    let (a, rest) := xs.pop
    if test a.val then f rest else g rest

def Finite.denote {d : Dictionary A N P} {ws : Code A N P}
    (f : Finite S d ws i o) (test : A → Bool) (h : Handler S m) : Stack S i → m (Stack S o) :=
  f.fold (kleisli test h)

/-- Every admissible primitive succeeds and realizes its declared shape. -/
def SafePrim (S : Spec A P T) (M : Machine A N P) : Prop :=
  ∀ p i o, PrimType S p i o → ∀ xs : Stack S i,
    ∃ ys : Stack S o, M.applyPrim p xs.val = .ok ys.val

/-- The concrete primitive implements the supplied pure interpretation. -/
def Models (M : Machine A N P) (h : Handler S Id) : Prop :=
  ∀ p i o (hp : PrimType S p i o) (xs : Stack S i),
    M.applyPrim p xs.val = .ok (h p hp xs).val

/-- Project a guaranteed successful primitive call without choice. -/
def unpack (r : Outcome A) (h : ∃ ys : Stack S o, r = .ok ys.val) : Stack S o :=
  match r with
  | .ok xs => ⟨xs, by obtain ⟨ys, eq⟩ := h; rw [Except.ok.inj eq]; exact ys.property⟩
  | .error _ => False.elim (by obtain ⟨_, eq⟩ := h; cases eq)

theorem unpack_ok (r : Outcome A) (h : ∃ ys : Stack S o, r = .ok ys.val) :
    r = .ok (unpack r h).val := by
  obtain ⟨ys, rfl⟩ := h
  rfl

def safeHandler {M : Machine A N P} (hp : SafePrim S M) : Handler S Id :=
  fun p i o h xs => unpack (M.applyPrim p xs.val) (hp p i o h xs)

end Silmaril.Calculi.Forth.Typed
