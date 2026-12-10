module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Defs

/-!
# Single primitive transitions for cyclic named graphs

The cursor holds the unexecuted syntax and current bindings. A pair
elimination or branch has an intermediate cursor for the second effect.
A request exposes one primitive's choices and a pure successor for each
reply. No instruction evaluates a region, a body, or a recursive system.
-/

@[expose] public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.SmallStep

universe u
variable {V K F α R : Type u} {M : Type u → Type u}

inductive Cursor (V K F α : Type u)
  | exec (call : Call V K F α)
  | unpack (value : α) (σ : V → α) (x y : V) (body : Body V K F)
  | split (value : α) (σ : V → α) (x : V) (left : Term V K F) (y : V) (right : Term V K F)

/-- Local effect and pure control action. -/
structure Request (M : Type u → Type u) (R : Type u) where
  Answer : Type u
  ask : M Answer
  next : Answer → R

variable [DecidableEq V] [Monad M]

/-- Straight-line control up to one jump. For coinciding destinations
of an unpack the second field wins. A case installs only the chosen binder. -/
def request (m : Model F M α) : Cursor V K F α → Request M (Transfer V K α ⊕ Cursor V K F α)
  | .exec (.term (.br k v), σ) =>
      ⟨α, pure (v.eval m σ), fun a => .inl (k, a, σ)⟩
  | .exec (.let1 x o b, σ) =>
      ⟨α, o.eval m σ, fun a => .inr (.exec (b, upd σ x a))⟩
  | .exec (.let2 x y o b, σ) =>
      ⟨α, o.eval m σ, fun a => .inr (.unpack a σ x y b)⟩
  | .exec (.term (.case o x l y r), σ) =>
      ⟨α, o.eval m σ, fun a => .inr (.split a σ x l y r)⟩
  | .unpack a σ x y b =>
      ⟨α × α, m.unpair a, fun p => .inr (.exec (b, upd (upd σ x p.1) y p.2))⟩
  | .split a σ x l y r =>
      ⟨α ⊕ α, m.split a, fun
        | .inl v => .inr (.exec (.term l, upd σ x v))
        | .inr v => .inr (.exec (.term r, upd σ y v))⟩

/-- Interpret one request. `jump` resolves its transfer, if any. -/
def tick (m : Model F M α) (jump : Transfer V K α → R ⊕ Cursor V K F α)
    (c : Cursor V K F α) : M (R ⊕ Cursor V K F α) :=
  let q := request m c
  (Sum.elim jump Sum.inr ∘ q.next) <$> q.ask

/-- Re-enter at the start of the designated block on a table hit. -/
def resume (route : Transfer V K α → R ⊕ Call V K F α) : Transfer V K α → R ⊕ Cursor V K F α :=
  Sum.map id Cursor.exec ∘ route

variable [DecidableEq K]

def mutable (bs : List (K × Block V K F)) (π : Transfer V K α → R) :=
  Sum.map π id ∘ rtlRoute bs

def lexical (bs : List (K × Block V K F)) (input : V → α) :=
  ssaRoute bs input ∘ obs (V := V)

/-- Change only what is reported on external transfer. -/
def rtlOutputs (m : Model F M α) (bs : List (K × Block V K F)) (π : Transfer V K α → R)
    (a : Call V K F α) : M (R ⊕ Call V K F α) :=
  Sum.map π id <$> rtlSystem m bs a

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.SmallStep
