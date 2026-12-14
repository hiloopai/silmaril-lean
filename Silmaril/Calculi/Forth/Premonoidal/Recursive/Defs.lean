module

public import Silmaril.Calculi.Forth.Premonoidal.Thms
public import Silmaril.Calculi.Forth.Typed.Thms

/-! # Iteration over typed Forth control points, including saved return blocks -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive
open Typed CategoryTheory CategoryTheory.Limits

variable {A N P T : Type} {S : Spec A P T} {sig : Signatures N T}
  {i j o : Shape T} {ws : Code A N P}

/-- A return stack retains the existing typing derivation of each saved
block so the next instruction's prefix can be interpreted. -/
inductive Kont (S : Spec A P T) (sig : Signatures N T) (o : Shape T) : Shape T → Type
  | stop : Kont S sig o o
  | save {ws i j : _} (rest : HasType S sig ws i j) (k : Kont S sig o j) : Kont S sig o i

def Kont.erase : {i : Shape T} → Kont S sig o i → List (Code A N P)
  | _, .stop => []
  | _, .save (ws := ws) _ k => ws :: k.erase

/-- Only control is indexed here. Stack values belong to the corresponding summand. -/
structure Point (S : Spec A P T) (sig : Signatures N T) (o : Shape T) where
  input : Shape T
  mid : Shape T
  block : Code A N P
  typing : HasType S sig block input mid
  kont : Kont S sig o mid

abbrev point (f : HasType S sig ws i j) (k : Kont S sig o j) : Point S sig o :=
  ⟨i, j, ws, f, k⟩

/-- Resolve a call using the dictionary's certified body, at its declared
prefix. The same choice of derivation is used at every tail. -/
structure Bodies (S : Spec A P T) (sig : Signatures N T) (d : Dictionary A N P) where
  block (n : N) (e : Effect T) : sig n = some e → Code A N P
  found (n : N) (e : Effect T) (h : sig n = some e) : d n = some (block n e h)
  typing (n : N) (e : Effect T) (h : sig n = some e) :
    HasType S sig (block n e h) e.input e.output

variable {d : Dictionary A N P}

noncomputable def bodies (h : DictTyped S sig d) : Bodies S sig d where
  block n e ok := (h n e ok).choose
  found n e ok := (h n e ok).choose_spec.1
  typing n e ok := Classical.choice (h n e ok).choose_spec.2

def Bodies.resolve (b : Bodies S sig d) {n : N} (h : CallType sig n i j) :
    HasType S sig (b.block n h.effect h.valid) i j :=
  cast (congrArg₂ (HasType S sig _) h.input.symm h.output.symm)
    ((b.typing n h.effect h.valid).frame h.tail)

universe u v
variable {C : Type u} [Category.{v} C] [PremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributiveTensor C] {L : Layout T C}
  (M : Model S L) (b : Bodies S sig d) {R : C}

abbrev Entry (L : Layout T C) (q : Point S sig o) := L.obj q.input

def ret (halt : L.obj o ⟶ R) (jump : ∀ q : Point S sig o, Entry L q ⟶ R) :
    {i : Shape T} → Kont S sig o i → (L.obj i ⟶ R)
  | _, .stop => halt
  | _, .save rest k => jump (point rest k)

/-- Compile the leading instruction to an arrow. A call saves its
continuation and jumps to the framed body. Neither arm is expanded. -/
noncomputable def row (halt : L.obj o ⟶ R) (jump : ∀ q : Point S sig o, Entry L q ⟶ R) :
    (q : Point S sig o) → (Entry L q ⟶ R)
  | ⟨_, _, _, .nil, k⟩ => ret halt jump k
  | ⟨_, _, _, .cons (.lit a) rest, k⟩ => M.algebra.lit a _ ≫ jump (point rest k)
  | ⟨_, _, _, .cons (.prim h) rest, k⟩ => M.algebra.prim _ h ≫ jump (point rest k)
  | ⟨_, _, _, .cons (.call h) rest, k⟩ => jump (point (b.resolve h) (.save rest k))
  | ⟨_, _, _, .cons (.branch h l r) rest, k⟩ =>
    M.route h _ ≫ coprod.desc
      (jump (point (.cons (.call l) .nil) (.save rest k)))
      (jump (point (.cons (.call r) .nil) (.save rest k)))

/-- One possibly infinite coproduct, indexed by typed control and return
addresses for the given output shape, suffices. -/
abbrev Space (S : Spec A P T) (sig : Signatures N T) (L : Layout T C) (o : Shape T) :=
  Cofan (fun q : Point S sig o => Entry L q)

variable {X : Space S sig L o} (hx : IsColimit X)

noncomputable def body : X.pt ⟶ L.obj o ⨿ X.pt :=
  Cofan.IsColimit.desc hx (row M b coprod.inl (fun q => X.inj q ≫ coprod.inr))

variable [Iteration C]

/-- Left exits, right continues. Recursion need not be tail recursion. -/
noncomputable def closed (f : HasType S sig ws i o) : L.Arrow i o :=
  X.inj (point f .stop) ≫ iterate (body M b hx)

end Silmaril.Calculi.Forth.Premonoidal.Recursive
