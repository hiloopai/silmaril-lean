module

public import Silmaril.SSA.BlockSyntax.Defs
public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Thms

/-!
# Block builders for Neel Krishnaswami's intrinsically typed λ_iter

The operation and iteration constructors are from *ssa-v2*,
`lean/SSA/Iter/Syntax.lean`. See `NOTICES/KrishnaswamiSSA`.
These quotation builders are new Silmaril code.
-/

@[expose] public section

namespace Silmaril.SSA.BlockSyntax.Iter

open _root_.SSA

abbrev backend (S : Sig) (ε : Eff) : Backend where
  Ty := S.Ty
  Ref := Var
  Code := Tm S ε
  first := .z
  older := .s
  yield := .var

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {A B C R : S.Ty}

def pop (op : S.POp) (x : Var Γ (S.psrc op)) : (backend S ε).Op Γ [S.ptrg op] R :=
  Tm.let_ (.pop op (.var x))

def eop (op : S.EOp) (x : Var Γ (S.esrc op)) : (backend S .imp).Op Γ [S.etrg op] R :=
  Tm.let_ (.eop op (.var x))

def pair (x : Var Γ A) (y : Var Γ B) : (backend S ε).Op Γ [.prod A B] R :=
  Tm.let_ (.pair (.var x) (.var y))

/-- The surface puts the first result at index zero. Native letpair
places the second component there, so exchange the two references. -/
def split (p : Var Γ (.prod A B)) : (backend S ε).Op Γ [A, B] R :=
  let flip : Ren (A :: B :: Γ) (B :: A :: Γ) := fun
    | _, .z => .s .z
    | _, .s .z => .z
    | _, .s (.s v) => .s (.s v)
  fun k => .letpair (.var p) (k.ren flip)

/-- The selected arm receives its summand and the enclosing scope. -/
def cases (p : Var Γ (.sum A B)) (left : Tm S ε (A :: Γ) C) (right : Tm S ε (B :: Γ) C) :
    (backend S ε).Op Γ [C] R :=
  Tm.let_ (.case (.var p) left right)

/-- The body yields either a final result or the next state. -/
def loop (seed : Var Γ A) (body : Tm S .imp (A :: Γ) (.sum B A)) : (backend S .imp).Op Γ [B] R :=
  Tm.let_ (.iter (.var seed) body)

def exit (x : Var Γ B) : Tm S ε Γ (.sum B A) := .inl (.var x)

def again (x : Var Γ A) : Tm S ε Γ (.sum B A) := .inr (.var x)

end Silmaril.SSA.BlockSyntax.Iter
