module

public import Silmaril.SSA.IndexedKrishnaswami.Regions

/-! # Product patterns and the ordinary SSA binding telescope -/

@[expose] public section

namespace SSA.Indexed

variable {S : Sig} {d : Dialect} {n : Nat}

/-- Binders in source order. Splitting off a field also binds the residual
product. At arity zero we bind the unit, so a strict input is still consumed. -/
def bindings : {n : Nat} → (Fin n → S.Ty) → Ctx S
  | 0, _ => [.unit]
  | 1, A => [A 0]
  | 2, A => [A 0, A 1]
  | _ + 3, A => A 0 :: product.fold (fun i => A i.succ) :: bindings (fun i => A i.succ)

/-- Locate a field in the telescope, skipping the intermediate tail bindings. -/
def slot : {n : Nat} → (A : Fin n → S.Ty) → (i : Fin n) → Var (bindings A) (A i)
  | 0, _, i => Fin.elim0 i
  | 1, _, i => Fin.cases .z (fun j => Fin.elim0 j) i
  | 2, _, i => Fin.cases .z (Fin.cases (.s .z) (fun j => Fin.elim0 j)) i
  | _ + 3, A, i => Fin.cases .z (fun j => .s (.s (slot (fun k => A k.succ) j))) i

/-- Locate the same field in a newest-first variable context. -/
def field {Γ : Ctx S} (A : Fin n → S.Ty) (i : Fin n) :
    Var (SSA.Ord.ext Γ (bindings A)) (A i) :=
  SSA.Ord.Var.extR (slot A i)

/-- Destructure an ordinary value. Every intermediate binding is visible
in the block interface, so no unchecked local names are introduced. -/
def Block.unpack {Γ Δ J : Ctx S} : {n : Nat} → (A : Fin n → S.Ty) →
    Atom d S Γ (product.fold A) → Block d S (SSA.Ord.ext Γ (bindings A)) Δ J →
    Block d S Γ (bindings A ++ Δ) J
  | 0, _, v, b => .let_ v b
  | 1, _, v, b => .let_ v b
  | 2, _, v, b => .letpair v b
  | _ + 3, A, v, b => .letpair v (unpack (fun i => A i.succ) (.var .z) b)

/-- The corresponding lexical pattern. Only the original scrutinee
may be effectful. All residual splits inspect a bound variable. -/
def Region.unpack {ε : Eff} {Γ J : Ctx S} : {n : Nat} → (A : Fin n → S.Ty) →
    Expr d S ε Γ (product.fold A) → Region d S (SSA.Ord.ext Γ (bindings A)) J → Region d S Γ J
  | 0, _, v, b => .let_ v b
  | 1, _, v, b => .let_ v b
  | 2, _, v, b => .letpair v b
  | _ + 3, A, v, b => .letpair v (unpack (ε := .pure) (fun i => A i.succ) (.var .z) b)

end SSA.Indexed
