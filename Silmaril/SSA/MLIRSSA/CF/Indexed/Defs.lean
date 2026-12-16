module

public import Silmaril.SSA.MLIRSSA.CF.Graph.Thms
public import Silmaril.SSA.MLIRSSA.CF.Enumeration.Thms
public import Silmaril.SSA.IndexedKrishnaswami.MLIR

/-! Basic CF graphs in the ordered presentations of Neel Krishnaswami's SSA. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF.Indexed

open MLIR.Arith (Width Var)
open MLIR.Pure (OpSignature Operands)
open MLIR.CF (Block Terminator Edge)
open _root_.SSA.Indexed (Dialect Region Expr Flat)
open _root_.SSA.Indexed.MLIR (Layout allIndexed mixed)

variable {O : OpSignature} {D : List (List Width)} {I R Γ A : List Width}
  {X J : SSA.Ctx (vocab O)} {d : Dialect}

/-- Retain every occurrence, including repeated operands. -/
def operand : {A : List Width} → Operands Γ A → (i : Fin A.length) → Var Γ (A.get i)
  | [], .nil, i => Fin.elim0 i
  | _ :: _, .cons x xs, i => Fin.cases x (operand xs) i

/-- Pack an entire edge or call in one typed tuple node. -/
def arguments (s : Layout d) (ρ : Refs O Γ X) (vs : Operands Γ A) :
    Expr d (vocab O) .pure X (layout A) :=
  (layout_eq_packet A).symm ▸
    Expr.tuple (S := vocab O) (s A.length) (fun i => .base (A.get i))
      (fun i => .var (ρ (operand vs i)))

def jump (s : Layout d) (ρ : Refs O Γ X) (e : Edge (Label D) Γ) :
    Region d (vocab O) X (targets O D R) :=
  .br (dest O R e.label) (arguments s ρ e.args)

def terminate (s : Layout d) (ρ : Refs O Γ X) :
    Terminator (Label D) R Γ → Region d (vocab O) X (targets O D R)
  | .ret vs => .br (finish O D R) (arguments s ρ vs)
  | .br e => jump s ρ e
  | .condBr x l r =>
      .let_ (ε := .pure) (.pop (S := vocab O) .test (.var (ρ x)))
        (.cases (ε := .pure) (s 2) (fun _ => .unit) (.var .z)
          (Fin.cases (jump s (weaken (weaken ρ)) l) (fun _ => jump s (weaken (weaken ρ)) r)))

/-- An instruction binds once. Only the chosen arm transfers control. -/
def body (s : Layout d) : {Γ : List Width} → {X : SSA.Ctx (vocab O)} →
    Refs O Γ X → Block O (Label D) Γ R → Region d (vocab O) X (targets O D R)
  | _, _, ρ, .terminator t => terminate s ρ t
  | _, _, ρ, .letOp p vs b =>
      .let_ (ε := .pure) (.pop (S := vocab O) (.op p) (arguments s ρ vs)) (body s (extend ρ) b)

/-- Split an already computed argument, preserving the captured scope. -/
def unpack : (A : List Width) → {X : SSA.Ctx (vocab O)} → SSA.Var X (layout A) →
    (∀ {Y}, SSA.Ren X Y → Refs O A Y → Region d (vocab O) Y J) → Region d (vocab O) X J
  | [], X, _, k => k (SSA.Ren.id X) noRefs
  | [_], X, v, k => k (SSA.Ren.id X) (consRef v noRefs)
  | _ :: w :: ws, _, v, k => .letpair (ε := .pure) (.var v)
      (unpack (w :: ws) .z fun τ ρ =>
        k (fun _ x => τ (.s (.s x))) (consRef (τ (.s .z)) ρ))

def entry (s : Layout d) (g : Graph O D I R) : Region d (vocab O) [layout I] (targets O D R) :=
  unpack I .z fun _ ρ => body s ρ g.entry

def successor (s : Layout d) (g : Graph O D I R) (l : Label D A) :
    Region d (vocab O) [layout A, layout I] (targets O D R) :=
  unpack I (.s .z) fun τ σ => unpack A (τ .z) fun υ ρ =>
    body s (appendRefs ρ (fun x => υ (σ x))) (g.block l)

def emit (s : Layout d) (g : Graph O D I R) : Region d (vocab O) [layout I] [layout R] :=
  .wh (internal O D) (entry s g)
    (tabulate (fun T => Region d (vocab O) [T, layout I] (targets O D R)) D (successor s g))

/-- Use the common packet layouts where all arities are available. -/
def tree (d : Dialect) (g : Graph O D I R) : Region d (vocab O) [layout I] [layout R] :=
  match d with
  | .indexed => emit allIndexed g
  | .mixed => emit mixed g
  | .binary => Region.quote .binary (lexical g)
  | .unaryBinary => Region.quote .unaryBinary (lexical g)

noncomputable def flat (d : Dialect) (g : Graph O D I R) : Flat d (vocab O) [layout I] [layout R] :=
  (tree d g).flat

end Silmaril.MLIRSSA.CF.Indexed
