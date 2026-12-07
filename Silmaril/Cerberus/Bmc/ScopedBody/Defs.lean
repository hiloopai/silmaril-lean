module

public import Silmaril.Cerberus.Bmc.CoreLet.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ScopedBody

open Core CoreAdapter Preexec

variable {M : MemoryModel} {a σ : Type}

/-- A condition table with the same occurrence paths as the original Core tree. -/
inductive Scope (σ : Type) where
  | terminal
  | unary : Scope σ → Scope σ
  | binary : Option (Guard σ) → Scope σ → Scope σ → Scope σ

/-- Only the node at a path can supply a condition for that path. -/
def Scope.condition : Scope σ → Path → Option (Guard σ)
  | .binary g _ _, [] => g
  | .unary b, 0 :: rest | .binary _ b _, 0 :: rest | .binary _ _ b, 1 :: rest =>
      b.condition rest
  | _, _ => none

/-- Declarative scope and condition rules. Each let passes its extension only
into its child; no binding flows out of a subtree. The default permits only
wildcard sequence patterns. The explicit pointer-reader rule requires the
caller's separate reader check and introduces no Boolean guard bindings. -/
inductive ScopedWith (pointerRead : CoreGuard.Bindings Sym σ → Expr M a BaseType Sym → Bool) :
    CoreGuard.Bindings Sym σ → Expr M a BaseType Sym → Scope σ → Prop where
  | pure {ρ : CoreGuard.Bindings Sym σ} {ann : List Annot} {pe : Pexpr M BaseType Sym} :
      ScopedWith pointerRead ρ (.mk ann (.pure pe)) .terminal
  | action {ρ : CoreGuard.Bindings Sym σ} {ann : List Annot} {act : PolarizedAction M a BaseType Sym} :
      ScopedWith pointerRead ρ (.mk ann (.action act)) .terminal
  | branch {ρ : CoreGuard.Bindings Sym σ} {ann : List Annot} {pe : Pexpr M BaseType Sym}
      {x y : Expr M a BaseType Sym} {l r : Scope σ} {g : Guard σ} :
      CoreGuard.produce ρ pe = some g → ScopedWith pointerRead ρ x l → ScopedWith pointerRead ρ y r →
      ScopedWith pointerRead ρ (.mk ann (.if_ pe x y)) (.binary (some g) l r)
  | weak {ρ : CoreGuard.Bindings Sym σ} {ann pann : List Annot} {ty : BaseType}
      {x y : Expr M a BaseType Sym} {l r : Scope σ} :
      ScopedWith pointerRead ρ x l → ScopedWith pointerRead ρ y r →
      ScopedWith pointerRead ρ (.mk ann (.wseq (.mk pann (.base (none, ty))) x y)) (.binary none l r)
  | readPointer {ρ : CoreGuard.Bindings Sym σ} {ann pann : List Annot} {s : Sym}
      {la ra : List Annot} {pe : Pexpr M BaseType Sym} {act : PolarizedAction M a BaseType Sym} :
      pointerRead ρ (.mk ann (.wseq (.mk pann (.base (some s, .object .pointer)))
        (.mk la (.pure pe)) (.mk ra (.action act)))) = true →
      ScopedWith pointerRead ρ (.mk ann (.wseq (.mk pann (.base (some s, .object .pointer)))
        (.mk la (.pure pe)) (.mk ra (.action act)))) (.binary none .terminal .terminal)
  | strong {ρ : CoreGuard.Bindings Sym σ} {ann pann : List Annot} {ty : BaseType}
      {x y : Expr M a BaseType Sym} {l r : Scope σ} :
      ScopedWith pointerRead ρ x l → ScopedWith pointerRead ρ y r →
      ScopedWith pointerRead ρ (.mk ann (.sseq (.mk pann (.base (none, ty))) x y)) (.binary none l r)
  | par {ρ : CoreGuard.Bindings Sym σ} {ann : List Annot} {x y : Expr M a BaseType Sym} {l r : Scope σ} :
      ScopedWith pointerRead ρ x l → ScopedWith pointerRead ρ y r →
      ScopedWith pointerRead ρ (.mk ann (.par [x, y])) (.binary none l r)
  | let_ {ρ : CoreGuard.Bindings Sym σ} {ann pann : List Annot} {s : Sym} {pe : Pexpr M BaseType Sym}
      {x : Expr M a BaseType Sym} {b : Scope σ} {g : Guard σ} :
      CoreGuard.produce ρ pe = some g → ScopedWith pointerRead (CoreLet.extend ρ s g) x b →
      ScopedWith pointerRead ρ (.mk ann (.let_ (.mk pann (.base (some s, .boolean))) pe x)) (.unary b)
  | bound {ρ : CoreGuard.Bindings Sym σ} {ann : List Annot} {x : Expr M a BaseType Sym} {b : Scope σ} :
      ScopedWith pointerRead ρ x b → ScopedWith pointerRead ρ (.mk ann (.bound x)) (.unary b)

abbrev Scoped := ScopedWith (M := M) (a := a) (σ := σ) (fun _ _ => false)

inductive Error where
  | unsupportedExpr (path : Path)
  | unsupportedLetPattern (path : Path)
  | unsupportedSequencePattern (path : Path)
  | invalidRhs (path : Path)
  | invalidCondition (path : Path)
  | adapter (err : CoreAdapter.Error)
  deriving DecidableEq, Repr

/-- Check all subtrees, including inactive arms. This pass only checks binding
and predicate syntax; the original adapter still checks action eligibility. -/
def certify (ρ : CoreGuard.Bindings Sym σ) (p : Path) (e : Expr M a BaseType Sym)
    (pointerRead : CoreGuard.Bindings Sym σ → Expr M a BaseType Sym → Bool := fun _ _ => false) :
    Except Error {t : Scope σ // ScopedWith pointerRead ρ e t} :=
  match e with
  | .mk _ (.pure _) => .ok ⟨.terminal, .pure⟩
  | .mk _ (.action _) => .ok ⟨.terminal, .action⟩
  | .mk _ (.if_ pe x y) =>
    match h : CoreGuard.produce ρ pe with
    | none => .error (.invalidCondition p)
    | some g => do
      let l ← certify ρ (child p 0) x pointerRead
      let r ← certify ρ (child p 1) y pointerRead
      return ⟨.binary (some g) l.val r.val, .branch h l.property r.property⟩
  | .mk _ (.wseq (.mk _ (.base (none, _))) x y) => do
    let l ← certify ρ (child p 0) x pointerRead
    let r ← certify ρ (child p 1) y pointerRead
    return ⟨.binary none l.val r.val, .weak l.property r.property⟩
  | .mk _ (.sseq (.mk _ (.base (none, _))) x y) => do
    let l ← certify ρ (child p 0) x pointerRead
    let r ← certify ρ (child p 1) y pointerRead
    return ⟨.binary none l.val r.val, .strong l.property r.property⟩
  | .mk ann (.wseq (.mk pann (.base (some s, .object .pointer))) (.mk la (.pure pe)) (.mk ra (.action act))) =>
    let node : Expr M a BaseType Sym := .mk ann
      (.wseq (.mk pann (.base (some s, .object .pointer))) (.mk la (.pure pe)) (.mk ra (.action act)))
    if h : pointerRead ρ node = true then .ok ⟨.binary none .terminal .terminal, .readPointer h⟩
    else .error (.unsupportedSequencePattern p)
  | .mk _ (.wseq ..) | .mk _ (.sseq ..) => .error (.unsupportedSequencePattern p)
  | .mk _ (.par [x, y]) => do
    let l ← certify ρ (child p 0) x pointerRead
    let r ← certify ρ (child p 1) y pointerRead
    return ⟨.binary none l.val r.val, .par l.property r.property⟩
  | .mk _ (.let_ (.mk _ (.base (some s, .boolean))) pe x) =>
    match h : CoreGuard.produce ρ pe with
    | none => .error (.invalidRhs p)
    | some g => do
      let b ← certify (CoreLet.extend ρ s g) (child p 0) x pointerRead
      return ⟨.unary b.val, .let_ h b.property⟩
  | .mk _ (.let_ ..) => .error (.unsupportedLetPattern p)
  | .mk _ (.bound x) => do
    let b ← certify ρ (child p 0) x pointerRead
    return ⟨.unary b.val, .bound b.property⟩
  | _ => .error (.unsupportedExpr p)
termination_by sizeOf e

/-- Action facts are still supplied externally; predicate facts come only from
checking the same input expression's scopes. -/
def Scope.facts (t : Scope σ) (leaf : Path → Core.Action M a BaseType Sym → Option Leaf) :
    Facts M a BaseType Sym σ := ⟨leaf, fun p _ => t.condition p⟩

/-- Strict source path; the original adapter entry points are unchanged. -/
def lowerPreexec (ρ : CoreGuard.Bindings Sym σ) (leaf : Path → Core.Action M a BaseType Sym → Option Leaf)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) : Except Error (Preexecution σ) :=
  match certify ρ [] e with
  | .error err => .error err
  | .ok t => match CoreAdapter.lowerPreexec (t.val.facts leaf) e deps with
    | .error err => .error (.adapter err)
    | .ok out => .ok out

end Silmaril.Cerberus.Bmc.ScopedBody
