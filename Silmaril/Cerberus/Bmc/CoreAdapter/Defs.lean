module

public import Silmaril.Cerberus.Core.Syntax.Defs
public import Silmaril.Cerberus.Bmc.CorePreexec.Defs

/-! Checked shape adapter from public Core syntax to the finite Preexec body fragment. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreAdapter

open Preexec CorePreexec

/-- Root `[]`, append child number 0/1 at binary nodes, 0 at transparent nodes. -/
abbrev Path := List Nat

def child (p : Path) (i : Nat) : Path := p ++ [i]

structure Leaf where
  id : ActionId
  label : String

def Leaf.action {σ : Type} (leaf : Leaf) (pol : Core.Polarity) : Action σ :=
  ⟨leaf.id, (match pol with | .pos => .pos | .neg => .neg), fun _ => true, leaf.label⟩

/-- Typed occurrence lookups. The caller supplies source-corresponding leaf IDs
and post-SSA predicate valuations; no operands or binders are evaluated here. -/
structure Facts (M : MemoryModel) (a bty sym σ : Type) where
  leaf : Path → Core.Action M a bty sym → Option Leaf
  condition : Path → Core.Pexpr M bty sym → Option (Guard σ)

inductive Error where
  | unsupportedExpr (path : Path)
  | unsupportedAction (path : Path)
  | missingLeaf (path : Path)
  | missingCondition (path : Path)
  | duplicateActionId
  deriving DecidableEq, Repr

variable {M : MemoryModel} {a bty sym σ : Type}

/-- Only single-action, initially guard-true C load/store/fence shapes. -/
def supportedAction : Core.Action M a bty sym → Bool
  | .mk _ _ (.load ..) | .mk _ _ (.store ..) | .mk _ _ (.fence ..) => true
  | _ => false

/-- The scoped lifetime producer explicitly opts into symbol Kills. -/
def supportedActionWith (allowSymbolKill : Bool) (act : Core.Action M a bty sym) : Bool :=
  if allowSymbolKill then
    match act with
    | .mk _ _ (.kill _ (.mk _ _ (.sym _))) => true
    | _ => supportedAction act
  else supportedAction act

/-- The `BmcDropCont.drop_cont_e` equations restricted to the supported shapes.
The drop fields of an arbitrary `Body` are not inputs to this computation. -/
def dropCont : Body σ → Guard σ
  | .pure | .action _ | .par _ _ => fun _ => false
  | .branch g h l r => fun v => (g v && dropCont l v) || (h v && dropCont r v)
  | .seq _ _ l r => fun v => dropCont l v || dropCont r v

/-- Declarative conversion rules. They refer to syntax and typed facts, not to
the executable traversal or to its rejection behavior. -/
inductive LowersWith (f : Facts M a bty sym σ) (kill : Bool) :
    Path → Core.Expr M a bty sym → Body σ → Prop where
  | pure {p : Path} {ann : List Annot} {pe : Core.Pexpr M bty sym} :
      LowersWith f kill p (.mk ann (.pure pe)) .pure
  | action {p : Path} {ann : List Annot} {act : Core.Action M a bty sym}
      {pol : Core.Polarity} {leaf : Leaf} : supportedActionWith kill act = true → f.leaf p act = some leaf →
      LowersWith f kill p (.mk ann (.action (.mk pol act))) (.action (leaf.action pol))
  | branch {p : Path} {ann : List Annot} {pe : Core.Pexpr M bty sym} {g : Guard σ}
      {x y : Core.Expr M a bty sym} {l r : Body σ} :
      f.condition p pe = some g → LowersWith f kill (child p 0) x l → LowersWith f kill (child p 1) y r →
      LowersWith f kill p (.mk ann (.if_ pe x y)) (.branch g (fun v => !(g v)) l r)
  | weak {p : Path} {ann : List Annot} {pat : Core.Pattern sym}
      {x y : Core.Expr M a bty sym} {l r : Body σ} :
      LowersWith f kill (child p 0) x l → LowersWith f kill (child p 1) y r →
      LowersWith f kill p (.mk ann (.wseq pat x y)) (.seq .weak (dropCont l) l r)
  | strong {p : Path} {ann : List Annot} {pat : Core.Pattern sym}
      {x y : Core.Expr M a bty sym} {l r : Body σ} :
      LowersWith f kill (child p 0) x l → LowersWith f kill (child p 1) y r →
      LowersWith f kill p (.mk ann (.sseq pat x y)) (.seq .strong (dropCont l) l r)
  | par {p : Path} {ann : List Annot} {x y : Core.Expr M a bty sym} {l r : Body σ} :
      LowersWith f kill (child p 0) x l → LowersWith f kill (child p 1) y r →
      LowersWith f kill p (.mk ann (.par [x, y])) (.par l r)
  | let_ {p : Path} {ann : List Annot} {pat : Core.Pattern sym} {pe : Core.Pexpr M bty sym}
      {x : Core.Expr M a bty sym} {b : Body σ} :
      LowersWith f kill (child p 0) x b → LowersWith f kill p (.mk ann (.let_ pat pe x)) b
  | bound {p : Path} {ann : List Annot} {x : Core.Expr M a bty sym} {b : Body σ} :
      LowersWith f kill (child p 0) x b → LowersWith f kill p (.mk ann (.bound x)) b

abbrev Lowers (f : Facts M a bty sym σ) := LowersWith f false

/-- Successful conversions carry an erased derivation in the independent rules. -/
def certify (f : Facts M a bty sym σ) (p : Path) (e : Core.Expr M a bty sym)
    (allowSymbolKill : Bool := false) :
    Except Error {b : Body σ // LowersWith f allowSymbolKill p e b} :=
  match e with
  | .mk _ (.pure _) => .ok ⟨.pure, .pure⟩
  | .mk _ (.action (.mk pol act)) =>
    if hs : supportedActionWith allowSymbolKill act = true then
      match h : f.leaf p act with
      | none => .error (.missingLeaf p)
      | some leaf => .ok ⟨.action (leaf.action pol), .action hs h⟩
    else .error (.unsupportedAction p)
  | .mk _ (.if_ pe x y) =>
    match h : f.condition p pe with
    | none => .error (.missingCondition p)
    | some g => do
      let l ← certify f (child p 0) x allowSymbolKill
      let r ← certify f (child p 1) y allowSymbolKill
      return ⟨.branch g (fun v => !(g v)) l.val r.val, .branch h l.property r.property⟩
  | .mk _ (.wseq _ x y) => do
    let l ← certify f (child p 0) x allowSymbolKill
    let r ← certify f (child p 1) y allowSymbolKill
    return ⟨.seq .weak (dropCont l.val) l.val r.val, .weak l.property r.property⟩
  | .mk _ (.sseq _ x y) => do
    let l ← certify f (child p 0) x allowSymbolKill
    let r ← certify f (child p 1) y allowSymbolKill
    return ⟨.seq .strong (dropCont l.val) l.val r.val, .strong l.property r.property⟩
  | .mk _ (.par [x, y]) => do
    let l ← certify f (child p 0) x allowSymbolKill
    let r ← certify f (child p 1) y allowSymbolKill
    return ⟨.par l.val r.val, .par l.property r.property⟩
  | .mk _ (.let_ _ _ x) => do
    let b ← certify f (child p 0) x allowSymbolKill
    return ⟨b.val, .let_ b.property⟩
  | .mk _ (.bound x) => do
    let b ← certify f (child p 0) x allowSymbolKill
    return ⟨b.val, .bound b.property⟩
  | _ => .error (.unsupportedExpr p)
termination_by sizeOf e

/-- Check the expression at path `p` and erase the lowering certificate. -/
def lower (f : Facts M a bty sym σ) (p : Path) (e : Core.Expr M a bty sym)
    (allowSymbolKill : Bool := false) : Except Error (Body σ) :=
  match certify f p e allowSymbolKill with
  | .error err => .error err
  | .ok b => .ok b.val

/-- Lower a procedure body from the root, then generate its guarded pre-execution. -/
def lowerPreexec (f : Facts M a bty sym σ) (e : Core.Expr M a bty sym)
    (deps : DependencyCandidates) (allowSymbolKill : Bool := false) : Except Error (Preexecution σ) :=
  match lower f [] e allowSymbolKill with
  | .error err => .error err
  | .ok b => match generate b deps with
    | none => .error .duplicateActionId
    | some out => .ok out

end Silmaril.Cerberus.Bmc.CoreAdapter
