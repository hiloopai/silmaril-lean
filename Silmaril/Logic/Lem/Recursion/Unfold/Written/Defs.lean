module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Read
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter

/-! # The two original arms of the guarded List_extra.unfoldr declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written
open Core Elaboration Reconstruction.Expression
open Library.Lists
open Library.Structural
variable {w : World} {s : Scope} {b : Source.Binding}

/-- Locations are retained even for repeated references to the generator. -/
structure Syntax (s : Scope) (b : Source.Binding) where
  tested : Surface.Expr
  yes : Surface.Expr
  no : Surface.Expr
  f : Surface.Expr
  x : Surface.Expr
  y : Surface.Expr
  call : Surface.Expr
  partialCall : Surface.Expr
  self : Surface.Expr
  nextF : Surface.Expr
  nextX : Surface.Expr
  formals : ∃ n pf px, b.head = .function n [pf, px] ∧ b.annotation = none ∧ n.val = "unfoldr" ∧
    Unfoldr.variableIs s.visible "f" pf ∧ Unfoldr.variableIs s.visible "x" px
  rows : ∃ u v a just nothing py pz, b.body.val = .cases (some tested)
      [(⟨u, .app just [⟨a, .tuple [py, pz]⟩]⟩, yes), (⟨v, .app nothing []⟩, no)] ∧
    s.visible.constructorAt (components just) = some ["Maybe", "Just"] ∧
    s.visible.constructorAt (components nothing) = some ["Maybe", "Nothing"] ∧
    Unfoldr.variableIs s.visible "y" py ∧ Unfoldr.variableIs s.visible "x'" pz
  app : tested.val = .app f x
  emit : yes.val = .cons y call
  recur : call.val = .app partialCall nextX
  apply : partialCall.val = .app self nextF
  stop : no.val = .list []
  names : Unfoldr.refers "f" f ∧ Unfoldr.refers "x" x ∧ Unfoldr.refers "y" y ∧
    Unfoldr.refers "unfoldr" self ∧ Unfoldr.refers "f" nextF ∧ Unfoldr.refers "x'" nextX
  published : s.key "unfoldr" = Unfoldr.key
  recursiveVisible : s.visible.values.lookup "unfoldr" = some Unfoldr.key

structure Header (w : World) (s : Scope) (b : Source.Binding) where
  src : Syntax s b
  input : String
  item : String
  pending : s.pending.lookup "unfoldr" = some ⟨[input,item], ty⟩
  sym : w.frag.Const Spine.Cons.scheme
  visible : s.visible.values.lookup "::" = some Spine.Cons.key
  found : w.lookup Spine.Cons.key = some ⟨_, sym⟩

abbrev Header.ps (h : Header w s b) := [h.input,h.item]
abbrev names := ["x","f","unfoldr"]
abbrev bound := ["x'","y","x","f","unfoldr"]
abbrev paramsCtx := ((one ty).push producer).push (.param 0)
abbrev hitCtx := (paramsCtx.push (.param 1)).push (.param 0)
abbrev items : Ty 2 := .list (.param 1)

variable (h : Header w s b)
def root : Site h.ps := ⟨names, paramsCtx, b.body.val, items⟩
def children : Fin 3 → Site h.ps :=
  Fin.cases ⟨names, paramsCtx, h.src.tested.val, output⟩
    (Fin.cases ⟨bound, hitCtx, h.src.yes.val, items⟩ (fun _ => ⟨names, paramsCtx, h.src.no.val, items⟩))

/-- Only the variant split is special. The recursive call and scoped
constructor application use the ordinary expression rules. -/
inductive Split (h : Header w s b) : Forms h.ps where
  | rows : Split h (root h) (children h)

variable {I : TypeModel} {old : List TypeCtor} (m : (Maybe.group old).Realizes I) (δ : TyEnv 2)

def meaning : Handler (Split h) (Site.Value (ps := h.ps) δ)
  | _, _, _, .rows, cs, ρ =>
    match Unfoldr.next m δ (fun _ => cs 0 ρ) (ρ (0 : Fin 3)) with
    | none => cs 2 ρ
    | some (y, z) => cs 1 ((ρ.push (a := .param 1) y).push (a := .param 0) z)

end Silmaril.Logic.Lem.Recursion.Unfold.Written
