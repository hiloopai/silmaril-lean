module

public import Silmaril.Logic.Lem.Sugar.Source.Link
public import Silmaril.Logic.Lem.Surface.Defs

/-! # Parsed examples using the file linker's child derivations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Examples
open Core Source Pattern

attribute [local instance] TypeModel.unit

def base : Elaboration.World where
  frag := (Data.fragment.sum Lists.fragment).sum Primitives.fragment
  data := Hom.left.comp Hom.left
  lists := Hom.right.comp Hom.left
  lookup _ := none
  model := fun [_] => (Data.model.sum Lists.model).sum Primitives.model

def lib : Library base.model := ⟨⟨base.data, rfl⟩, ⟨base.lists, rfl⟩⟩

abbrev listT : Ty 1 := .list (.param 0)

def ret : Elaboration.Body base.frag (returnScheme listT) :=
  .lam (lib.literal _ [.var 0])

def bind (rev : Bool) : Elaboration.Body base.frag (bindScheme listT rev) :=
  match rev with
  | true => .lam (.lam (lib.concatMap (.var 1) (.var 0)))
  | false => .lam (.lam (lib.concatMap (.var 1) (.var 0)))

def world (rev : Bool) : Elaboration.World :=
  (base.extend ["M", "return"] _ ret).extend ["M", "bind"] _ ((bind rev).map Hom.left)

def ns : Elaboration.Namespace :=
  let m := Elaboration.Namespace.mk ["M"] [("return", ["M", "return"]), ("bind", ["M", "bind"])] []
  let ops := ["not", "&&", "||", "-->", "<->", "xor"]
  .mk ["Demo"] (ops.map fun x => (x, ["Bool", x])) [("M", m)]

def config (rev : Bool) : Config (world rev).model 0 where
  ns := ns
  patterns := {
    data := ⟨(world rev).data, rfl⟩
    primitives := ⟨(Hom.right.comp Hom.left).comp Hom.left, rfl⟩
    annotation? := fun ty => (Elaboration.lowerType [] 20 ty).toOption.map Subtype.val }
  lists := ⟨(world rev).lists, rfl⟩
  monad? := lookupMonad (world rev) ns (fun k => if k == ["M", "t"] then some listT else none)

def parse (src : String) : Result Surface.Expr := do
  let file ← Surface.parseFile ("let demo = " ++ src)
  let [⟨_, .value (.plain _ b)⟩] := file.decls | throw ⟨default, "expected one expression"⟩
  return b.body

def recur (rev : Bool) : Recur (linkedChild (world rev) ns []) :=
  linkedRecur (world rev) ns [] (Elaboration.synth (world rev) ns [] 64)

def run (src : String) (a : Ty 0) (rev := false) : Result (Val Fin.elim0 a) := do
  let e ← parse src
  let t ← Sugar.lower (config rev) (recur rev) (fun _ => none) [] e a
  return t.val.value (world rev).model Fin.elim0

/-- The same source environment with the logical quantifier adjoined. -/
abbrev logical := base.frag.sum ⟨Indreln.Compile.Quantifier⟩

noncomputable def logicalModel : Model logical := base.model.sum Indreln.Compile.quantifierModel

def logicalConfig : Config logicalModel 0 where
  ns := ns
  patterns := {
    data := ⟨base.data.comp Hom.left, rfl⟩
    primitives := ⟨Hom.right.comp Hom.left, rfl⟩
    annotation? := fun ty => (Elaboration.lowerType [] 20 ty).toOption.map Subtype.val }
  lists := ⟨base.lists.comp Hom.left, rfl⟩
  full? := some ⟨Hom.right, rfl⟩

def logicalChild : Child logical 0 := fun l src a t =>
  ∃ u, linkedChild base ns [] l src a u ∧ t = u.map Hom.left

def logicalRecur : Recur logicalChild := fun l src hint => do
  let go := linkedRecur base ns [] (Elaboration.synth base ns [] 64)
  let ⟨a, t, h⟩ ← go l src hint
  return ⟨a, t.map Hom.left, t, h, rfl⟩

noncomputable def logicalTerm (src : String) (a : Ty 0) (hint : Hints 0 := fun _ => none) :
    Result (Term logical Fin.elim0 a) := do
  let e ← parse src
  return (← Sugar.lower logicalConfig logicalRecur hint [] e a).val

end Silmaril.Logic.Lem.Sugar.Examples
