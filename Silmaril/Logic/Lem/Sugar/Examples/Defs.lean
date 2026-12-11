module

public import Silmaril.Logic.Lem.Sugar.Adapter.Standard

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

/-- Import a set from an earlier definition and quantify over its members.
The dependent source is supplied first. -/
def files : Elaboration.Sources :=
  [("b.lem", "import A assert p : exists (x IN A.s). x"), ("a.lem", "let s = {true}")]

def fileHooks := (Adapter.standard .hol (Sets.realizes_bind TypeModel.unit)).hooks

def everySources : Elaboration.Sources :=
  [("a.lem", "val every : (nat -> bool) -> bool let every p = forall n. p n")]

noncomputable def logicalHooks := (Adapter.logical .hol (Sets.realizes_bind TypeModel.unit)).hooks

/-- Read the actual definition at its closed type from the public interface. -/
def readEvery {r D inputs} (d : Elaboration.DevelopmentWith r D inputs) :
    Result ((Nat → Bool) → Bool) := do
  let name := fun s => ({span := default, val := s} : Surface.Name)
  let b ← d.exported ⟨name "A", [name "every"]⟩ (.arr (.arr .nat .bool) .bool)
  let _ := d.world.types
  return b.term.value d.world.runtime Fin.elim0

noncomputable def linkedEvery : Result ((Nat → Bool) → Bool) :=
  (Elaboration.linkSourcesWith _ _ logicalHooks everySources).bind fun d => readEvery d.development

def boundedSources : Elaboration.Sources :=
  [("a.lem", "let f (a:nat) (b:nat) (p:nat->bool) = forall (x IN {a;b;a}). p x")]

def readBounded {r D inputs} (d : Elaboration.DevelopmentWith r D inputs) :
    Result (Nat → Nat → (Nat → Bool) → Bool) := do
  let name := fun s => ({span := default, val := s} : Surface.Name)
  let b ← d.exported ⟨name "A", [name "f"]⟩ (.arr .nat (.arr .nat (.arr (.arr .nat .bool) .bool)))
  let _ := d.world.types
  return b.term.value d.world.runtime Fin.elim0

def linkedBounded : Result (Nat → Nat → (Nat → Bool) → Bool) :=
  (Elaboration.linkSourcesWith _ _ fileHooks boundedSources).bind fun d => readBounded d.development

def pairSources : Elaboration.Sources :=
  [("a.lem", "let seq (f:list nat -> bool -> nat) (b:bool) =
    [f xs b | forall ((xs,b) MEM [([],b);([],false);([],b)]) | true]")]

def readPairs {r D inputs} (d : Elaboration.DevelopmentWith r D inputs) :
    Result ((List Nat → Bool → Nat) → Bool → List Nat) := do
  let name := fun s => ({span := default, val := s} : Surface.Name)
  let f ← d.exported ⟨name "A", [name "seq"]⟩
    (.arr (.arr (.list .nat) (.arr .bool .nat)) (.arr .bool (.list .nat)))
  let _ := d.world.types
  return f.term.value d.world.runtime Fin.elim0

def linkedPairs : Result ((List Nat → Bool → Nat) → Bool → List Nat) :=
  (Elaboration.linkSourcesWith _ _ fileHooks pairSources).bind fun d => readPairs d.development

end Silmaril.Logic.Lem.Sugar.Examples
