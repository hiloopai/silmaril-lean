module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Library.Structural.Source.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # An unsigned Lem function on a recursive tree -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Examples.Tree
open Core Shallow Library.Structural
open scoped Shallow

def files := lem_files% ["p.lem" => "type tree 'a = Leaf of 'a | Node of tree 'a * tree 'a
  let choose t = match t with
    | Leaf x -> x
    | Node (Leaf x) y -> match y with Leaf y -> if y then x else false | Node _ _ -> x end
    | Node (Node _ _) (Leaf x) -> x | Node (Node _ _) (Node _ _) -> false end"]

def linked := lem_standard% files .hol

namespace Schema

abbrev header (old : List TypeCtor) : Datatype.Header := ⟨["P"], ["tree"], 1, 0, old⟩

def group (old : List TypeCtor) : Datatype.Group (header old) :=
  ⟨fun _ => .variant ["Leaf", "Node"] fun c =>
    if c.val = 0 then ⟨1, fun _ => .atom ⟨.param 0, trivial⟩⟩ else ⟨2, fun _ => .member 0⟩⟩

abbrev Input (P : Datatype.Adapter.Prepared) (ν : Fin 0 → Nat) (δ : TyEnv 1) :=
  @Val 1 P.types δ ((header []).self ν 0)

variable {P : Datatype.Adapter.Prepared} {old : List TypeCtor}
  (c : Source.Checked P (header old) (group old)) {ν : Fin 0 → Nat} {δ : TyEnv 1}

def leaf (h : (δ 0).carrier = Bool) (b : Bool) : Input P ν δ :=
  c.law.make ν δ 0 (0 : Fin 2) (fun _ => cast h.symm b)

def node (x y : Input P ν δ) : Input P ν δ :=
  c.law.make ν δ 0 (1 : Fin 2) (fun i => if i.val = 0 then x else y)

end Schema

def family := linked.prepared.groups.families[0]'(by decide +kernel)
def prior := family.schema.header.old

/-- Check the source order and every field against the allocator's actual layout. -/
def checked : Source.Checked linked.prepared.groups (Schema.header prior) (Schema.group prior) where
  f := family
  one := by lem_rfl
  regular := by lem_rfl
  hd := by lem_rfl
  eq := Source.shape_injective (by lem_rfl)

/-- Retain the finite indexing functions of the inferred instance for kernel
reduction. The export and the Boolean parameter are checked independently. -/
def parameters (w : Elaboration.World) : Option ((Fin 0 → Nat) × (Fin 1 → Ty 0)) := do
  let ⟨⟨0, .arr (.named ⟨_, _, 1, 0⟩ ν τ) _⟩, _⟩ ← w.lookup ["P", "choose"] | none
  return (ν, τ)

def inst := (parameters linked.development.world).get (by decide +kernel)
def args := inst.2
def sizes := inst.1
theorem args_zero : args 0 = .bool := by lem_rfl

def tree : Ty 0 := .named ((Schema.header []).head 0) sizes args
def ref := lem_export% linked.development ["P", "choose"] ⟨0, .arr tree .bool⟩

attribute [local irreducible] sizes args
def env : TyEnv 1 := fun i => @Ty.denote 0 linked.prepared.groups.types Fin.elim0 (args i)
theorem label_eq : (env 0).carrier = Bool := by rw [env, args_zero]; rfl

attribute [local irreducible] linked checked
abbrev Value := Schema.Input linked.prepared.groups sizes env

-- Proof interfaces to the actual carrier. Avoid recompiling the prepared
-- world into each wrapper. The source client is executable through Standard.
noncomputable def leaf (b : Bool) : Value := Schema.leaf (ν := sizes) checked label_eq b
noncomputable def node (x y : Value) : Value := Schema.node (ν := sizes) (δ := env) checked x y
noncomputable def choose (x : Value) : Bool := ref.apply Fin.elim0 x

end Silmaril.Logic.Lem.Pattern.Linker.Examples.Tree
