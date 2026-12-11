module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client.Thms
public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Names and primitive instances for the linked Vine definitions -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Table

open Lem
open Named (world)
open Lem.ToIsabelle.Variant.Ground.Example (plan checked)
open scoped Lem.Shallow
set_option maxRecDepth 30000
attribute [local irreducible] specialized after checked ToIsabelle.Variant.Indexed.Example.g

/-- The channel for pattern operations differs from constructor lookup. -/
theorem exported : Lem.Standard.Variant.Exported world (Lem.Standard.Variant.Indexed.Ground.schema checked) :=
  ((Lem.Standard.Variant.Indexed.Ground.exports? checked specialized).get (by lem_rfl)).down

abbrev G := checked.fields.group
abbrev i : plan.header.Index := ⟨0, by decide +kernel⟩
abbrev j : plan.header.Index := ⟨1, by decide +kernel⟩
abbrev riseTag : G.Tag i := ⟨1, by decide +kernel⟩
abbrev loadTag : G.Tag j := ⟨0, by decide +kernel⟩

def slot {ss} (d : Lem.Standard.Linked .hol ss) {k : Lem.Datatype.Adapter.Schema}
    (E : Lem.Standard.Variant.Exported d.development.world k) {x : k.header.Index}
    (c : k.group.Tag x) {a} (m : k.group.Op Lem.Datatype.Adapter.anchor x c a) :
    Elaboration.Entry d.development.world.frag :=
  letI := d.development.world.types
  let h := Elaboration.includeThrough (Lem.Standard.Variant.basis d) (Lem.Datatype.Adapter.inclusion E.layout)
  ⟨_, h.hom _ (.op Lem.Datatype.Adapter.anchor x c m)⟩

/-- Exactly seven emitted names, five library imports and four local
helpers in the verification theory. No helper is attributed to Lem. -/
def keys : Fin 16 → QName :=
  (routes.val.map Mapping.Route.target ++ Named.plan.val.map Mapping.Route.target ++
    ([⟨"pair", ","⟩, ⟨"pair", "SND"⟩, ⟨"bool", "COND"⟩, ⟨"list", "CONS"⟩, ⟨"list", "NIL"⟩,
     ⟨"verifyVine", "isRise"⟩, ⟨"verifyVine", "isLoad"⟩,
     ⟨"verifyVine", "riseArg"⟩, ⟨"verifyVine", "loadArg"⟩] : List QName)).get

def names : Names 16 := ⟨keys, by unfold Function.Injective; decide +kernel, by decide +kernel⟩

noncomputable def entry : Fin 16 → Elaboration.Entry world.frag :=
  ([⟨_, leaf.symbol⟩, ⟨_, rise.symbol⟩, ⟨_, load.symbol⟩, ⟨_, back.symbol⟩,
   ⟨_, after.bud.symbol⟩, ⟨_, after.read.symbol⟩, ⟨_, after.fallen.symbol⟩,
   ⟨_, world.data _ .pair⟩, ⟨_, world.data _ .snd⟩, ⟨_, world.data _ .cond⟩,
   ⟨_, world.lists _ .cons⟩, ⟨_, world.lists _ .nil⟩,
   slot specialized exported riseTag .test, slot specialized exported loadTag .test,
   slot specialized exported riseTag .select, slot specialized exported loadTag .select] :
      List (Elaboration.Entry world.frag)).get

/-- Empty argument vectors as stored by the expression linker. The
constructor schemes use the type-parameter function instead. -/
abbrev vType : Core.Ty 0 := .named vineHead Lem.Datatype.Adapter.anchor (fun _ => .bool)
abbrev kType : Core.Ty 0 := .named knotHead Lem.Datatype.Adapter.anchor (fun _ => .bool)

/-- A small first-order scheme table independent of the linker runtime. -/
def decl : Fin 16 → Core.Scheme :=
  ([⟨0, .arr .bool vine2⟩, ⟨0, .arr (.prod .bool knot3) vine2⟩,
    ⟨0, .arr (.prod .bool .bool) knot3⟩, ⟨0, .arr (.list vine2) knot3⟩,
    ⟨0, .arr .bool vType⟩, ⟨0, .arr vType .bool⟩, ⟨0, vType⟩,
    Basic.Lowering.pairScheme, ⟨2, .arr (.prod (.param 0) (.param 1)) (.param 1)⟩,
    ⟨1, .arr .bool (.arr (.param 0) (.arr (.param 0) (.param 0)))⟩,
    ⟨1, .arr (.param 0) (.arr (.list (.param 0)) (.list (.param 0)))⟩, ⟨1, .list (.param 0)⟩,
    ⟨0, .arr vine2 .bool⟩, ⟨0, .arr knot3 .bool⟩,
    ⟨0, .arr vine2 (.prod .bool knot3)⟩, ⟨0, .arr knot3 (.prod .bool .bool)⟩] : List Core.Scheme).get

theorem schemes : ∀ k, (entry k).1 = decl k := by
  have h : List.ofFn (fun k => (entry k).1) = List.ofFn decl := by lem_rfl
  exact congrFun (List.ofFn_injective h)

def frag : Core.Fragment := ⟨fun s => {k : Fin 16 // decl k = s}⟩
noncomputable def erase : Core.Hom frag world.frag := fun _ k => ((schemes k.val).trans k.property) ▸ (entry k.val).2
def eq : frag.SymbolEq := fun _ x y => if h : x.val = y.val then some ⟨Subtype.ext h⟩ else none

variable {O : TypeOps} (L : Library O)

theorem covers : ∀ k, ∀ x, x ∈ (ty L (decl k).body).vars := by
  apply of_decide_eq_true
  lem_rfl

def sig := names.signature fun k => scheme L (decl k) (covers L k)

def link : Link L frag (sig L) where
  key _ k := keys k.val
  covers s k := by rcases k with ⟨k,rfl⟩; exact covers L k
  declared s k := by rcases k with ⟨k,rfl⟩; exact names.declared _ k

theorem injective : Function.Injective (link L).name := by
  rintro ⟨_,k,rfl⟩ ⟨_,l,rfl⟩ e
  cases names.inj e; rfl

abbrev ref (k : Fin 16) (args : Fin (decl k).arity → Core.Ty 0) : Core.Ref frag 0 :=
  ⟨_, ⟨k, rfl⟩, args⟩

abbrev ground : Fin 0 → Core.Ty 0 := fun _ => .bool

def constructors := [ref 0 ground, ref 1 ground, ref 2 ground, ref 3 ground]
abbrev bud := ref 4 Fin.elim0
abbrev read := ref 5 Fin.elim0
abbrev fallen := ref 6 Fin.elim0

def pair (t : Core.Ty 0) := ref 7 (fun k => if k.val = 0 then .bool else t)
def snd (t : Core.Ty 0) := ref 8 (fun k => if k.val = 0 then .bool else t)
def cond := ref 9 (fun _ => .bool)
def cons := ref 10 (fun _ => vType)
def nil := ref 11 (fun _ => vType)
def isRise := ref 12 ground
def isLoad := ref 13 ground
def riseArg := ref 14 ground
def loadArg := ref 15 ground

def primitives := [pair kType, pair .bool, snd kType, snd .bool, cond, cons, nil, isRise, isLoad, riseArg, loadArg]
def imports := constructors ++ primitives
def clients := [bud, read, fallen]

theorem separate : ∀ q ∈ imports.map (fun r => keys r.sym.val), q ∉ clients.map (fun r => keys r.sym.val) :=
  by decide +kernel

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Table
