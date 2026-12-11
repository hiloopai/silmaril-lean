module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Readback
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Thms

/-! # Ground imports and qualified finite-map declarations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
namespace Native
open Core Standard.VerifiedTargets.Emitted

def primitive : List Op := [.neg, .conj, .disj, .eqGraph]
def external (isabelle : Bool) : List Op :=
  [.empty, .uncurry, .graph, .zero, .suc] ++
    if isabelle then [.update, .ball, .bex] else [.fupdate, .pair, .fevery]

def ops (isabelle : Bool) : List Op := primitive ++ external isabelle

/-- HOL4 uses qualified declarations and four builtins. Isabelle uses
the displayed operation coordinates, including the input abbreviations
for empty and update. They are not claims of kernel constant identity. -/
def name (isabelle : Bool) : Op → Elaboration.Key
  | .neg => Boolean.name isabelle .neg
  | .conj => Boolean.name isabelle (.bin .conj)
  | .disj => Boolean.name isabelle (.bin .disj)
  | .eqGraph => Boolean.name isabelle (.bin .equiv)
  | .empty => if isabelle then ["Map", "empty"] else ["finite_map", "FEMPTY"]
  | .uncurry => if isabelle then ["Product_Type", "prod.case_prod"] else ["pair", "UNCURRY"]
  | .graph => if isabelle then ["LemExtraDefs", "map_to_set"] else ["lem", "FMAP_TO_SET"]
  | .zero => if isabelle then ["Groups", "zero_class.zero"] else ["num", "0"]
  | .suc => if isabelle then ["Nat", "Suc"] else ["num", "SUC"]
  | .update => ["Lem", "map_update"]
  | .ball => ["Set", "Ball"]
  | .bex => ["Set", "Bex"]
  | .fupdate => ["finite_map", "FUPDATE"]
  | .pair => ["pair", ","]
  | .fevery => ["finite_map", "FEVERY"]

abbrev ref (s : Instance) := Ground.ref (ty s)

def table (s : Instance) (isabelle : Bool) : ImportsTable (F s) :=
  ⟨fun r => name isabelle (Ground.op r.sym), (ops isabelle).map (ref s)⟩

variable {O : HOL4.TypeOps} (L : HOL4.FromLem.Library O) (S : HOL4.Signature O)
open HOL4.FromLem (Globals)

def builtin : Globals L (F instanceNB) S 0
  | Δ, ⟨_, .op .neg, _⟩ => Boolean.globals L Δ (Boolean.ref .neg)
  | Δ, ⟨_, .op .conj, _⟩ => Boolean.globals L Δ (Boolean.ref (.bin .conj))
  | Δ, ⟨_, .op .disj, _⟩ => Boolean.globals L Δ (Boolean.ref (.bin .disj))
  | _, ⟨_, .op .eqGraph, _⟩ => HOL4.FromLem.Basic.eqT (HOL4.FromLem.ty L instanceNB.set)
  | _, _ => .choice (.lam _ (.bool true))

/-- The type arguments of the pinned instances are nat, bool, and
(for UNCURRY) bool. A declaration with a different result fails lookup. -/
def arguments : Ground.Substitutions O (F instanceNB) :=
  fun _ _ i => if i.val = 0 then HOL4.FromLem.ty L .nat else .bool

def globals : Globals L (F instanceNB) S 0 :=
  Ground.link (builtin L S) (table instanceNB false) primitive (arguments L)

def declared : Bool :=
  L.name ⟨mapHead, Fin.elim0⟩ == ⟨"finite_map", "fmap"⟩ &&
    Ground.declared L S (table instanceNB false) primitive (arguments L)

theorem named (h : declared L S) :
    Ground.Named (globals L S) (table instanceNB false) (primitive.map (ref instanceNB)) :=
  Ground.link_named _ _ _ _ (Bool.and_eq_true_iff.mp h).2

end Native

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
