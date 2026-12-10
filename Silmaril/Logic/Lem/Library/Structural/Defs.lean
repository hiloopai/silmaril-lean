module

public import Silmaril.Logic.Lem.Library.Structural.Source.Layout
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Defs

/-! # The two nominal variants in Lem's Maybe and Either libraries -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural
open Core

/-- Check the complete allocated group, retaining the surrounding type table. -/
def findGroup (p : Datatype.Adapter.Prepared) (expected : List TypeCtor → Datatype.Adapter.Schema) :
    Option {old // (expected old).group.Realizes p.types} :=
  letI : DecidableEq Datatype.Adapter.Schema := Source.layoutEq
  p.families.attach.findSome? fun ⟨f, mem⟩ =>
    let old := f.schema.header.old
    if e : f.schema = expected old then some ⟨old, e ▸ p.realizes f mem⟩ else none

namespace Maybe

abbrev header (old : List TypeCtor) : Datatype.Header := ⟨["Maybe"], ["maybe"], 1, 0, old⟩
abbrev head := Indreln.Source.Adapter.maybeHead
abbrev ty {n} (a : Ty n) := Indreln.Source.Adapter.maybeTy a

def group (old : List TypeCtor) : Datatype.Group (header old) :=
  ⟨fun _ => .variant ["Nothing", "Just"] fun c =>
    if c.val = 0 then ⟨0, Fin.elim0⟩ else ⟨1, fun _ => .atom ⟨.param 0, trivial⟩⟩⟩

def schema (old : List TypeCtor) : Datatype.Adapter.Schema := ⟨_, group old⟩

variable {old : List TypeCtor} {D : TypeModel} (h : (group old).Realizes D) (δ : TyEnv 1)

abbrev Value (D : TypeModel) (δ : TyEnv 1) := @Val _ D δ ((header []).self Fin.elim0 0)

def pack : Option (δ 0).carrier → Value D δ
  | none => h.make Fin.elim0 δ 0 (0 : Fin 2) (fun i : Fin 0 => i.elim0)
  | some x => h.make Fin.elim0 δ 0 (1 : Fin 2) (fun _ => x)

def unpack (x : Value D δ) : Option (δ 0).carrier :=
  if h.test Fin.elim0 δ 0 (1 : Fin 2) x then some (h.select Fin.elim0 δ 0 (1 : Fin 2) x (0 : Fin 1))
  else none

end Maybe

namespace Either

abbrev header (old : List TypeCtor) : Datatype.Header := ⟨["Either"], ["either"], 2, 0, old⟩
abbrev head := (header []).head 0
abbrev ty {n} (a b : Ty n) : Ty n := .named head Fin.elim0 (args₂ a b)

def group (old : List TypeCtor) : Datatype.Group (header old) :=
  ⟨fun _ => .variant ["Left", "Right"] fun c => ⟨1, fun _ => .atom ⟨.param c, trivial⟩⟩⟩

def schema (old : List TypeCtor) : Datatype.Adapter.Schema := ⟨_, group old⟩

variable {old : List TypeCtor} {D : TypeModel} (h : (group old).Realizes D) (δ : TyEnv 2)

abbrev Value (D : TypeModel) (δ : TyEnv 2) := @Val _ D δ ((header []).self Fin.elim0 0)

def pack : (δ 0).carrier ⊕ (δ 1).carrier → Value D δ
  | .inl x => h.make Fin.elim0 δ 0 (0 : Fin 2) (fun _ => x)
  | .inr x => h.make Fin.elim0 δ 0 (1 : Fin 2) (fun _ => x)

def unpack (x : Value D δ) : (δ 0).carrier ⊕ (δ 1).carrier :=
  if h.test Fin.elim0 δ 0 (0 : Fin 2) x then .inl (h.select Fin.elim0 δ 0 (0 : Fin 2) x (0 : Fin 1))
  else .inr (h.select Fin.elim0 δ 0 (1 : Fin 2) x (0 : Fin 1))

end Either
end Silmaril.Logic.Lem.Library.Structural
