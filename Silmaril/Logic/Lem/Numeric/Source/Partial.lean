module

public import Silmaril.Logic.Lem.Numeric.Source.Defs
public import Silmaril.Logic.Lem.Numeric.Adapter.Slots
public import Silmaril.Logic.Lem.Elaboration.Signature.Partial

/-! # Ordinary type holes in annotations with symbolic lengths -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source
open Elaboration (Namespace Check reject inferredNames)
open Elaboration.PartialDomain (written numberWith)

namespace Partial

/-- Only the ordinary slots change. Length occurrences keep their
positions even when the written ordinary names are permuted. -/
abbrev params (ps : Params) (t : Surface.Ty) (k : Nat) : Params :=
  ⟨written t ++ inferredNames k, ps.sizes⟩

structure Template (ns : Namespace) (ps : Params) (t : Surface.Ty) where
  source : Surface.Ty
  holes : Nat
  numbered : numberWith (written t) t 0 = some (source, holes)
  positive : holes ≠ 0
  body : (params ps t holes).Ty
  formed : TypeIn ns (params ps t holes) source.val body
  /-- Length erasure here tests only occurrence of ordinary parameters. -/
  uses : Elaboration.Signature.UsesParams ⟨(params ps t holes).types, body.erase (fun _ => 0)⟩

def template? (ns : Namespace) (ps : Params) (fuel : Nat) (t : Surface.Ty) :
    Option (Template ns ps t) :=
  match h : numberWith (written t) t 0 with
  | none => none
  | some (u, k) =>
    if nz : k ≠ 0 then do
      let qs := params ps t k
      let ⟨a, ha⟩ ← (lowerTypeIn ns qs fuel u).toOption
      if ok : Elaboration.Signature.UsesParams ⟨qs.types, a.erase (fun _ => 0)⟩ then
        return ⟨u, k, h, nz, a, ha, ok⟩
      else none
    else none

variable {ns : Namespace} {ps : Params} {t : Surface.Ty}

abbrev Template.names (u : Template ns ps t) := (params ps t u.holes).types

abbrev Template.Fixed (u : Template ns ps t) (τ : Fin u.names.length → ps.Ty) : Prop :=
  ∀ i, i.val < (written t).length → (ps.types.finIdxOf? (u.names.get i)).map Ty.param = some (τ i)

/-- Agreement before specialization. No length variable is solved for
or replaced by a sample width. -/
structure Instance (ns : Namespace) (ps : Params) (t : Surface.Ty) (a : ps.Ty) where
  template : Template ns ps t
  args : Fin template.names.length → ps.Ty
  fixed : template.Fixed args
  same : template.body.subst args .var = a

def Template.check (u : Template ns ps t) (a : ps.Ty) : Check (Instance ns ps t a) := do
  let slots := (Adapter.collect u.body a).types
  let τ ← Elaboration.gather fun i =>
    (slots.lookup i).elim (reject t.span "undetermined ordinary argument in numeric annotation") Except.ok
  if fixed : u.Fixed τ then
    if same : u.body.subst τ .var = a then return ⟨u, τ, fixed, same⟩
    else reject t.span "partial numeric annotation disagrees with type or symbolic width"
  else reject t.span "partial numeric annotation disagrees with a named type parameter"

end Partial

/-- Value specifications still require complete formation. Only a
checked operand or pattern domain can supply an instance. -/
abbrev Ascribed (ns : Namespace) (ps : Params) (t : Surface.Ty) (a : ps.Ty) : Prop :=
  TypeIn ns ps t.val a ∨ Nonempty (Partial.Instance ns ps t a)

def ascribed (ns : Namespace) (ps : Params) (fuel : Nat) (t : Surface.Ty)
    (hint : Option ps.Ty) : Check {a // Ascribed ns ps t a} :=
  match lowerTypeIn ns ps fuel t with
  | .ok ⟨a, h⟩ => .ok ⟨a, .inl h⟩
  | .error err => do
    let some a := hint | throw err
    let some u := Partial.template? ns ps fuel t | throw err
    let inst ← u.check a
    return ⟨a, .inr ⟨inst⟩⟩

end Silmaril.Logic.Lem.Numeric.Source
