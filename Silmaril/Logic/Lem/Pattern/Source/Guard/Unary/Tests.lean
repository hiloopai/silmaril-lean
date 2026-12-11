module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Pattern.Partial.Linked.Defs
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Defs
meta import Lean.Util.CollectAxioms

/-! # Guarded lets distinguish the public and allocated Just symbols

Type from rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd,
library/maybe.lem lines 15–17. See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Pattern.Source.Guard.Unary.Tests
open Core Elaboration Reconstruction.Expression.Read
open scoped Shallow

set_option maxRecDepth 48000
set_option Elab.async false

private def files := lem_files% ["maybe.lem" => "type maybe 'a = Nothing | Just of 'a"]
private def d (isa : Bool) := files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
private abbrev w (isa : Bool) := (d isa).development.world
private def ns (isa : Bool) := publicNames (d isa).development.exports
private def path : Surface.Path := ⟨⟨default, "Maybe"⟩, [⟨default, "Just"⟩]⟩
private abbrev arg : Ty 1 := .param 0
private abbrev maybe (args : Fin 1 → Ty 1) :=
  Ty.named Library.Structural.Maybe.head Datatype.Adapter.anchor args
private abbrev sig : Core.Scheme := ⟨1, .arr arg (maybe .param)⟩
private abbrev opt := maybe (fun _ => arg)
private abbrev Make (isa : Bool) := Closed (w isa).frag (.arr arg opt)

-- Specialize both the actual published global and the pattern injection.
private def published (isa : Bool) : Make isa :=
  let v := (Shallow.value? (d isa).development ["Maybe", "Just"] sig).get (by cases isa <;> lem_rfl)
  .global ⟨sig, v.symbol, fun _ => arg⟩

private def allocated? (isa : Bool) : Option (Make isa) :=
  let i := Mixed.standard (d isa)
  letI := (w isa).types
  letI := i.patterns.observations i.views
  do
    let h ← (Mixed.resolver i ["a"] (ns isa)).head? path
    let m ← h.instantiate opt >>= Partial.Linked.unary? arg
    return m.1

private def allocated (isa : Bool) := (allocated? isa).get (by cases isa <;> lem_rfl)

private def checkHead (isa : Bool) (t : Make isa) :=
  (Combined.datatypes (d isa)).maker (ns isa) ["a"] [] default path arg opt t

private def accepts (isa : Bool) (t : Make isa) :=
  let R := Mixed.resolver (Mixed.standard (d isa)) ["a"] (ns isa)
  ((names? R [] path t).isSome, (checkHead isa t).isSome)

private theorem accepts_allocated (isa : Bool) : accepts isa (allocated isa) = (true, true) := by
  cases isa <;> lem_rfl

private theorem rejects_published (isa : Bool) : accepts isa (published isa) = (false, false) := by
  cases isa <;> lem_rfl

private theorem distinct (isa : Bool) : published isa ≠ allocated isa := by
  intro h
  have e := (rejects_published isa).symm.trans ((congrArg (accepts isa) h).trans (accepts_allocated isa))
  cases e

private def checked (isa : Bool) :=
  (checkHead isa (allocated isa)).get (congrArg Prod.snd (accepts_allocated isa))

-- The names test concerns the pattern injection. Compare also the
-- expression head returned by the maker, before any application.
private def matchesHead (isa : Bool) (t : Core.Linked (w isa).frag 1 0) :=
  (Directives.Linker.sameSyntaxWith (w isa).symbolEq (checked isa).val.erase t).isSome

private theorem rejects_head (isa : Bool) :
    matchesHead isa (checked isa).val.erase = true ∧ matchesHead isa (published isa).erase = false := by
  cases isa <;> constructor <;> lem_rfl

private theorem distinct_head (isa : Bool) : (published isa).erase ≠ (checked isa).val.erase := by
  intro h
  obtain ⟨a,b⟩ := rejects_head isa
  rw [h, a] at b; cases b

-- Evaluate the two lexical copies of the curried constructor, then
-- use the maker's unary introduction law for the pattern operation.
private theorem call_eq (isa : Bool) (δ : TyEnv 1) :
    letI := (w isa).types
    (published isa).value (w isa).runtime δ =
      (checked isa).val.eval (w isa).runtime δ (fun j => j.elim0) := by
  cases isa <;> lem_rfl

private theorem value_eq (isa : Bool) (δ : TyEnv 1) :
    letI := (w isa).types
    (published isa).value (w isa).runtime δ = (allocated isa).value (w isa).runtime δ :=
  (call_eq isa δ).trans ((checked isa).property.2 δ _)

run_cmd do
  for n in [``accepts_allocated, ``rejects_published, ``distinct, ``distinct_head, ``value_eq] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Pattern.Source.Guard.Unary.Tests
