module

import all Silmaril.Logic.Lem.Datatype.Source.Whole.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A Boolean label and a list of labeled children in two parsed files -/

namespace Silmaril.Logic.Lem.Datatype.Positive.Polynomial.Tests
open Elaboration Reconstruction Reconstruction.Whole
open scoped Shallow
set_option maxRecDepth 60000

private def types := lem_files% ["label.lem" =>
  "type marked 'a = Ended of bool | More of bool * 'a
   type path = Step of marked path",
  "kids.lem" =>
  "type batch 'a = Kids of list (bool * 'a)
   type tree = Roll of batch tree"]

private def target (hol : Bool) := if hol then Surface.Target.hol else .isabelle
private def linked (hol : Bool) := types.standard (target hol) (by cases hol <;> lem_rfl)

private def layouts {t ss} (d : Standard.Linked t ss) : Bool :=
  let p := d.prepared.groups
  p.indexed.length == 2 && p.families.length == 2 &&
    p.families.all (fun f => decide (Slots f.schema.group) && !decide (Uniform f.schema.group)) &&
    d.development.files.jobs.length == 4

private theorem classified (hol : Bool) : layouts (linked hol) = true := by cases hol <;> lem_rfl

private theorem matching (hol : Bool) :
    let d := linked hol
    let b := eraseBuild d.development
    ∃ x : BatchTree (Datatypes.profile d.prepared.groups) (target hol) d.source.inputs b,
      x.Matches (Datatypes.alignment d.prepared.groups) ∧ ChainTree.erase b.chain x.files = b.order := by
  obtain ⟨x, hx⟩ := (Source.Whole.reader (linked hol).prepared).covers (linked hol).development rfl
    (by cases hol <;> lem_rfl)
  exact ⟨x, hx, ChainTree.erase_eq _ _⟩

-- Removing the list makes a child mandatory. Introducing a function
-- domain containing the child loses the polynomial decomposition.
private def required := lem_files% ["kids.lem" =>
  "type batch 'a = Kids of (bool * 'a)
   type tree = Roll of batch tree"]

private def negative := lem_files% ["kids.lem" =>
  "type batch 'a = Kids of list (bool * ('a -> bool))
   type tree = Leaf | Roll of batch tree"]

private theorem noSeed (hol : Bool) :
    (Standard.linkFiles (target hol) required.val).toOption.isSome = false := by cases hol <;> lem_rfl
private theorem noPositions (hol : Bool) :
    (Standard.linkFiles (target hol) negative.val).toOption.isSome = false := by cases hol <;> lem_rfl

-- Both native provers accept these strictly positive codomains.
-- Only the Boolean domain has a certified finite enumeration here.
private def choice := lem_files% ["expo.lem" =>
  "type choice = Done | Ask of (bool -> choice)"]
private def fan := lem_files% ["infinite.lem" =>
  "type fan 'a = Stop | Children of ('a -> fan 'a)"]

private theorem arrowDomains (hol : Bool) :
    (Standard.linkFiles (target hol) choice.val).toOption.isSome = true ∧
    (Standard.linkFiles (target hol) fan.val).toOption.isSome = false := by
  cases hol <;> constructor <;> lem_rfl

end Silmaril.Logic.Lem.Datatype.Positive.Polynomial.Tests
