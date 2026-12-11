module

import all Silmaril.Logic.Lem.Datatype.Nested.Link.Whole
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Datatype.Nested.Link.Whole

/-! # Exact source clients for the opt-in nested datatype policy -/

namespace Silmaril.Logic.Lem.Datatype.Nested.Link.Tests
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def original := lem_files% ["client.lem" =>
  "type nest 'a = Stop | More of 'a * nest (nest 'a)
   let tip = More true (More Stop Stop)"]

private def chosen : Option Family := do
  let f ← original.val.head?
  let ⟨_, .types [d]⟩ ← f.decls.head? | none
  return (← (check ["Client"] .initial d).toOption).val.family

private def S := chosen.get (by lem_rfl)
private def link (t : Surface.Target) (fs : List Surface.File) :=
  linkFilesWith (rules S .initial t) (S.install .unit) (hooks (S.realizes .unit) .initial t) fs

private def target (hol : Bool) : Surface.Target := if hol then .hol else .isabelle

private def development (hol : Bool) :=
  (link (target hol) original.val).toOption.get (by cases hol <;> lem_rfl)

private theorem covered (hol : Bool) :
    ∃ x : Reconstruction.Whole.BatchTree (profile S .initial) (target hol) original.val
      (Reconstruction.eraseBuild (development hol)), x.Matches (alignment S .initial) :=
  (reader S .initial (target hol)).covers (development hol) rfl (by cases hol <;> lem_rfl)

private theorem source : ∃ d, InSources original.val ["Client"] (.types [d]) :=
  ⟨_, _, .head _, "Client", by lem_rfl, .head⟩

private theorem constructors (hol : Bool) :
    ∃ d s, InSources original.val ["Client"] (.types [d]) ∧ s.path = ["Client"] ∧
      ∃ a : Formed S .initial s d, (publication a.val.val).valid s ∧
        Exposes (development hol).world.frame a.val.val := by
  obtain ⟨d, occ⟩ := source
  obtain ⟨s, atPath, ops⟩ := declaredIn (development hol) occ
  exact ⟨d, s, occ, atPath, ops⟩

private def tipType : Scheme := ⟨0, .named S.head (fun _ => 0) (fun _ => .bool)⟩
private def moreType : Scheme := ⟨1, .arr (S.ty 0) (.arr (S.ty 2) (S.ty 1))⟩

private def saved (hol : Bool) (name : String) :=
  ((development hol).world.lookup ["Client", name]).map (·.1)

private theorem schemes (hol : Bool) :
    saved hol "tip" = some tipType ∧ saved hol "More" = some moreType := by
  cases hol <;> constructor <;> lem_rfl

private def annotated := lem_files% ["client.lem" =>
  "type nest 'a = Stop | More of 'a * nest (nest 'a)
   let tip : nest bool = More true (More Stop Stop)"]

private theorem annotation (hol : Bool) : (link (target hol) annotated.val).toOption.isSome := by
  cases hol <;> lem_rfl

-- The typed annotation introduces a transport. The whole reader for
-- this spelling is an executable check, separate from the kernel proofs.
private def readsAnnotation (t : Surface.Target) : Bool :=
  match link t annotated.val with
  | .error _ => false
  | .ok b => ((reader S .initial t).files? b.files rfl).isSome

#guard readsAnnotation .hol && readsAnnotation .isabelle

private def collapsed := lem_files% ["client.lem" =>
  "type nest 'a = Stop | More of 'a * nest 'a"]

private def duplicate := lem_files% ["client.lem" =>
  "type nest 'a = More | More of 'a * nest (nest 'a)"]

private def shallow := lem_files% ["client.lem" =>
  "type nest 'a = Stop | More of 'a * nest (nest 'a)
   let tip = More true (More true Stop)"]

private theorem rejected (hol : Bool) :
    (link (target hol) collapsed.val).toOption.isNone ∧
    (link (target hol) duplicate.val).toOption.isNone ∧
    (link (target hol) shallow.val).toOption.isNone := by
  cases hol <;> refine ⟨?_, ?_, ?_⟩ <;> lem_rfl

end Silmaril.Logic.Lem.Datatype.Nested.Link.Tests
