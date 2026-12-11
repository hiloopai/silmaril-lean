module

import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Models
import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Under
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
meta import Lean.Util.CollectAxioms

/-! # Reading Machine_word methods with a phantom type parameter

The declarations of Size, native_size, its inline and its two clients
are excerpts of reMs Lem 3802cb04, library/machine_word.lem. See
NOTICES/Lem/LICENSE. The extra initial binding precedes the inline.
-/

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole.SizeTests
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 60000

private def src := lem_files% ["machine_word.lem" => "
type mword 'a
class (Size 'a)
  val size : nat
end
val initial : forall 'a. Size 'a => mword 'a -> nat
let initial x = size
val native_size : forall 'a. nat
let inline {isabelle;hol} size = native_size
type itself 'a
val size_itself : forall 'a. Size 'a => itself 'a -> nat
let size_itself x = size
type ty8
val size_test_fn : forall 'a. Size 'a => mword 'a -> nat
let size_test_fn _ = size"]

private def project (isa : Bool) := src.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
private abbrev link (isa : Bool) := CrossTarget.Spine.standard (project isa)
private def policy (isa : Bool) := (project isa).prepared
private def name (word : Bool) := if word then "size_test_fn" else "size_itself"
private def find? (isa : Bool) (k : String) :=
  let jobs := CrossTarget.Scheduled.sites (link isa).development.files
  jobs.attach.find? fun a => k ∈ a.val.pub.values

private def loc (isa word : Bool) := (find? isa (name word)).get (by cases isa <;> cases word <;> lem_rfl)

private def inspectAt (isa : Bool) (a : CrossTarget.Scheduled.Site (link isa).world) :=
  Under.read? (policy isa) (.refl _) a.rules a.types a.install.extension a.scope a.decl a.pub 32 (policy isa).hooks

private def inspect (isa word : Bool) := inspectAt isa (loc isa word).val

example (isa : Bool) : (find? isa "initial").any (fun a => (inspectAt isa a.val).isSome) := by
  cases isa <;> lem_rfl

private theorem reads (isa word : Bool) : (inspect isa word).isSome := by
  cases isa <;> cases word <;> lem_rfl

private def domain (word : Bool) : Ty 1 :=
  if word then Library.Word.mword (.param 0) else Library.Word.itself (.param 0)

private def spec (word : Bool) : Qualified :=
  ⟨⟨1, .arr (domain word) .nat⟩, [⟨Library.Word.sizeClass, 0⟩]⟩

private def checked (isa word : Bool) := (inspect isa word).get (reads isa word)

private theorem signature (isa word : Bool) : (checked isa word).1.q = spec word := by
  cases isa <;> cases word <;> lem_rfl

private def useSize (isa word : Bool) :=
  (Shallow.value? (project isa).development ["Machine_word", name word] (spec word).lower).get
    (by cases isa <;> cases word <;> lem_rfl)

private def initial (isa : Bool) :=
  (Shallow.value? (project isa).development ["Machine_word", "initial"] (spec true).lower).get
    (by cases isa <;> lem_rfl)

private theorem projection (isa : Bool) (δ : TyEnv 1) (d : Nat × Bool)
    (x : @Val _ (policy isa).types δ (domain true)) :
    (initial isa).apply δ d x = d.1 := by cases isa <;> lem_rfl

private def native (isa : Bool) :=
  (Shallow.value? (project isa).development ["Machine_word", "native_size"] ⟨1, .nat⟩).get
    (by cases isa <;> lem_rfl)

private theorem selected (isa word : Bool) (δ : TyEnv 1) (d : Nat × Bool)
    (x : @Val _ (policy isa).types δ (domain word)) :
    (useSize isa word).apply δ d x = (native isa).apply (fun _ => δ 0) := by
  cases isa <;> cases word <;> lem_rfl

open Standard.Denotation.Whole in
example (isa word : Bool) (I : Development.InstallPolicy)
    (C : Development.Contract (World.start (link isa).policy (link isa).types).frag)
    (N : (Development.linked (link isa).development I C).Model) :
    qualifiedMeaningWith _ _ (checked isa word).2.installation (N.val.reduct (loc isa word).val.suffix.hom) :=
  Body.agrees_at I C (loc isa word).val (loc isa word).property (checked isa word).2 N

-- An identical dictionary type with a different canonical class name cannot supply the method.
private def localSlot {n} (cls : Class) (i : Fin n) (a : Ty n) : Bool :=
  let r : Requirement n := ⟨cls, i⟩
  let slots := Adapter.dictionaries [Adapter.dictionaryName r] (fun _ => r.goal.dict)
  let u : Symbol Data.fragment _ := .method Library.Word.sizeClass ⟨0, by decide⟩
  (localArgument? slots u a).isSome

example : localSlot Library.Word.sizeClass (0 : Fin 1) .nat = true := by lem_rfl
example : localSlot { Library.Word.sizeClass with path := ["Other", "Size"] } (0 : Fin 1) .nat = false := by lem_rfl
example : localSlot Library.Word.sizeClass (0 : Fin 2) .nat = false := by lem_rfl
example : localSlot Library.Word.sizeClass (0 : Fin 1) .bool = false := by lem_rfl

run_cmd do
  for n in [``reads, ``signature, ``selected, ``projection, ``Body.agrees_at] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole.SizeTests
