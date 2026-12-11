module

import all Silmaril.Logic.Lem.Library.Word.Installation.Thms
import Silmaril.Logic.Lem.Reconstruction.Whole.Union
meta import Silmaril.Logic.Lem.Library.Word.Installation.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Word identities, issued definitions and original carrier declarations -/

namespace Silmaril.Logic.Lem.Library.Word.Installation.Tests
open Core Elaboration CrossTarget.Scheduled
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

private def files := lem_files% ["machine_word.lem" => "
type mword 'a
type itself 'a
type ty8
val msb : forall 'a. mword 'a -> bool
val lsb : forall 'a. mword 'a -> bool"]

private def project (isa : Bool) :=
  files.standard (if isa then .isabelle else .hol) (by cases isa <;> decide +kernel)

open Reconstruction Reconstruction.Whole in
private theorem accepted (isa : Bool) :
    let d := project isa
    let A := Alignment.ordinary.union (law d.prepared (Component.refl d.prepared.rules))
    ∃ x : BatchTree _ d.prepared.rules.target d.source.inputs (eraseBuild d.development), x.Matches A :=
  let p := (project isa).prepared
  let R := (Reader.ordinary (some p.rules)).atTypes p.types
  (R.union (reader p (Component.refl p.rules))).covers _ rfl rfl (by cases isa <;> lem_rfl)

private abbrev prof := fixed 8 (by decide)
private abbrev pol := Word.rules .isabelle prof .unit
private abbrev w := World.start pol (prof.types .unit)
private def slot (e : Symbol) : Body w.frag e.scheme :=
  letI := prof.types .unit
  let i := includeThrough (w.includes (r := pol) rfl rfl) (Basis.onSelf (model .isabelle prof .unit))
  e.body.map i.hom
private def added (k : Key) (e : Symbol) := Extension.add w k e.scheme (slot e) rfl
private def matches? (k : Key) (e : Symbol) :=
  (Numbers.Installation.defines? Symbol.msb.key (slot .msb) (added k e)).isSome

-- Same scheme, different operation. Also vary just the key, or the scheme.
example : matches? Symbol.msb.key .msb := by decide +kernel
example : !matches? Symbol.msb.key .lsb := by decide +kernel
example : !matches? Symbol.lsb.key .msb := by decide +kernel
example : !matches? Symbol.msb.key .length := by decide +kernel

private def sized := lem_files% ["machine_word.lem" => "
type mword 'a
type ty8
class (Size 'a) val size : nat end
val zeroExtend : forall 'a 'b. Size 'b => mword 'a -> mword 'b"]

private def sizedOK (t : Surface.Target) : Bool :=
  match Standard.linkFiles t sized.val with
  | .error _ => false
  | .ok ⟨plan, b⟩ =>
    (sites b.files).any fun z =>
      (binding? plan (Component.refl _) (z.through.rules_eq.symm.trans b.files.extension.rules_eq)
        (z.through.types_eq.symm.trans b.files.extension.types_eq) z.scope z.decl z.pub z.install.extension).any
        (·.op == .sized .zeroExtend)

example : sizedOK .hol && sizedOK .isabelle := by lem_rfl

run_elab do
  for name in [``symbolEq_iff, ``checkSize, ``Carrier.realized, ``Binding.saved, ``Binding.recorded,
      ``assignment, ``valid, ``reader, ``linked, ``accepted] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Library.Word.Installation.Tests
