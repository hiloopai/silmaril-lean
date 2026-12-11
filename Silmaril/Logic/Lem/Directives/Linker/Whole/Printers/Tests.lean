module

import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Read
import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Thms
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Native headers, phantom types and constructor tokens at actual installation cuts -/

namespace Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Tests
open Core Elaboration Reconstruction CrossTarget.Scheduled
open scoped Shallow
set_option maxRecDepth 8192

example {t : Surface.Target} (p : Standard.Prepared t) {r : Rules}
    (inc : Component p.rules r p.types) (hooks : Hooks (some r) p.types)
    (B : Whole.Bundle (some r) p.types) : Whole.Bundle (some r) p.types :=
  B.union (.ofInstall (reader p inc hooks))

private def files := lem_files% [
  "machine_word.lem" =>
"type ty8
val native_size : forall 'a. nat
declare hol      target_rep function native_size = `dimindex` (`the_value` : `itself` 'a)
declare isabelle target_rep function native_size = `len_of` (`TYPE(_)` : `itself` 'a)",
  "basic_classes.lem" =>
"type ordering = LT | EQ | GT
declare hol target_rep type ordering = `ordering`
declare hol target_rep function LT = `LESS`
declare hol target_rep function EQ = `EQUAL`
declare hol target_rep function GT = `GREATER`",
  "assert_extra.lem" =>
"open import {hol} `stringTheory` `lemTheory`
open import {isabelle} `$LIB_DIR/Lem`
val failwith: forall 'a. string -> 'a
declare hol      target_rep function failwith = `failwith`
declare isabelle target_rep function failwith = `failwith`"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def linked (isa : Bool) := files.standard (target isa) (by cases isa <;> decide +kernel)
private def b (isa : Bool) := CrossTarget.Spine.standard (linked isa)
private def cuts (isa : Bool) := (sites (b isa).development.files).filter fun a =>
  a.decl.val matches .directive .. | .backendModules ..
private def read (isa : Bool) (a : Site (b isa).world) :=
  reader (linked isa).prepared (.refl _) (b isa).hooks 256 a.rules a.types a.install

private theorem occurrences (isa : Bool) :
    (cuts isa).length = if isa then 3 else 7 := by cases isa <;> lem_rfl

private def offer (isa : Bool) (a : Site (b isa).world) (d : Surface.Decl) (pub : Publication) :=
  candidate (linked isa).prepared a.scope pub a.rules (.refl _) (b isa).hooks 256 a.types d a.install.extension

private theorem offered (isa : Bool) : (cuts isa).all fun a => (offer isa a a.decl a.pub).isSome := by
  cases isa <;> decide +kernel

private theorem accepted (isa : Bool) (a : Site (b isa).world) (ha : a ∈ cuts isa) : (read isa a).isSome := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, here, _⟩ :=
    (b isa).development.install_site (Site.job_mem (List.mem_filter.mp ha).1)
  exact (reader_iff ..).mpr ⟨List.all_eq_true.mp (offered isa) a ha, by rw [here]; rfl⟩

private theorem installed (isa : Bool) (a : Site (b isa).world) (ha : a ∈ cuts isa) :
    ∃ x : Whole.Installation (contract (linked isa).prepared) a.install.extension a.scope a.decl a.pub,
      law (linked isa).prepared x :=
  ((read isa a).get (accepted isa a ha)).down

-- Keep the preceding world, source subject and actual transition.
-- Try a different target, type, module, constructor or phantom variable.
private def rejects (isa : Bool) (a : Site (b isa).world) :=
  let change (node : Surface.DeclNode) := (offer isa a {a.decl with val := node} a.pub).isNone
  (offer isa a a.decl {}).isNone &&
    match a.decl.val with
    | .backendModules act ts names => change (.backendModules act ts ("fictional" :: names))
    | .directive (.typeRep t id xs ty) =>
      change (.directive (.typeRep t id xs {ty with val := .backend "bool" []}))
    | .directive (.termRep t c id xs rhs) =>
      let rep := fun dst body => Surface.DeclNode.directive (.termRep dst c id xs body)
      change (rep (target (!isa)) rhs) &&
        match rhs with
        | .replacement ⟨l, .app op ⟨m, .typed v ⟨n, .backend name [arg]⟩⟩⟩ =>
          let ty := Surface.TypeNode.backend name [{arg with val := .var "b"}]
          change (rep t (.replacement ⟨l, .app op ⟨m, .typed v ⟨n, ty⟩⟩⟩))
        | .replacement ⟨l, .backend text⟩ =>
          if text == "failwith" then change (rep t (.replacement ⟨l, .lit (.bool true)⟩))
          else change (rep t (.replacement ⟨l, .backend (if text == "LESS" then "EQUAL" else "LESS")⟩))
        | _ => false
    | _ => false

private theorem controls (isa : Bool) : (cuts isa).all (rejects isa) := by
  cases isa <;> decide +kernel

-- The profile is a possible interpretation on both selections.
-- A mismatched size head or an omitted witness supplies no evidence.
private def sizeSite (isa : Bool) : Size :=
  ⟨if isa then "len_of" else "dimindex", if isa then "TYPE(_)" else "the_value",
   default, default, default, default, default⟩

private theorem size_use (isa : Bool) (P : Library.Word.Profile) (w : World) (ns : Namespace)
    (τ : Fin 1 → Ty 0) :
    let r := sizeSite isa
    let u := r.body (linked isa).prepared w ns
    ∃ h, u.value (ps := ["a"]) (Size.table P w.types) τ h (fun i => i.elim0) = P.width (environment w.types τ 0) := by
  have ok : (sizeSite isa).printed (target isa) := by cases isa <;> simp [Size.printed, target, sizeSite]
  exact ⟨Size.supplied _ _ P ok, Size.width _ _ _ P (Size.entries _ P τ ok).1⟩

private theorem missing (isa : Bool) (w : World) (ns : Namespace) (τ : Fin 1 → Ty 0) (K : Operations w.types)
    (hv : lookup K (target isa) τ (sizeSite isa).witness Size.index = none) :
    ¬ Supplied K (target isa) τ ((sizeSite isa).body (linked isa).prepared w ns).needs := by
  intro h
  exact Bool.noConfusion ((congrArg Option.isSome hv).symm.trans (h _ (.tail _ (.head _))))

private theorem wrong_selection (isa : Bool) (P : Library.Word.Profile) (D : TypeModel) (τ : Fin 1 → Ty 0) :
    lookup (Size.table P D) (target (!isa)) τ (sizeSite isa).head (.arr Size.index .nat) = none := by
  cases isa <;> rfl

-- Alpha-renamed formals keep the first word and convert the second.
private def shifts := lem_files% [
  "num.lem" => "type int32",
  "bitwiseCompatibility.lem" => "open import Num
val (lsl) : int32 -> int32 -> int32
declare isabelle target_rep function (lsl) x y = ``x `<<` (`unat` y)"]

private def shiftLink := shifts.standard .isabelle (by decide +kernel)
private def words := CrossTarget.Spine.standard shiftLink
private def printers := (sites words.development.files).filter (·.decl.val matches .directive ..)

private def matchShift {ss} (q : Standard.Linked .isabelle ss) (a : Site (CrossTarget.Spine.standard q).world)
    (d : Surface.Decl) :=
  (candidate q.prepared a.scope a.pub a.rules (.refl _) q.prepared.hooks 256 a.types d a.install.extension).isSome

attribute [local irreducible] shiftLink

private def checkShift (a : Site words.world) : Bool := Id.run do
  let .directive (.termRep t .function id [x,y] (.replacement e)) := a.decl.val | return false
  let some ⟨u,_⟩ := Unsigned.read e.val | return false
  let alter := fun dst v => matchShift shiftLink a {a.decl with
    val := .directive (.termRep dst .function id [x,y] (.replacement {e with val := v}))}
  return matchShift shiftLink a a.decl && !alter .hol u.rhs && !alter t ({u with x := u.y, y := u.x}).rhs &&
    !alter t ({u with text := ">>"}).rhs && !alter t (.backend "<<")

private theorem shifted : printers.map checkShift = [true] := by decide +kernel

run_elab do
  for n in [``reader, ``reader_iff, ``bijective, ``ordering_value, ``TypeRequest.inst, ``TypeRequest.after,
      ``Template.local_value, ``Template.app_value, ``source_value, ``Template.after, ``Template.call,
      ``Size.checked_printed, ``Size.entries, ``Size.supplied, ``Size.width, ``Size.implements, ``occurrences, ``installed, ``controls,
      ``size_use, ``missing, ``wrong_selection, ``Unsigned.spelling, ``Unsigned.table_eqs, ``Unsigned.value,
      ``Unsigned.implements, ``shifted] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Tests
