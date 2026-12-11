module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Choice.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Choice
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas

/-! # Certify the original choice laws at arbitrary carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Choice
open Core Elaboration Literals Equations
open Standard.VerifiedTargets.Emitted.Comparison (match?)
variable {w : World} {L : LogicLib w} {Q : Full w} {k : Codec w} {e : Structural L Q}

/-- The pinned equality printers can inline the structural test. Open
only saved bodies with runtime agreement and recheck the expansion. -/
def method? (key : Key) {a : Scheme} (t : Body w.frag a) :
    Option (Standard.VerifiedTargets.Emitted.Comparison.Match key t) :=
  match? key t <|> do
    let _ := w.types
    let b := Directives.Inline.expand (Recursion.Ranked.savedRules w).templates t
    let checked ← match? (a := a) key b
    return ⟨checked.sym, checked.found, fun δ => (checked.agrees δ).trans
      (Directives.Inline.eval_rules w.runtime δ _ (Recursion.Ranked.saved_agrees w) t _)⟩

theorem equal (eq : Equal L Q e) (δ : TyEnv 1) (D : @Val 1 w.types δ (Ordered.Consumer.dict Var))
    (x y : (δ 0).carrier) : w.runtime _ eq.sym δ D x y = true ↔ x = y :=
  Proofs.equal L Q eq δ D x y

theorem set_equal (cmp : SetEqual L Q e) (δ : TyEnv 1) (z : Bool)
    (x y : @Val 1 w.types δ Pred) : w.runtime _ cmp.sym δ z x y = true ↔ x = y :=
  Proofs.set_equal L Q cmp δ z x y

theorem null_spec {key} {f : SetEqual L Q e} {g : Factory L Q f key} (h : Carriers w.types)
    (on : w.rules.isSome) (no : Null L Q k g) (δ : TyEnv 1) (z : Bool)
    (x : @Val 1 w.types δ Pred) : w.runtime _ no.sym δ z x = true ↔ h.elts δ Var x = ∅ :=
  Proofs.null_spec L Q k h on no δ z x

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
  (imports : Imports p b) (part : Component p.rules r p.types)
  {Q : Full b.world} {e : Structural (logic p b) Q} (c : Symbol b.world .choose) (hc : b.files.jobs.any (installs .choose))

include imports hc in
theorem sing_valid (eq : Equal (logic p b) Q e) :
    (sing (logic p b) Q (codec p b part) eq c).holds (Development.runtime b.world) :=
  Proofs.sing_valid _ _ _ p.carriers c (Schemas.Proofs.Literals.choose_slot imports hc) eq

include imports hc in
theorem member_valid {key} {f : SetEqual (logic p b) Q e} {g : Factory (logic p b) Q f key}
    (no : Null (logic p b) Q (codec p b part) g) (m : Symbol b.world .member)
    (hm : b.files.jobs.any (installs .member)) :
    (member (logic p b) Q (codec p b part) no c m).holds (Development.runtime b.world) :=
  Proofs.member_valid _ _ _ p.carriers c (Schemas.Proofs.Literals.choose_slot imports hc)
    (by rw [b.files.extension.rules_eq]; rfl) no m (Schemas.Proofs.membership imports hm)

/-- The factory key comes from the reference inside the saved null body.
Its name is only a suggestion. Check all uses and both fields. -/
def factoryKey? (w : World) : Option Key := do
  let a ← w.bodyAt ["Set","null"]
  (ToHOL.refs a.expansion.2).findSome? fun r => match w.observe r.scheme r.sym with
    | .definition key => some key
    | _ => none

inductive Site where
  | sing | member

def Site.key : Site → Key
  | .sing => ["Set_extra","choose_sing"]
  | .member => ["Set_extra","choose_in"]

def rule? (s : Site) : Option (Valid b.world) := do
  let L := logic p b
  let k := codec p b part
  let _ := b.world.types
  let c ← symbol? b.world .choose
  let Q ← full? b.world Basic.Op.structural.key
  let e ← match? Basic.Op.structural.key (Basic.structural L Q)
  if hc : b.files.jobs.any (installs .choose) then
    match s with
    | .sing =>
      let eq ← method? ["Basic_classes","#inline:="] (equalBody L Q e)
      return ⟨_, sing_valid b imports part c hc eq⟩
    | .member =>
      let m ← symbol? b.world .member
      let f ← method? ["Set","setEqual"] (setBody L Q e)
      let g ← match? (← factoryKey? b.world) (factory L Q f)
      let no ← match? ["Set","null"] (nullBody L Q k g)
      if hm : b.files.jobs.any (installs .member) then
        return ⟨_, member_valid b imports part c hc no m hm⟩
      else none
  else none

def prove? (s : Site) : Option (Certificate b s.key) :=
  certify? b s.key (fun _ => rule? b imports part s)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Choice
