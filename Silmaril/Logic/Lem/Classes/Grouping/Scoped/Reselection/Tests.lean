module

import all Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection.Check
import all Silmaril.Logic.Lem.CrossTarget.Coherence.Check
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # A hidden prerequisite activates an earlier default below a tuple instance -/

namespace Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection.Tests
open Core
open scoped Shallow
set_option maxRecDepth 65536

private def files := lem_files% [
  "base.lem" => "class (Gate 'a) val gate : 'a -> bool end
class (Flag 'a) val flag : 'a -> bool end
instance (Flag bool) let flag x = true end
default_instance forall 'a. Gate 'a => (Flag 'a) let flag x = gate x end
class (Echo 'a) val echo : 'a -> bool end
instance (Echo bool) let echo x = true end
class (Tag 'a) val tag : 'a -> bool end
instance forall 'a 'b. Flag 'a => (Tag ('a * 'b)) let tag = fun (x,y) -> flag x end
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end",
  "client.lem" => "open import Base
val ask : forall 'a. Flag 'a => 'a -> bool
let ask x = flag x
let same = let b = true in echo b
let three = let x = (true,false,true) in tag x
let two = let x = (true,(false,true)) in tag x",
  "provider.lem" => "open import Base
instance (Gate bool) let gate x = false end
instance (Echo bool) let echo x = x end
let secret = true"]

private def d (isa : Bool) :=
  CrossTarget.Spine.standard (files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl))

private def get (isa flat : Bool) : Installed (d isa) ["Client", if flat then "three" else "two"] ⟨[], .bool⟩ [] :=
  (installed? (d isa) ["Client", if flat then "three" else "two"] ⟨[], .bool⟩ [] 32).get
    (by cases isa <;> cases flat <;> lem_rfl)

private def result (isa flat : Bool) (depth := 16) :=
  (check? (get isa flat) depth).map (fun dec => @decide _ dec)

private theorem decisions (isa flat : Bool) : result isa flat = some flat := by
  cases isa <;> cases flat <;> lem_rfl

private theorem no_guess (isa : Bool) : result isa false 2 = none := by cases isa <;> lem_rfl

private theorem retained (isa flat : Bool) : Preserved (get isa flat) ↔ flat :=
  verdict (decisions isa flat)

private theorem hidden (isa : Bool) :
    let a := (get isa false).source.origin.site
    (a.scope.visible.modules.lookup "Provider").isNone ∧
      (a.updated.lookup ["Provider", "secret"]).isNone ∧ a.addedKeys.map List.dropLast = [["Provider"], ["Provider"]] := by
  cases isa <;> exact ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

private def suppliers {F : Fragment} {n : Nat} {g : Goal n} : Evidence F g → List (String × Nat × Bool)
  | .need p => [("local " ++ p.cls.path.getLastD "", p.param.val, false)]
  | .use r _ _ xs =>
    (r.profile.cls.path.getLastD "", r.profile.spec.plain.arity, r.profile.isDefault) ::
      (List.ofFn fun i => suppliers (xs i)).flatten

open Lem.Reconstruction.Expression in
private def inspect {t ss} {d : CrossTarget.Spine t ss} (a : CrossTarget.Scheduled.Site d.world) (ys : Final d)
    {ps ls : List String} {Γ : Ctx ps.length ls.length} {e b} :
    Tree a.before.lookup a.scope.visible ps (Form a.before a.prior.context a.scope.visible ps) ls Γ e b →
    Option (List (String × Nat × Bool) × List (String × Nat × Bool))
  | .letIn _ _ body | .lam _ _ body => inspect a ys body
  | .form (.call c, _) _ => do
    if h : 0 < c.ref.symbol.needs.length then
      let fresh ← fresh? a ys c ⟨0,h⟩
      return (suppliers (c.ref.dicts.tree ⟨0,h⟩), suppliers fresh.val)
    else none
  | _ => none

private def trace {isa key sig needs} (v : Installed (d isa) key sig needs) := do
  inspect v.source.origin.site (← Adapter.load _ (d isa).finalInventory.context.factories) v.body.result.tree

private theorem trees (isa : Bool) :
    trace (get isa true) = some ([("Tag",3,false)], [("Tag",3,false)]) ∧
      trace (get isa false) = some ([("Tag",2,false),("Flag",0,false)], [("Tag",2,false),("Flag",1,true),("Gate",0,false)]) := by
  cases isa <;> exact ⟨by lem_rfl, by lem_rfl⟩

private def updated {isa key} (v : Installed (d isa) key ⟨[], .bool⟩ []) : Option Bool := do
  let u := v.source
  let r ← u.job.update.toOption
  let term : Elaboration.Body (d isa).world.frag ⟨0, .bool⟩ :=
    cast (congrArg (fun q : Qualified => Elaboration.Body (d isa).world.frag q.lower) u.scheme) r.term
  return @Core.Term.value _ (d isa).world.types _ _ (d isa).world.runtime term Fin.elim0

private theorem answers (isa flat : Bool) :
    (get isa flat).source.value.apply Fin.elim0 = true ∧ updated (get isa flat) = some flat := by
  cases isa <;> cases flat <;> exact ⟨by lem_rfl, by lem_rfl⟩

private theorem three (isa : Bool) (x : Bool) :
    let N := (d isa).world.runtimeAt (d isa).development.files.extension.types_eq
    Denotes (get isa true) N Fin.elim0 (fun i => i.elim0) x ↔ x = true :=
  (((retained isa true).mpr rfl).denotes_iff Fin.elim0 (fun i => i.elim0) x).trans
    (by rw [(answers isa true).1]; rfl)

private def same (isa : Bool) :=
  (installed? (d isa) ["Client", "same"] ⟨[], .bool⟩ [] 32).get (by cases isa <;> lem_rfl)

/-- The profiles and the result of this call agree. The symbols differ. -/
private theorem overlap (isa : Bool) :
    (check? (same isa)).map (fun dec => @decide _ dec) = some false ∧
      (same isa).source.value.apply Fin.elim0 = true ∧ updated (same isa) = some true := by
  cases isa <;> exact ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

private def flag : Class := ⟨["Base", "Flag"], [("flag", .arr (.param 0) .bool)], false⟩

private def ask (isa : Bool) :=
  (installed? (d isa) ["Client", "ask"] ⟨["a"], .arr (.param 0) .bool⟩ [⟨flag, 0⟩] 32).get
    (by cases isa <;> lem_rfl)

/-- The caller supplies a bare parameter even with a conditional default. -/
private theorem parameter (isa : Bool) :
    (check? (ask isa) 0).map (fun dec => @decide _ dec) = some true ∧
      trace (ask isa) = some ([("local Flag",0,false)], [("local Flag",0,false)]) := by
  cases isa <;> exact ⟨by lem_rfl, by lem_rfl⟩

private theorem distinct (isa : Bool) : ¬ Preserved (same isa) :=
  fun h => Bool.noConfusion ((verdict (overlap isa).1).mp h)

private def coherent? (isa : Bool) :
    let u := (same isa).source.job
    Option {r : u.Updated // CrossTarget.Coherence.Stable u r} := do
  let u := (same isa).source.job
  let r ← u.update.toOption
  let ⟨ok⟩ ← CrossTarget.Coherence.check? u r
  return ⟨r, ok⟩

private theorem coherent (isa : Bool) :
    let u := (same isa).source.job
    ¬ Preserved (same isa) ∧ ∃ r : u.Updated, CrossTarget.Coherence.Stable u r :=
  let r := (coherent? isa).get (by cases isa <;> lem_rfl)
  ⟨distinct isa, r.val, r.property⟩

private theorem supplied (isa : Bool) : Preserved (ask isa) :=
  (verdict (parameter isa).1).mpr rfl

run_elab do
  for name in [``Choice.map, ``CrossTarget.Scheduled.Site.grouped_iff, ``retained_iff, ``Retained.supplies,
      ``Preserved.reading, ``Preserved.denotes_iff, ``Preserved.admitted_iff, ``check?, ``verdict, ``no_guess,
      ``retained, ``hidden, ``trees, ``answers, ``three, ``overlap, ``distinct, ``coherent, ``supplied] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {name}"

end Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection.Tests
