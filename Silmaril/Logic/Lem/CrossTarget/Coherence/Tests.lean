module

import all Silmaril.Logic.Lem.CrossTarget.Coherence.Thms
meta import Silmaril.Logic.Lem.CrossTarget.Coherence.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # A later, unimported supplier changes only some method observations -/

namespace Silmaril.Logic.Lem.CrossTarget.Coherence.Tests
open Core Elaboration Scheduled
open scoped Shallow
set_option maxRecDepth 65536

private def files := lem_files% [
  "base.lem" => "class (Flag 'a)
  val keep : 'a -> bool
  val change : 'a -> bool
end
instance (Flag bool)
  let keep x = x
  let change x = false
end
class (Both 'a) val both : 'a -> bool val extra : 'a -> bool end
instance forall 'a 'b. Flag 'a, Flag 'b => (Both ('a * 'b))
  let both = fun (x, y) -> keep x
  let extra x = false
end
",
  "client.lem" => "open import Base
let pass b = keep (if b then true else false)
let fail = change true
val swap : forall 'a 'b. Flag 'a, Flag 'b => ('a * 'b) -> bool
let swap p = both p
",
  "right.lem" => "open import Base
instance (Flag bool)
  let keep x = x
  let change x = true
end
instance forall 'a 'b. Flag 'b, Flag 'a => (Both ('a * 'b))
  let both = fun (x, y) -> keep x
  let extra x = true
end
"]

/-- The differential test takes its original inputs from this very parse. -/
public def inputs : List (String × String) := (fun {ss} (_ : Shallow.Parsed ss) => ss) files

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def linked (isa : Bool) := files.standard (target isa) (by cases isa <;> lem_rfl)
private def d (isa : Bool) := Spine.standard (linked isa)

private abbrev Trial (isa : Bool) (name : String) :=
  (a : Origin (d isa) ["Client", name]) × (o : Original a) × o.Updated

private def trial? (isa : Bool) (name : String) : Option (Trial isa name) := do
  let a ← origin? (d isa) ["Client", name]
  let .ok o := a.check | none
  let .ok r := o.update | none
  return ⟨a, o, r⟩

private def good (isa swap : Bool) : Trial isa (if swap then "swap" else "pass") :=
  (trial? isa (if swap then "swap" else "pass")).get (by cases isa <;> cases swap <;> lem_rfl)

private def bad (isa : Bool) : Trial isa "fail" :=
  (trial? isa "fail").get (by cases isa <;> lem_rfl)

private def suppliers {isa name} (t : Trial isa name) : List (Key × List Nat) × List (Key × List Nat) :=
  let w := (d isa).world
  let keys (b : Body w.frag t.1.q.lower) := (ToHOL.refs b).filterMap fun r => do
    let .definition k := w.observe _ r.sym | none
    let p ← (d isa).finalInventory.context.factories.lookup k
    return (k.dropLast, p.spec.needs.map (·.param.val))
  (keys t.2.1.transported, keys t.2.2.term)

private theorem orders (isa : Bool) :
    suppliers (good isa true) = ([(["Base"], [0, 1])], [(["Right"], [1, 0])]) := by cases isa <;> lem_rfl

private theorem hidden (isa : Bool) :
    let a := (good isa false).1
    (a.site.scope.visible.modules.lookup "Right").isNone ∧
      suppliers (good isa false) = ([(["Base"], [])], [(["Right"], [])]) ∧
      suppliers (bad isa) = suppliers (good isa false) := by
  cases isa <;> exact ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

private theorem agrees (isa swap : Bool) :
    let t := good isa swap
    (t.2.1.compare? t.2.2 2).isNone ∧ (check? t.2.1 t.2.2).isSome := by
  cases isa <;> cases swap <;> exact ⟨by lem_rfl, by lem_rfl⟩

private theorem confirmed (isa swap : Bool) :
    let t := good isa swap
    Stable t.2.1 t.2.2 :=
  ((check? _ _).get (agrees isa swap).2).down

/-- The very same installed value satisfies the source judgments at
the original and final tables, in the saved lexical scope. -/
private theorem source_agrees (isa swap : Bool) :
    let t := good isa swap
    let a := t.1
    let v := (d isa).world.runtimeAt a.site.through.types_eq _ a.final
    t.2.1.source.Meaning a.site.before a.site.rules t.2.1.body.mixed v ∧
      t.2.1.source.Meaning a.site.updated a.site.rules t.2.2.mixed v :=
  ⟨(good isa swap).2.1.denotes, Stable.meaning _ _ (confirmed isa swap)⟩

private def bit (w : World) (s : Scheme) (f : (δ : TyEnv s.arity) → @Val _ w.types δ s.body) : Option Bool :=
  if eq : s = ⟨0, .bool⟩ then by subst s; exact some (f Fin.elim0) else none

private theorem counterexample (isa : Bool) :
    let t := bad isa
    let w := (d isa).world
    bit w _ (w.runtime _ t.1.final) = some false ∧
      bit w _ (@Term.value _ w.types _ _ w.runtime t.2.2.term) = some true := by
  cases isa <;> exact ⟨by lem_rfl, by lem_rfl⟩

private theorem changes_meaning (isa : Bool) : ¬ Stable (bad isa).2.1 (bad isa).2.2 := by
  intro eq
  have h := congrArg (bit (d isa).world (bad isa).1.q.lower) eq
  rw [(counterexample isa).1, (counterexample isa).2] at h; cases h

private def flag : Classes.Class :=
  ⟨["Base", "Flag"], [("keep", .arr (.param 0) .bool), ("change", .arr (.param 0) .bool)], false⟩

private def method {F n} (i : Fin 2) : Ref (Classes.source F) n :=
  ⟨_, Classes.Symbol.method flag i, fun _ => .bool⟩

/-- Same class and carrier, but only the first method agrees. Insufficient
search depth gives no certificate even for the agreeing method. -/
private theorem field (isa : Bool) :
    let a := (good isa false).1
    (atSite? a (method 0)).isSome ∧ (atSite? a (method 1)).isNone ∧ (atSite? a (method 0) 0).isNone := by
  cases isa <;> exact ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

private theorem noLocals (isa : Bool) :
    let q := (bad isa).1.q
    q.plain.arity = 0 ∧ q.needs.length = 0 := by cases isa <;> exact ⟨by lem_rfl, by lem_rfl⟩

private def probe (isa : Bool) (depth : Nat) :=
  separates? (bad isa).1 (method 1)
    (fun j => (j.cast (noLocals isa).1).elim0)
    (fun j => (j.cast (noLocals isa).2).elim0)
    (fun f => f true) depth

private theorem observed (isa : Bool) : (probe isa 1).isSome ∧ (probe isa 0).isNone := by
  cases isa <;> exact ⟨by lem_rfl, by lem_rfl⟩

/-- Even reinterpreting the same typed reference changes its meaning. -/
private theorem incompatible (isa : Bool) : ¬ AtSite (bad isa).1 (method 1) :=
  ((probe isa 1).get (observed isa).1).down

private def both : Classes.Class :=
  ⟨["Base", "Both"], [("both", .arr (.param 0) .bool), ("extra", .arr (.param 0) .bool)], false⟩

private def nested {F n} : Ref (Classes.source F) n :=
  ⟨_, Classes.Symbol.method both (0 : Fin 2), fun _ => .prod .bool .bool⟩

private def key {F n} : Keys (nested (F := F) (n := n)) :=
  fun _ => ⟨.prod .bool .bool, rfl, rfl⟩

/-- Specialize to two Booleans. Both prerequisite dictionaries now
change too, including an unused method in the observed child. -/
private theorem indexed (isa : Bool) : (atKey? (good isa true).1 nested key 8 3).isSome := by
  cases isa <;> lem_rfl

run_elab do
  for name in [``contexts_iff, ``method_iff, ``transport, ``reselect, ``atSite?, ``atKey?, ``onUses, ``check?,
      ``Stable.meaning, ``unstable, ``orders, ``hidden, ``confirmed, ``source_agrees, ``changes_meaning, ``field,
      ``separates?, ``incompatible, ``indexed] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {name}"

end Silmaril.Logic.Lem.CrossTarget.Coherence.Tests
