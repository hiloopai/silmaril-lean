module

import Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Thms
meta import Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Defs
meta import Silmaril.Logic.Lem.Directives.Linker.Carriers.Prepare

/-! # Rewriting the actual bodies of a typed client -/

namespace Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Tests
open Core Elaboration

private def base := ("base.lem", "
  type a
  declare hol target_rep type a = bool
  declare isabelle target_rep type a = nat
  type b
  declare hol target_rep type b = a
  declare isabelle target_rep type b = a
  val yes : a -> bool
  let yes x = true
  val no : b -> bool
  let no x = false
  val keep : forall 'x. 'x -> 'x
  let keep x = x")

private def client := ("client.lem", "open import Base
  val useYes : a -> bool
  let useYes x = yes (keep x)
  val useNo : b -> bool
  let useNo x = no (keep x)")

private def call {F} {D : TypeModel} {r : Table} (ok : Agrees r D) (M : @Model D F)
    {s : Scheme} (body : Body F s) (t : Surface.Target) : Option Bool := do
  let h : Context r (n := s.arity) Fin.elim0 Fin.elim0 := fun i => i.elim0
  let out := term r h body
  let .lam a (.app (.global g) (.app (.global idRef) (.var _))) := out.erase | none
  let expected : Ty s.arity := if t == .hol then .bool else .nat
  guard (a == expected && g.type == .arr expected .bool && idRef.type == .arr expected expected)
  let δ : TyEnv s.arity := fun _ => ⟨Bool, false⟩
  if eq : type r s.body = .arr expected .bool then
    let f := (eq ▸ out).value (model ok M) δ
    return f (@Ty.denote _ D δ expected).point
  else none

private def trial (t : Surface.Target) : Option (Bool × Bool) := Id.run do
  let .ok [f] := parseSources [base] | return none
  let .ok p := prepare t .unit f | return none
  let .ok x := linkFilesWith _ p.groups.types (p.adapter t).hooks [f] | return none
  let .ok data := parseSources [client] | return none
  let .ok b := linkAfter (p.adapter t).hooks x data | return none
  let invoke (name : String) : Option Bool := do
    let body ← b.world.bodyAt ["Client", name]
    call (linked p b) b.world.runtime (s := body.scheme) body.term t
  return do pure (← invoke "useYes", ← invoke "useNo")

#guard trial .hol == some (true, false)
#guard trial .isabelle == some (true, false)

-- An arbitrary interpreter of the same nominal head need not
-- agree with its selected Boolean mapping.
private def a : TypeCtor := ⟨["Base"], "a", 0, 0⟩

example (r : Table) (maps : r a Fin.elim0 = .bool) : ¬ Agrees r .unit := by
  intro h
  have eq : Bool = Unit := congrArg HOL.Pointed.carrier (maps ▸ h a Fin.elim0 Fin.elim0)
  exact Bool.noConfusion (@Subsingleton.elim Bool (eq.symm ▸ inferInstanceAs (Subsingleton Unit)) true false)

end Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Tests
