module

import Silmaril.Logic.Lem.Classes.Adapter.History.Thms
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Preceding registrations and lexical imports in Standard -/

namespace Silmaril.Logic.Lem.Classes.Adapter.History.Tests
open Elaboration

private def base := ("base.lem", "
class (C 'a)
  val {hol} h : 'a -> bool
  val {isabelle} i : 'a -> bool
end
val call : forall 'a. C 'a => 'a -> bool
let {hol} call = h
let {isabelle} call = i
")

private def yes := ("yes.lem", "
open import Base
instance (C bool) let i _x = true let h _x = true end
")

private def later := ("later.lem", "
import Base
module N = struct
  open Base
  instance (C bool) let h _x = false let i _x = true end
end
let secret = false
")

private def bridge := ("bridge.lem", "include import Base")

private def use := ("use.lem", "
import Bridge
module Reader = struct
  open Bridge
  let seen = call true
  assert answer : seen
end
")

private def direct := ("direct.lem", "
import Base
val observed : bool
let {hol} observed = Base.h true
let {isabelle} observed = Base.i true
assert answer : observed
")

private def result (t : Surface.Target) (fs : Sources) :=
  (Standard.linkSources t fs).toOption.map fun p =>
    let d := p.development
    let log := p.prepared.classes.readNotes (w := d.world) d.files.extension.rules_eq
    let warnings := (overrides log).map fun (k, r) => (k.dropLast, r.cls.path)
    (d.order.map (·.filename), d.claims.map Claim.run, warnings)

private def accepts (t : Surface.Target) (fs : Sources) (values : List Bool)
    (warn : List (Key × Key) := []) : Bool :=
  result t fs == some (fs.map Prod.fst, values, warn)

private def rejects (t : Surface.Target) (fs : Sources) :=
  (parseSources fs).isOk && (result t fs).isNone

-- The clients have no source access to Later. One uses a method
-- directly, the other uses a reexport of a constrained function.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  let warn := [(["Later", "N"], ["Base", "C"])]
  accepts t [base, later, direct] [t == .isabelle] &&
    accepts t [base, yes, later, direct] [t == .isabelle] warn &&
    accepts t [base, yes, direct, later] [true] warn &&
    rejects t [base, direct, later] &&
    accepts t [base, bridge, later, use] [t == .isabelle] &&
    accepts t [base, bridge, yes, later, use] [t == .isabelle] warn &&
    accepts t [base, bridge, later, yes, use] [true] [(["Yes"], ["Base", "C"])] &&
    accepts t [base, bridge, yes, use, later] [true] warn &&
    rejects t [base, bridge, use, later] &&
    rejects t [base, later, ("use.lem", "import Base let escaped = Later.secret")]

-- A blocked head pulls its prerequisites before any later provider,
-- even if that provider is already ready.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  result t [later, direct, base] == some ([base.1, later.1, direct.1], [t == .isabelle], []) &&
    rejects t [direct, later, base] && rejects t [base, use, later, bridge] &&
    result t [base, yes, use, later, bridge] ==
      some ([base.1, yes.1, bridge.1, use.1, later.1], [true], [(["Later", "N"], ["Base", "C"])])

-- Recheck the earlier expression in its original scope with the final
-- instance table. The installed body itself still uses Yes.
private def finalChoice (t : Surface.Target) : Option Bool := do
  let .ok p := Standard.linkSources t [base, bridge, yes, use, later] | none
  let d := p.development
  let log := p.prepared.classes.readNotes (w := d.world) d.files.extension.rules_eq
  d.files.jobs.findSome? fun j => do
    let .install s decl _ := j | none
    let (x, _) ← binding decl.val
    guard (s.key x.val == ["Use", "Reader", "seen"])
    let ⟨out, _⟩ ← (retranslate d.world (inventory log s.visible) s decl).toOption
    if h : out.1.lower = ⟨0, .bool⟩ then
      let body : Body d.world.frag ⟨0, .bool⟩ := h ▸ out.2
      return @Core.Term.value _ d.world.types _ _ d.world.runtime body Fin.elim0
    else none

#guard finalChoice .hol == some false && finalChoice .isabelle == some true

private def conditional := ("conditional.lem", "
open import Base
class (D 'a) val d : 'a -> bool end
default_instance forall 'a. D 'a => (C 'a)
  let i x = d x
  let h x = d x
end
")

private def provider := ("provider.lem", "
open import Conditional
instance (D bool) let d _x = false end
")

-- The default and its prerequisite can both live outside the imports.
-- A missing concrete prerequisite skips the default. A previous
-- selected default suppresses the ordinary override warning.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  accepts t [base, bridge, yes, conditional, use] [true] &&
    accepts t [base, bridge, yes, conditional, provider, use] [false] &&
    accepts t [base, bridge, conditional, provider, yes, use] [true] &&
    rejects t [base, bridge, conditional, use, provider]

private def hidden := ("hidden.lem", "
import Base
class (E 'a) val {coq} hidden : 'a -> bool end
instance (E bool) let hidden = Base.call end
")

-- Private field checking has the same cutoff as executable checking.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  accepts t [base, later, hidden] [] && rejects t [base, hidden, later]

end Silmaril.Logic.Lem.Classes.Adapter.History.Tests
