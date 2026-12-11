module

public import Silmaril.Logic.Lem.CrossTarget.Agreement.Defs
public import Silmaril.Logic.Lem.Scheduling.Isolation.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Agreement

/-! # Agreement by checking the actual code of a chain of definitions -/

public section
namespace Silmaril.Logic.Lem.CrossTarget
open Core Elaboration Elaboration.Scheduling.Isolation

variable {u l r : World} {ss : Sources} {manual : Bool} {k : Key}

/-- Annotation-free resolution, including local binders, sees the same
implicit tree in either frozen namespace at any fixed world. -/
theorem resolved_iff {a b ls src tree} (scope : sameScope a b) :
    Resolved u a ls src tree ↔ Resolved u b ls src tree :=
  Proofs.resolved_iff scope

/-- The two designated runtimes implement the same data and list operations. -/
theorem AgreesOn.initial (hl : l.rules.isSome) (hr : r.rules.isSome) (types : l.types = r.types) :
    AgreesOn World.initial l r :=
  Proofs.agrees_initial hl hr types

/-- Each step checks both installed bodies against one resolved tree. The
two selections need not have the same jobs, scopes or symbol allocations. -/
theorem AgreesOn.extend {base js} (agree : AgreesOn base l r) (hl : l.rules.isSome) (hr : r.rules.isSome)
    (chain : Scheduling.Isolation.Shared base js l r u) : AgreesOn u l r :=
  Proofs.agrees_chain hl hr agree chain

theorem Linked.agreement (d : Linked ss manual) (types : (world d.hol).types = (world d.isa).types)
    (chain : Scheduling.Isolation.Shared World.initial (jobs d.hol) (world d.hol) (world d.isa) u) :
    AgreesOn u (world d.hol) (world d.isa) := by
  have hl : (world d.hol).rules.isSome := by rw [d.hol.development.files.extension.rules_eq]; rfl
  have hr : (world d.isa).rules.isSome := by rw [d.isa.development.files.extension.rules_eq]; rfl
  exact (AgreesOn.initial hl hr types).extend hl hr chain

/-- The designated values agree as complete polymorphic functions. Their
types are indexed by the two developments' carrier interpretations. -/
theorem AgreesOn.value {t t' reg reg' w w' fs gs} {a : Build t reg w fs} {b : Build t' reg' w' gs}
    (agree : AgreesOn u a.world b.world) {p q s} (x : Shallow.Value a p s) (y : Shallow.Value b q s)
    (keys : x.key = y.key) {sym : u.frag.Const s} (found : u.lookup x.key = some ⟨s, sym⟩) :
    HEq x.apply y.apply :=
  Proofs.agrees_value agree x y keys found

/-- A sufficient comparison even for different claim texts. Check the
right term against the left claim's rigid tree in its frozen namespace. -/
theorem AgreesOn.run (agree : AgreesOn u l r) (x : Claim l) (y : Claim r)
    (det : Determined u x.job) (p : Ordinary x)
    (q : Resolved r x.scope [] x.source.val (Inference.forget y.term.erase)) : x.run = y.run :=
  Proofs.agrees_run agree x y det p q

/-- For the same located source claim, each ordinary lowering can be
checked in its own namespace. The joint check supplies scope agreement. -/
theorem Linked.claim_agrees (d : Linked ss manual) (agree : AgreesOn u (world d.hol) (world d.isa))
    (x : Shallow.NamedClaim d.hol.development k) (y : Shallow.NamedClaim d.isa.development k)
    (src : x.claim.source = y.claim.source) (det : Determined u x.claim.job)
    (p : Ordinary x.claim) (q : Ordinary y.claim) : x.claim.run = y.claim.run :=
  Proofs.claim_agrees d agree x y src det p q

end Silmaril.Logic.Lem.CrossTarget
