module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.Datatype.Nested.Link

/-! # A conservative linker extension for an independently allocated family -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Link
open Core Elaboration
variable {path : Key} {E : Source.Env} {d : Surface.TypeDef} {b : Declaration path E d}

/-- Compare all slots before transporting dependent vectors. -/
theorem dimensions_inj {L K : Layout} (e : dimensions L = dimensions K) : L = K :=
  Proofs.dimensions_inj e

instance : DecidableEq Layout := fun L K =>
  decidable_of_iff (dimensions L = dimensions K) ⟨dimensions_inj, congrArg dimensions⟩

deriving instance DecidableEq for Family

theorem exposes (w : World) (h : b.family.Realizes w.types) (fresh : ∀ c, (w.lookup (b.key c)).isNone)
    (all : ∀ c, resolve b (b.key c) = some c) :
    Exposes (w.install (primitives b w h fresh)).frame b := Proofs.exposes w h fresh all

theorem Exposes.after {v u : World} (ok : Exposes v.frame b) (e : Extension v u) :
    Exposes u.frame b := Proofs.after e ok

/-- Recheck the slots in the actual namespace. The preselected layout
by itself licenses neither a source declaration nor a spelling. -/
def form (S : Family) (ledger : Source.Env) (s : Scope) (d : Surface.TypeDef) :
    Check (Formed S ledger s d) := do
  let b ← check s.path (Adapter.environment ledger s.visible [d]) d
  if ok : b.val.family = S ∧ Adapter.availableTypes s [d] ∧ ∀ c, resolve b.val (b.val.key c) = some c then
    return ⟨b, ok⟩
  else reject d.name.span "inconsistent nested datatype layout or duplicate name"

/-- Hooks for one family. No additional expression or recursion rules. -/
def hooksFor {S : Family} {D : TypeModel} (h : S.Realizes D) (ledger : Source.Env) (r : Rules)
    (accept : Publication → Bool)
    (permit : ∀ w s decl p v, accept p → Installed S ledger s decl p v → r.declaration w s decl p v) :
    Hooks (some r) D where
  plan _ s decl := match decl.val with
    | .types [d] => some ((form S ledger s d).map fun b => publication b.val.val)
    | _ => none
  install w hr hd s decl p _ := match shape : decl.val with
    | .types [d] => some <| (form S ledger s d).bind fun b => do
      let .isTrue yes := (inferInstance : Decidable (accept p = true))
        | reject decl.span "different nested constructor names"
      if pub : p = publication b.val.val then
        if fresh : ∀ c, (w.lookup (b.val.val.key c)).isNone then
          let a : b.val.val.family.Realizes w.types := by rw [b.property.1, hd]; exact h
          let e := Extension.install w (primitives b.val.val w a fresh) (by simp [hr])
          return ⟨_, e, _, hr, permit _ _ _ _ _ yes
            ⟨d, shape, b, pub, exposes w a fresh b.property.2.2⟩⟩
        else reject decl.span "existing nested constructor"
      else reject decl.span "incorrect nested datatype publication"
    | _ => none

def hooks {S : Family} {D : TypeModel} (h : S.Realizes D) (ledger : Source.Env) (t : Surface.Target) :
    Hooks (some (rules S ledger t)) D :=
  hooksFor h ledger _ (fun _ => true) (fun _ _ _ _ _ _ ok => ok)

/-- Recover the installed operations at an actual module-qualified occurrence. -/
theorem declaredIn {S ledger t D inputs} (dev : DevelopmentWith (rules S ledger t) D inputs)
    (src : InSources inputs path (.types [d])) :
    ∃ s, s.path = path ∧ ∃ a : Formed S ledger s d,
      (publication a.val.val).valid s ∧ Exposes dev.world.frame a.val.val := Proofs.declaredIn dev src

end Silmaril.Logic.Lem.Datatype.Nested.Link
