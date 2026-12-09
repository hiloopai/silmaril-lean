module

public import Silmaril.Process.Mt.Refine.Defs
public import Silmaril.Prelude.UB.Defs

/-!
# Explicit undefined behaviour for multithreaded process models

The process model `MtStep U M P base` (`Mt/Defs`) has one way for a thread to go wrong: its next
action is `UOut.stop`, which the fault predicate `MtFault` reports. `stop` covers several
different situations: an architectural fault (a data access that is not permitted, `#DE`,
`ud2`), a library contract that says "fault", **and** a state the model has no semantics for
(bytes no decoder of the ISA reads). The last is a limitation of the model, not a claim that the
hardware faults or that the program has undefined behaviour. This file separates it.

## Two kinds of transition system

* `FSys α`: an **ordinary** system: a step relation and a fault predicate. A state with neither a
  step nor a fault is *stuck* (blocked).
* `USys α`: an **explicit-UB** system: an ordinary system plus a separate predicate `ub`. `ub`
  is a **terminal diagnostic**: it adds no step, and it is neither a fault nor an exit. A state
  can satisfy `ub` and still have steps (in a multithreaded process another thread may run);
  every UB-excluding property below rejects the state anyway.

Three ways to read an explicit system as an ordinary one, kept apart:

* `FSys.toU`: the **embedding** of an ordinary system, with `ub := False`. It invents no UB.
* `USys.erase`: **UB as a fault**: `fault ∨ ub`. This is what the existing models do with `stop`,
  so the existing process model is the erasure of the explicit one (`Mt/Ub/Thms`:
  `mtUSys_erase`). It forgets which faults were UB, so it is not invertible.
* `USys.chaos`: **UB as unconstrained behaviour**, a *separate interpretation*: from a UB state
  every state is a successor; faults are the explicit system's faults only. It is not used by any
  UB-excluding WP, and `Mt/Ub/Thms` shows (`chaos_lwp_not_ub_free`) that its liberal WP can hold
  at a UB state: a chaos reading cannot be used to prove UB freedom.

## Morphisms and orientation

`FSys.Hom S T` is the arrow of `Mt/Refine` at the level of transition systems: a relation `R`
under which every `S` step is matched by zero or more `T` steps (a stuttering forward
simulation), and every `S` fault is a `T` fault. `USys.Hom S T` adds: every `S` UB is a `T` UB.
Arrows point from the strict model to the permissive one; safety and UB freedom **pull back**
along them. They do not reflect faults or UB (`T` may fault or have UB where `S` does not). A
UB of `S` must map to a UB of `T`, not to a fault: UB is not identified with faults in the
category (`USys.erase` is the functor that does identify them).

## Weakest preconditions

`Q` is a target: a run stops when it reaches `Q` (as `SMust` and `RelIsa.Must` do). Demonic:
every allowed successor counts.

* `USys.Pre S Q X a`: one unfolding: `a` is not UB, and either `Q a`, or `a` does not fault,
  **has a successor**, and every successor satisfies `X`.
* `USys.Twp S Q`: **total, UB-excluding**: the least fixpoint of `Pre`. Every run reaches `Q`,
  never faults, never has UB, and never gets stuck before `Q`. A stuck state does not satisfy it
  unless `Q` holds there.
* `USys.Lwp S Q`: **liberal (partial), UB-excluding**: the greatest fixpoint of `Pre` (an
  invariant). The same, except that a run may diverge.
* `FSys.Twp`, `FSys.Lwp`: the ordinary WPs, the same without the UB conjunct.
* `USys.Safe S a`: every reachable state is neither a fault nor UB (stuckness allowed).

The existing `SMust` lets a stuck state satisfy it vacuously; `FSys.Twp` does not
(`Mt/Ub/Thms`: `smust_stuck`, `not_twp_stuck`; `twp_smust` and `smust_twp` relate the two, with
the progress side condition made explicit).

## Multithreaded processes

* `UbReason`: why a state is UB. `unsupported`: the model has no semantics for it (on x86: no
  decoder of the ISA reads the bytes at `rip`); this says nothing about the hardware.
  `contract`: a trusted specification declares the case undefined.
* `UIsaU γ`: a user ISA with an explicit UB predicate `ub t s m g ρ`, next to its ordinary step
  relation (which keeps `stop` for genuine faults).
* `UIsa.toU`: the embedding (`ub := False`); `UIsaU.erase`: UB as `stop` (the ordinary ISA).
* `MtUB U M C`: in a live process, some running thread is in a UB state.
* `mtSys U M P base : FSys`, `mtUSys U M P base : USys`: the process as transition systems.
* `UIsaU.Hom`: an ISA arrow (`UIsa.Hom`) that maps UB to UB with the same reason.

## Relation to existing definitions

* `SMust` (`Mt/Defs`) and `RelIsa.Must` (`Machine/X86/RelIsa`): demonic reachability, inductive,
  forbidding faults (`RelIsa`: `stop`). Both accept a stuck state vacuously; `FSys.Twp` is `SMust`
  plus progress (`twp_smust`, `smust_twp`). `RelIsa.Res.stop` conflates UB, faults, unmodelled
  instructions and stuckness, as `UOut.stop` does; `erase` is the map from this file's
  distinction back to that one.
* `Compiler.CompilesTo.Source` (not imported: the `Process` region does not depend on
  `Compiler`): a source with `wrong` states, `Source.Safe s` = no reachable `wrong` and every run
  finite. With `fault := False` and `ub := wrong` that is `USys.Safe` plus termination; its
  segment statements assume it because "a source that can go wrong permits any target
  behaviour", which is the `chaos` reading here, kept out of the WPs.
* The comparison with `Silmaril.UB` (the result tag of `Prelude/UB`): `UOutU.toUB` reads an
explicit outcome as `UB (UOut σ γ)`, forgetting the reason; `IsUB` of it is exactly `isUB`
(`Mt/Ub/Thms`: `UOutU.isUB_toUB`).
-/

@[expose] public section

namespace Silmaril.Process.Mt

/-! ## Transition systems with faults, and with explicit UB -/

/-- **An ordinary transition system**: steps and faults. -/
structure FSys (α : Type) where
  step : α → α → Prop
  fault : α → Prop

/-- **An explicit-UB transition system**: an ordinary system and a separate UB predicate. -/
structure USys (α : Type) extends FSys α where
  ub : α → Prop

section
variable {α β : Type}

/-- **The embedding**: an ordinary system with no UB. -/
def FSys.toU (S : FSys α) : USys α := ⟨S, fun _ => False⟩

/-- **UB read as a fault.** -/
def USys.erase (S : USys α) : FSys α := ⟨S.step, fun a => S.fault a ∨ S.ub a⟩

/-- **UB read as unconstrained behaviour** (a separate interpretation): a UB state may step to
any state. Faults are the explicit system's. -/
def USys.chaos (S : USys α) : FSys α := ⟨fun a b => S.step a b ∨ S.ub a, S.fault⟩

/-- Reachability. -/
abbrev FSys.Reach (S : FSys α) : α → α → Prop := Relation.ReflTransGen S.step

/-- `a` has a successor. -/
def FSys.Prog (S : FSys α) (a : α) : Prop := ∃ b, S.step a b

/-- **An arrow of ordinary systems** (strict `S` to permissive `T`): a stuttering forward
simulation that maps faults to faults. -/
structure FSys.Hom (S : FSys α) (T : FSys β) where
  R : α → β → Prop
  step : ∀ {a b a'}, R a b → S.step a a' → ∃ b', Relation.ReflTransGen T.step b b' ∧ R a' b'
  fault : ∀ {a b}, R a b → S.fault a → T.fault b

/-- **An arrow of explicit-UB systems**: an arrow of the ordinary parts that maps UB to UB. -/
structure USys.Hom (S : USys α) (T : USys β) extends FSys.Hom S.toFSys T.toFSys where
  ub : ∀ {a b}, R a b → S.ub a → T.ub b

/-- The identity arrow. -/
def FSys.Hom.id (S : FSys α) : FSys.Hom S S where
  R := Eq
  step {_ _ a'} h hs := ⟨a', .single (h ▸ hs), rfl⟩
  fault h hf := h ▸ hf

/-- The identity arrow. -/
def USys.Hom.id (S : USys α) : USys.Hom S S :=
  { FSys.Hom.id S.toFSys with ub := fun h hu => h ▸ hu }

/-- An arrow of ordinary systems between embedded systems. -/
def FSys.Hom.toU {S : FSys α} {T : FSys β} (h : FSys.Hom S T) : USys.Hom S.toU T.toU :=
  { h with ub := fun _ hu => hu.elim }

/-- An arrow of explicit systems is an arrow of their erasures. -/
def USys.Hom.erase {S : USys α} {T : USys β} (h : USys.Hom S T) : FSys.Hom S.erase T.erase where
  R := h.R
  step := h.step
  fault r hf := hf.elim (fun f => .inl (h.fault r f)) (fun u => .inr (h.ub r u))

/-- An ordinary model: a state type and an ordinary system (an object of the category of
ordinary models, `Mt/Ub/Thms`). -/
structure FModel where
  carrier : Type
  sys : FSys carrier

/-- An explicit-UB model. -/
structure UModel where
  carrier : Type
  sys : USys carrier

/-! ## Weakest preconditions -/

/-- **One unfolding of the UB-excluding WP**: not UB, and either the target, or no fault, a
successor, and every successor in `X`. -/
def USys.Pre (S : USys α) (Q X : α → Prop) (a : α) : Prop :=
  ¬ S.ub a ∧ (Q a ∨ (¬ S.fault a ∧ S.Prog a ∧ ∀ b, S.step a b → X b))

/-- **The total, UB-excluding WP** (least fixpoint of `Pre`). -/
inductive USys.Twp (S : USys α) (Q : α → Prop) : α → Prop
  | done {a : α} : ¬ S.ub a → Q a → USys.Twp S Q a
  | step {a : α} : ¬ S.ub a → ¬ S.fault a → S.Prog a → (∀ b, S.step a b → USys.Twp S Q b) →
      USys.Twp S Q a

/-- **The liberal (partial), UB-excluding WP** (greatest fixpoint of `Pre`): some invariant
holds at `a` and is closed under `Pre`. Runs may diverge. -/
def USys.Lwp (S : USys α) (Q : α → Prop) (a : α) : Prop :=
  ∃ I : α → Prop, I a ∧ ∀ b, I b → S.Pre Q I b

/-- One unfolding of the ordinary WP. -/
def FSys.Pre (S : FSys α) (Q X : α → Prop) (a : α) : Prop :=
  Q a ∨ (¬ S.fault a ∧ S.Prog a ∧ ∀ b, S.step a b → X b)

/-- **The total ordinary WP.** -/
inductive FSys.Twp (S : FSys α) (Q : α → Prop) : α → Prop
  | done {a : α} : Q a → FSys.Twp S Q a
  | step {a : α} : ¬ S.fault a → S.Prog a → (∀ b, S.step a b → FSys.Twp S Q b) → FSys.Twp S Q a

/-- **The liberal ordinary WP.** -/
def FSys.Lwp (S : FSys α) (Q : α → Prop) (a : α) : Prop :=
  ∃ I : α → Prop, I a ∧ ∀ b, I b → S.Pre Q I b

/-- Runs that stop at `Q`: steps taken from states outside `Q`. -/
def FSys.QStep (S : FSys α) (Q : α → Prop) (a b : α) : Prop := ¬ Q a ∧ S.step a b

/-- **Safety with UB excluded**: no reachable state faults or has UB. Stuckness is allowed. -/
def USys.Safe (S : USys α) (a : α) : Prop := ∀ b, S.Reach a b → ¬ S.fault b ∧ ¬ S.ub b

/-- **Lock-step**: every `S` step is matched by exactly one `T` step. -/
def FSys.Hom.Lock {S : FSys α} {T : FSys β} (h : FSys.Hom S T) : Prop :=
  ∀ {a b a'}, h.R a b → S.step a a' → ∃ b', T.step b b' ∧ h.R a' b'

end

/-! ## Explicit UB in user ISAs -/

/-- **Why a state is UB.** -/
inductive UbReason where
  /-- The model has no semantics for this state (a limitation of the model; on x86, no decoder
  of the ISA reads the bytes at `rip`). Not a claim about the hardware or the program. -/
  | unsupported
  /-- A trusted specification declares this case undefined. -/
  | contract
  deriving DecidableEq, Repr

/-- An outcome of an explicit-UB ISA: an ordinary outcome, or UB with a reason. -/
inductive UOutU (σ γ : Type) where
  | out (o : UOut σ γ)
  | ub (ρ : UbReason)

/-- The outcome is UB. -/
def UOutU.isUB {σ γ : Type} : UOutU σ γ → Bool
  | .out _ => false
  | .ub _ => true

/-- Read as the result tag of `Prelude/UB`, forgetting the reason. -/
def UOutU.toUB {σ γ : Type} : UOutU σ γ → Silmaril.UB (UOut σ γ)
  | .out o => .ok o
  | .ub _ => .ub

/-- **A user ISA with explicit UB**: the ordinary step relation (`stop` for genuine faults) and
a separate UB predicate, with its reason. -/
structure UIsaU (γ : Type) extends UIsa γ where
  ub : Nat → St → Memory → γ → UbReason → Prop

section
variable {γ : Type}

/-- The outcomes of an explicit ISA as `UOutU`. -/
def UIsaU.out (U : UIsaU γ) (t : Nat) (s : U.St) (m : Memory) (g : γ) : UOutU U.St γ → Prop
  | .out o => U.step t s m g o
  | .ub ρ => U.ub t s m g ρ

/-- **The embedding** of an ordinary ISA: no UB. -/
def UIsa.toU (U : UIsa γ) : UIsaU γ := ⟨U, fun _ _ _ _ _ => False⟩

/-- **UB read as `stop`**: the ordinary ISA of an explicit one. -/
def UIsaU.erase (U : UIsaU γ) : UIsa γ where
  St := U.St
  step t s m g o := U.step t s m g o ∨ (o = .stop ∧ ∃ ρ, U.ub t s m g ρ)
  ended := U.ended

/-- **An arrow of explicit ISAs**: an ISA arrow mapping UB to UB with the same reason. -/
structure UIsaU.Hom (U V : UIsaU γ) extends UIsa.Hom U.toUIsa V.toUIsa where
  ub : ∀ {t s m g ρ}, U.ub t s m g ρ → V.ub t (f s) m g ρ

/-- Thread `t` of the live process `C` is running in a UB state, for reason `ρ`. -/
def MtUBAt (U : UIsaU γ) (M : MemSys) (C : MtCfg U.St γ M.S) (t : Nat) (ρ : UbReason) : Prop :=
  C.Live U.toUIsa ∧ ∃ r s, C.th t = some r ∧ r.st = .run s ∧ U.ub t s (M.view C.ms t) C.g ρ

/-- **Process UB**: some running thread of the live process is in a UB state. -/
def MtUB (U : UIsaU γ) (M : MemSys) (C : MtCfg U.St γ M.S) : Prop := ∃ t ρ, MtUBAt U M C t ρ

/-- The process as an ordinary transition system. -/
def mtSys (U : UIsa γ) (M : MemSys) (P : PrimTable γ) (base : Base γ) :
    FSys (MtCfg U.St γ M.S) :=
  ⟨MtStep U M P base, MtFault U M P⟩

/-- The process as an explicit-UB transition system. -/
def mtUSys (U : UIsaU γ) (M : MemSys) (P : PrimTable γ) (base : Base γ) :
    USys (MtCfg U.St γ M.S) :=
  ⟨mtSys U.toUIsa M P base, MtUB U M⟩

end

end Silmaril.Process.Mt
