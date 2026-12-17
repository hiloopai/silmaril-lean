module

public import Silmaril.SSA.BaseStructure.Standard.Footprints.Thms
public import Silmaril.SSA.BasePreservation.ExitGuard.Thms

/-! # Checking the names ghost commands can introduce

New S2 conditions for Neel Krishnaswami's base system in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. All conditions are on code, independent
of the rules used to prove its typing.
-/

@[expose] public section
namespace SSA.BasePreservation.ProtectedNames
open Ref Nom SSA.Std BaseStructure.Standard.Footprints

variable {N : Type} [DecidableEq N] [Infinite N]

/-- With `nb = true` rule out inhale. Otherwise allow any inhale confined
to names already in scope. A parallel node has no syntax-directed total
rule, so neither its threads nor its continuation need checking. -/
def Check (nb : Bool) : {Γ : Ctx sig} → {l : sig.LTy} → {i : sig.CTy} →
    RTm (model N) Γ l i → Prop
  | _, _, _, .stoup | _, _, _, .top | _, _, _, .abort _ | _, _, _, .par .. => True
  | _, _, _, .fst t | _, _, _, .snd t | _, _, _, .app t _ => Check nb t
  | _, _, _, .slet t u | _, _, _, .fix t u | _, _, _, .pair t u => Check nb t ∧ Check nb u
  | _, _, _, .lam r | _, _, _, .op _ _ r | _, _, _, .let_ _ r | _, _, _, .letpair _ r
  | _, _, _, .exhale _ _ r | _, _, _, .new r => Check nb r
  | _, _, _, .case _ r s => Check nb r ∧ Check nb s
  | _, _, _, .observe _ P r => Owned P ∧ Check nb r
  | _, _, _, .inhale _ P r => nb = false ∧ Known P ∧ Check nb r

/-- A direct jump to the sole exit, possibly computing a value from the witness. -/
inductive Jump : {Γ : Ctx sig} → {l : sig.LTy} → RTm (model N) Γ l .reg → Prop
  | direct {Γ : Ctx sig} {B : sig.Ty} (v : Tm sig .pure Γ B) : Jump (.app .stoup v)

/-- As in `Check`, but allow an observation of arbitrary footprints
immediately before a direct jump. In particular a label bound by a stoup
let can receive the observed witness and then change the heap. -/
def Relayed (nb : Bool) : {Γ : Ctx sig} → {l : sig.LTy} → {i : sig.CTy} →
    RTm (model N) Γ l i → Prop
  | _, _, _, .stoup | _, _, _, .top | _, _, _, .abort _ | _, _, _, .par .. => True
  | _, _, _, .fst t | _, _, _, .snd t | _, _, _, .app t _ => Relayed nb t
  | _, _, _, .slet t u | _, _, _, .fix t u | _, _, _, .pair t u => Relayed nb t ∧ Relayed nb u
  | _, _, _, .lam r | _, _, _, .op _ _ r | _, _, _, .let_ _ r | _, _, _, .letpair _ r
  | _, _, _, .exhale _ _ r | _, _, _, .new r => Relayed nb r
  | _, _, _, .case _ r s => Relayed nb r ∧ Relayed nb s
  | _, _, _, .observe _ P r => (Owned P ∨ Jump r) ∧ Relayed nb r
  | _, _, _, .inhale _ P r => nb = false ∧ Known P ∧ Relayed nb r

open BaseStructure Standard Escape Parameters
variable {Γ Δ : Ctx sig} {A : sig.Ty}

/-- Region equations for the standard model. -/
abbrev Table (N : Type) [DecidableEq N] [Infinite N] :=
  {Γ : Ctx sig} → {l : sig.LTy} → LTyR (model N) Γ l →
    RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Assn (model N) Γ → Prop

/-- Change only the equation table. Keep all five actions, their freshness
declarations, the effects and the inference rules. -/
abbrev WithTable (ax : Table N) := Der { specs N with ax := ax } (HeapTypicality.effects N)

/-- Either rebuild nonblocking directly, or restore it by a test at the exit. -/
def Eligible (c : RTm (model N) Γ (.arr A) .reg) (Q : Assn (model N) (A :: Addr :: Γ))
    (σ : Subst Γ Δ) : Prop :=
  Check true c ∨ Check false c ∧ ExitGuard.Separates (freshExit (Q.substS σ.lift.lift)) ((freshExit Q).substS σ.lift)

/-- Single typing in the residual S2 test. The location is fresh on entry,
and the return witness need only avoid the original parameters. -/
noncomputable def trial (p : Code N Γ) : Site.J N :=
  .reg .tot ((LTyR.arr p.A (freshExit p.Q) .one).wk (A := Addr)) p.c.wk (p.P.wk.and .fresh) Fx.nbOnly

/-- Original derivations where the producer passes the code test at each
replacement. Existing footprint certificates can be used at any subtree. -/
inductive Supported : Site.J N → Prop
  | infer {X : Site.J N → Prop} {b j} : NoReplace b → Step (specs N) (HeapTypicality.effects N) X b j →
      (∀ i, X i → Supported i) → Supported j
  | replace (s : Site N) : (∀ {Δ} (σ : Subst s.Γ Δ), Eligible s.c s.Q σ) →
      Supported s.produce → Supported s.left → Supported s.right → Supported s.equation
  | previous {j} : WithFootprints j → Supported j

/-- Replay original inferences, checking a producer condition at each
replacement. Earlier certificates can be reused as whole subtrees. -/
inductive WithSites (ok : Site N → Prop) : Site.J N → Prop
  | infer {X : Site.J N → Prop} {b j} : NoReplace b → Step (specs N) (HeapTypicality.effects N) X b j →
      (∀ i, X i → WithSites ok i) → WithSites ok j
  | replace (s : Site N) : ok s → WithSites ok s.produce → WithSites ok s.left → WithSites ok s.right →
      WithSites ok s.equation
  | previous {j} : Supported j → WithSites ok j

end SSA.BasePreservation.ProtectedNames
