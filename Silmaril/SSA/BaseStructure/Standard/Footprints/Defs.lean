module

public import Silmaril.SSA.BasePreservation.Escape.Thms

/-!
# Names in ghost footprints and label arguments

New syntactic results for Neel Krishnaswami's *ssa-v2*, base S2.
See `NOTICES/KrishnaswamiSSA`. The five contracts and the base rules are unchanged.
-/

@[expose] public section

namespace SSA.BaseStructure.Standard.Footprints

open Ref Nom SSA.Std BasePreservation.Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- Every admitted heap uses names from the environment, including stored pointers. -/
def Owned (P : Assn (model N) Γ) : Prop :=
  ∀ γ w, w ∈ P.sat γ → supp (𝔸 := N) w ⊆ supp γ

/-- An inhale (or a label entry) supplies neither new names in its value nor in its heap. -/
def Known (Q : Assn (model N) (A :: Γ)) : Prop :=
  ∀ (γ : (model N).env Γ) (a : (model N).ty A) w, w ∈ Q.sat (γ, a) →
    supp (𝔸 := N) a ⊆ supp γ ∧ supp (𝔸 := N) w ⊆ supp γ

/-- Check each possible exit separately. -/
def Exits : {l : sig.LTy} → LTyR (model N) Γ l → Prop
  | _, .top => True
  | _, .arr _ Q _ => Known Q
  | _, .prod L M => Exits L ∧ Exits M

/-- At a read-only exit the argument may also use names of the restored heap. -/
def FromHeap : {l : sig.LTy} → LTyR (model N) Γ l → Prop
  | _, .top => True
  | _, .arr A Q _ => ∀ (γ : (model N).env Γ) (a : (model N).ty A) w,
      w ∈ Q.sat (γ, a) → supp (𝔸 := N) a ⊆ supp γ ∪ supp w
  | _, .prod L M => FromHeap L ∧ FromHeap M

/-- Only the ghost binders introduced by this inference need footprint checks. -/
def Ghost : {Γ : Ctx sig} → {l : sig.LTy} → RTm (model N) Γ l .reg → Prop
  | _, _, .observe _ Q _ => Owned Q
  | _, _, .inhale _ Q _ => Known Q
  | _, _, .exhale _ _ (.inhale _ Q _) => Known Q
  | _, _, .new (.inhale _ Q _) => Known Q
  | _, _, _ => True

def Local : Rule → Site.J N → Prop
  | .eqEffectReg, _ | .eqEffectLab, _ => False
  | .observe, .reg _ _ r _ _ | .inhale, .reg _ _ r _ _ | .inhaleTotal, .reg _ _ r _ _
  | .newInhaleTotal, .reg _ _ r _ _ | .refillTotal, .reg _ _ r _ _ => Ghost r
  | _, _ => True

/-- A producer typing can be checked one inference at a time. At a bounded
stoup an ordinary reindexable typing suffices, including arbitrary effect
transfers and ghost code. Only the producer needs this certificate. -/
inductive Checked : Site.J N → Prop
  | infer {X : Site.J N → Prop} {b j} : Local b j → Step (specs N) (HeapTypicality.effects N) X b j →
      (∀ i, X i → Checked i) → Checked j
  | region {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Γ l} {m r P ε} :
      Exits L → (∀ {Δ} (σ : Subst Γ Δ), Proven (.reg m (L.substS σ) (r.subst σ) (P.substS σ) ε)) →
      Checked (.reg m L r P ε)
  | readOnly {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Γ l} {m r P} {ε : Fx} :
      ε.ro → FromHeap L →
      (∀ {Δ} (σ : Subst Γ Δ), Proven (.reg m (L.substS σ) (r.subst σ) (P.substS σ) ε)) →
      Checked (.reg m L r P ε)
  | label {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {m t} :
      Exits L → (∀ {Δ} (σ : Subst Γ Δ), Proven (.lab m (L.substS σ) (t.subst σ) (M.substS σ))) →
      Checked (.lab m L t M)

end SSA.BaseStructure.Standard.Footprints
