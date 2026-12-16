module

public import Silmaril.SSA.Krishnaswami.Par.Known.Thms

/-!
# Shared locks and known names

New definitions for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-par.md` §8.8.
Use a separate sort of `knownSig` for each lock. A tree then has two readings on the
same signature, local in `Machine.withKnown` and shared in `Machine.lockMachine`.
-/

@[expose] public section

namespace Silmaril.SSA.RetainedNames

open _root_.SSA Nom SepAlg Machine

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W ι : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {El : ι → Type u} [∀ i, Nominal 𝔸 (El i)]

/-- Each lock has one possible reply, carrying no names (typically unit).
The heaps it guards may contain arbitrary names. -/
structure Context (𝔸 : Type u) [DecidableEq 𝔸] [Infinite 𝔸]
    (El : ι → Type u) (W : Type u) [∀ i, Nominal 𝔸 (El i)] [NomSepAlg 𝔸 W] where
  family : ∀ i, Fam 𝔸 (El i) W
  reply : ∀ i, El i
  single : ∀ i b h, h ∈ (family i).sat b → b = reply i
  nameless : ∀ i, supp (𝔸 := 𝔸) (reply i) = ∅

variable (M : Machine 𝔸 S W) (L : Context 𝔸 El W)

/-- The base actions must preserve frames as in §7.2. The lock argument
must agree with the assertion assigned to that lock. -/
def Allowed : (knownSig 𝔸 S El W).Act → Prop
  | ⟨.inl k, v⟩ => M.PersAct ⟨k, v⟩
  | ⟨.inr (.take i), f⟩ => f = L.family i
  | ⟨.inr (.give i), f⟩ => f = L.family i

/-- The untracked local reading required by `Machine.Locks`. On lock actions
the shared machine consults the lock table instead of taking these steps. -/
noncomputable def untracked : Machine 𝔸 (knownSig 𝔸 S El W) W where
  step
    | ⟨.inl k, v⟩, w => M.step ⟨k, v⟩ w
    | ⟨.inr (.take i), _⟩, w => some (takeSet (L.family i) w)
    | ⟨.inr (.give i), _⟩, w => orFault (exhaleSet (L.family i) w)

/-- Fixed lock identifiers permit even two locks with identical assertions. -/
def op : (knownSig 𝔸 S El W).Act → Option (LockOp ι)
  | ⟨.inl _, _⟩ => none
  | ⟨.inr (.take i), _⟩ => some (.acq i)
  | ⟨.inr (.give i), _⟩ => some (.rel i)

/-- Replies of lock actions in the shared reading. -/
def ok : (a : (knownSig 𝔸 S El W).Act) → (knownSig 𝔸 S El W).R a → Prop
  | ⟨.inl _, _⟩, _ => True
  | ⟨.inr (.take i), _⟩, b => b = L.reply i
  | ⟨.inr (.give i), _⟩, b => b = L.reply i

/-- The heap assertion of a free lock. -/
def Context.guard (i : ι) : Set W := (L.family i).sat (L.reply i)

end Silmaril.SSA.RetainedNames
