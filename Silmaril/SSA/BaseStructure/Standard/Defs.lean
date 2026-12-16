module

public import Silmaril.SSA.BaseStructure.Thms

/-!
# Fragments of the base judgment on the standard heap

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

@[expose] public section

namespace SSA.BaseStructure.Standard

/-- The sole rule exclusion. Both effect changes and one-name replacement remain available. -/
def NoInv (c : Rule) : Prop := c ≠ .roInv

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig} {A : Std.sig.Ty}

/-- The exit in the total premise of Krishnaswami's one-name replacement rule.
The witness must avoid the environment, but may occur in the result. -/
noncomputable def freshExit (Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)) :
    Assn (Std.model 𝔸) (A :: Γ) := ((Q.ren Ren.swap).and Assn.fresh₂).ex

/-- A total, nonblocking certificate for the first premise of replacement.
The block case allows an unrestricted derivation and any allocation bound. -/
inductive Producer (Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ))
    (c : RTm (Std.model 𝔸) Γ (.arr A) .reg) (P : Assn (Std.model 𝔸) Γ) : Prop
  | block {d n : ℕ} {ε : Fx} : HeapTypicality.Block A d n c →
      Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg .tot (.arr A (freshExit Q) .one) c P ε) →
      ε.nb → Producer Q c P

/-- Right side of one-name replacement, with the actual continuation. -/
noncomputable def statement {l : Std.sig.LTy} (P : Assn (Std.model 𝔸) Γ)
    (Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)) (r : RTm (Std.model 𝔸) (A :: Γ) l .reg) :
    RTm (Std.model 𝔸) Γ l .reg :=
  .exhale .unit P.wk (.new (.inhale A (Q.ren Ren.wk.lift.lift)
    ((r.ren Ren.wk.lift).ren Ren.wk.lift)))

/-- All base rules with a restriction solely on the code certified by a replacement.
The certificate itself can use the full base system. -/
inductive WithProducers : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) → Prop
  | infer {X : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) → Prop} {c j} : c ≠ .replace →
      Step (Std.specs 𝔸) (HeapTypicality.effects 𝔸) X c j →
      (∀ i, X i → WithProducers i) → WithProducers j
  | replace {Γ : Ctx Std.sig} {l : Std.sig.LTy} {L : LTyR (Std.model 𝔸) Γ l}
      {A : Std.sig.Ty} {P F : Assn (Std.model 𝔸) Γ}
      {Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)}
      {c : RTm (Std.model 𝔸) Γ (.arr A) .reg} {ε ε' : Fx} (r : RTm (Std.model 𝔸) (A :: Γ) l .reg) :
      Producer Q c P → HeapTypicality.Exact P → NoChoice Q →
      WithProducers (.reg .part L (.slet (.lam r) c) (P.star F) ε) →
      WithProducers (.reg .part L (statement P Q r) (P.star F) ε') →
      WithProducers (.eqReg L (.slet (.lam r) c) (statement P Q r) (P.star F))

/-- Allocate the given value and return the address. -/
def allocate (v : Tm Std.sig .pure Γ (.base .val)) :
    RTm (Std.model 𝔸) Γ (.arr (.base .loc)) .reg :=
  .op .alloc v (.app .stoup (.var .z))

/-- The result equals the witness and the heap consists of the initialized cell. -/
noncomputable def allocationPost (v : Tm Std.sig .pure Γ (.base .val)) :
    Assn (Std.model 𝔸) (.base .loc :: .base .loc :: Γ) :=
  (Assn.eqTop (.var .z)).and (Std.pt (.var .z) v.wk).wk

/-- Compare the actual allocation, through a forwarding label, to its specification. -/
noncomputable def allocationEquation (v : Tm Std.sig .pure Γ (.base .val)) :
    Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) :=
  .eqReg (.arr (.base Std.SBase.loc) .top .one) (.slet (.lam (.app .stoup (.var .z))) (allocate v))
    (statement .emp (allocationPost v) (.app .stoup (.var .z))) .emp

end SSA.BaseStructure.Standard
