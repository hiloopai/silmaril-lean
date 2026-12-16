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

/-- Producer rules whose heap postconditions can track inaccessible names.
All five standard actions, both fix rules, new, exhale and read-only invariance are allowed. -/
def HeapRule : Rule → Prop
  | .inhale | .inhaleTotal | .refillTotal | .newInhaleTotal | .observe | .par
  | .eqEffectReg | .eqEffectLab => False
  | _ => True

/-- Real SSA control flow and standard actions, also allowing name generation
and exhale. This tests only the syntax of the producer. -/
def HeapCode : {Γ : Ctx Std.sig} → {l : Std.sig.LTy} → {k : Std.sig.CTy} →
    RTm (Std.model 𝔸) Γ l k → Prop
  | _, _, _, .stoup | _, _, _, .top | _, _, _, .abort _ => True
  | _, _, _, .fst t | _, _, _, .snd t => HeapCode t
  | _, _, _, .pair t u | _, _, _, .fix t u | _, _, _, .slet t u => HeapCode t ∧ HeapCode u
  | _, _, _, .lam r | _, _, _, .app r _ => HeapCode r
  | _, _, _, .let_ _ r | _, _, _, .letpair _ r | _, _, _, .op _ _ r => HeapCode r
  | _, _, _, .case _ r t => HeapCode r ∧ HeapCode t
  | _, _, _, .new r | _, _, _, .exhale _ _ r => HeapCode r
  | _, _, _, .inhale .. | _, _, _, .observe .. | _, _, _, .par .. => False

/-- A total, nonblocking certificate for the first premise of replacement.
The block case allows an unrestricted derivation and any allocation bound. -/
inductive Producer (Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ))
    (c : RTm (Std.model 𝔸) Γ (.arr A) .reg) (P : Assn (Std.model 𝔸) Γ) : Prop
  | block {d n : ℕ} {ε : Fx} : HeapTypicality.Block A d n c →
      Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg .tot (.arr A (freshExit Q) .one) c P ε) →
      ε.nb → Producer Q c P
  | heap {ε : Fx} :
      On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) HeapRule (.reg .tot (.arr A (freshExit Q) .one) c P ε) →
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

/-- Allocate a temporary cell containing the newest pointer, free it,
and return the pointer. -/
def temporary (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (Γ : Ctx Std.sig) :
    RTm (Std.model 𝔸) (.base .loc :: Γ) (.arr (.base .loc)) .reg :=
  .op .alloc (.pop Std.SPOp.ptr (.var .z)) (.op .free (.var .z) (.app .stoup (.var (.s (.s .z)))))

/-- The location comes from an empty-heap inhale. -/
noncomputable def ghostProducer (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (Γ : Ctx Std.sig) :
    RTm (Std.model 𝔸) Γ (.arr (.base .loc)) .reg :=
  .inhale (.base .loc) .emp (temporary 𝔸 Γ)

/-- Return the witness itself on the empty heap. -/
noncomputable def returnedName (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (Γ : Ctx Std.sig) :
    Assn (Std.model 𝔸) (.base .loc :: .base .loc :: Γ) :=
  (Assn.eqTop (.var .z)).and .emp

/-- Replacement equation whose closed producer uses an empty-heap inhale. -/
noncomputable def ghostEquation (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) :=
  .eqReg (.arr (.base Std.SBase.loc) .top .one)
    (.slet (.lam (.app .stoup (.var .z))) (ghostProducer 𝔸 []))
    (statement .emp (returnedName 𝔸 []) (.app .stoup (.var .z))) .emp

end SSA.BaseStructure.Standard
