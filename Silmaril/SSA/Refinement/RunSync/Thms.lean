module

public import Silmaril.SSA.Refinement.RunAction.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Thread.Thms
import Silmaril.Proofs.SSA.Refinement.RunSync

/-!
# Synchronization in partial SC triples

Independent proofs of the six unary thread and lock clauses in Neel
Krishnaswami's *ssa-v2*, `notes/concurrent/invariant-safety.md` §1.5
and `safety.md` §§1.3, 4.1 at `899e2461`.

Each predicate is the actual clause of the indexed calculus. The
continuation is valid on pool runs. The parameter `tot` selects side
conditions of a rule. All conclusions here are partial.
-/

public section

namespace SSA.Refinement.RunSync

open Nom Ref RunValidity.Bridge
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : ModelD16 A S W} {T : ThrModelD16 I}

variable (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
  (hi : I.mach.NoInvent) (hl : ∀ a, I.mach.LocalAct a)

include he hw hi hl

/-- Factor a supported node through a typed return and a run-valid continuation.
The two reply maps must be equivariant, and decoding must undo encoding.
Support of the entire node suffices at each admissible start. -/
theorem node {k l : S.LTy} {Mid : PostL T k} {Post : PostL T l}
    {s : Finset A} {Pre : Set (LPart A W T.Fml)} (a : (thrSigF A T.Fml I.sig).Act)
    (encode : (thrSigF A T.Fml I.sig).Ret a.kind → I.lab k)
    (decode : I.lab k → (thrSigF A T.Fml I.sig).Ret a.kind)
    (left : Function.LeftInverse decode encode)
    (enc : ∀ (π : FinPerm A) r, encode (π • r) = π • encode r)
    (dec : ∀ (π : FinPerm A) x, decode (π • x) = π • decode x)
    {κ : (thrSigF A T.Fml I.sig).R a → T.Tr (I.lab l)}
    (first : (scPart T).ValidAtS Mid s (Tree.node a fun r => Tree.ret (encode r)) Pre)
    (next : ∀ x, (livePart T).ValidAt Post (s ∪ supp x) (κ (decode x)) (Mid x)) :
    (livePart T).ValidAtS Post s (Tree.node a κ) Pre :=
  Proofs.node he hw hi hl a encode decode left enc dec first next

/-- Join a child using its handle. Check the continuation for every
part satisfying the child's formula beside the frame. -/
theorem join : (livePart T).Join :=
  Proofs.join he hw hi hl

/-- Detach using a handle whose formula allows only the empty part. -/
theorem detach : (livePart T).Detach :=
  Proofs.detach he hw hi hl

/-- Deposit a precise resource and give the continuation full lock
ownership. Only lock values in the image of the name map are used. -/
theorem newlock {tot : Prop} : (livePart T).Newlock tot :=
  Proofs.newlock he hw hi hl

/-- Acquire from a positive share. The continuation holds the lock
and receives the protected resource. -/
theorem acquire {tot : Prop} : (livePart T).Acquire tot :=
  Proofs.acquire he hw hi hl

/-- Release the held share and return the protected resource to the lock. -/
theorem release {tot : Prop} : (livePart T).Release tot :=
  Proofs.release he hw hi hl

/-- Destroy a lock with full ownership and recover the protected resource. -/
theorem destroy : (livePart T).Destroy :=
  Proofs.destroy he hw hi hl

end SSA.Refinement.RunSync
