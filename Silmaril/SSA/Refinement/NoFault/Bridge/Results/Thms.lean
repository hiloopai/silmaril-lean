module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Faults.Thms
public import Silmaril.SSA.Refinement.RunValidity.Defs
import Silmaril.Proofs.SSA.Refinement.NoFault.Bridge.Results

/-!
# Return posts for a fault-free pool

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.11–4.12
and `notes/concurrent/invariant-safety.md` §§1.6, 3.2, revision
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. See `NOTICES/KrishnaswamiSSA`.
The arbitrary-id proof adapts Krishnaswami's Kept.step and Kept.move
in SC/Thread/PoolLoopCong3.lean. The characterization of (R-f) and (R-r) is new.
-/

public section

namespace SSA.Refinement.NoFault

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {s D : Finset A} {c d : Tree (thrSigF A F S).R X} {p : Part A W F} {o : Option F}
  {Sp : Finset A → Set (Part A W F)} {σ τ : Cfg A S W F X} {E : Pool.Env A W F X}
  {q q' : E.Q} {u v : Finset A × Cfg A S W F X × E.Q}

variable {Q : A → Finset A → Set (X × Part A W F)}
  {Post : Finset A → Set (X × Part A W F)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- The greatest transition-closed invariant with these two state checks. -/
theorem FreeQ.coind {I : Finset A × Cfg A S W F X × E.Q → Prop} (hu : I u)
    (now : ∀ v, I v → ¬ LFault M sem v.1 v.2.1 ∧
      ∀ i x r, v.2.1.out.val i = some (x, r) → (x, r) ∈ Q i v.1)
    (next : ∀ v w, I v → (sys M sem E).tr v w → I w) : FreeQ M sem Q E u :=
  BridgeProofs.coind hu now next

/-- The revised nodewise pool invariant implies O1 for monotone posts,
provided the existing outbox already satisfies them. -/
theorem FreeQ.of_good (hq : ∀ i, Monotone (Q i))
    (hg : GoodQRev M sem Q u.1 u.2.1 (E.part u.2.2))
    (ho : ∀ i x r, u.2.1.out.val i = some (x, r) → (x, r) ∈ Q i u.1) :
    FreeQ M sem Q E u :=
  BridgeProofs.goodQ hq hg ho

/-- Exactly (R-f), (R-r) and support. Children cannot return under `only`. -/
theorem domain_returns_iff :
    Domain M sem Sp s c p ∧ Outbox.Returns M sem Post Sp s c p ↔
      Supports (↑s : Set A) c ∧ ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] D q t T o,
        s ⊆ D → Start E D T t p o q → StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
        FreeQ M sem (only t Post) E (D, Cfg.one T t c p o, q) :=
  BridgeProofs.results_iff

/-- The event-based triple of decision 67 supplies the O1 invariant at every start. -/
theorem FreeQ.of_validRuns [MulAction (FinPerm A) E.Q] {t : A} {T : Tbl A W F}
    (h : RunValidity.ValidRuns M sem Post Sp s c p) (hd : s ⊆ D)
    (hs : Start E D T t p o q) (ht : StopOk sem Sp o) (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    FreeQ M sem (only t Post) E (D, Cfg.one T t c p o, q) := by
  rintro ⟨K, τ, q'⟩ run
  exact ⟨fun bad => (h.prefixes E D q t T o hd hs ht fit _ run).1 (LocalOutcomes.lfault_iff.mp bad),
    h.returns E D q t T o hd hs ht fit K τ q' run⟩

end SSA.Refinement.NoFault
