module

public import Silmaril.SSA.Refinement.RunValidity.Defs
import Silmaril.Proofs.SSA.Refinement.RunValidity.Events
import Silmaril.Proofs.SSA.Refinement.RunValidity.Original

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, decision 67.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.RunValidity

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {Sp : Finset A → Set (Part A W F)} {s D : Finset A} {q q' : E.Q} {t i : A}
  {T : Tbl A W F} {o a : Option F} {p r : Part A W F} {x : X}
  {c c' : Tree (thrSigF A F S).R X} {Post : Finset A → Set (X × Part A W F)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- The two fault checks of the outbox API together exclude exactly the local faults. -/
theorem noFault_iff {σ : Pool.Cfg A S W F X} {g : Part A W F} (hf : Fits sem σ g) :
    ¬ LocalOutcomes.LocalFault M sem D σ ↔ ¬ Fault M sem σ g ∧ Outbox.Local M D σ :=
  Proofs.fault_iff hf

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- In a fitting, fault-free pool a live stop can fire. This is existence of
one scheduler step, with no assumption about which thread is scheduled next. -/
theorem can_stop {σ : Pool.Cfg A S W F X} (hf : Fits sem σ (E.part q))
    (hn : ¬ LocalOutcomes.LocalFault M sem D σ) {κ}
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, r)) :
    ∃ v, StopStep M sem E t r (D, σ, q) v :=
  Proofs.fires hf hn ht

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem StopStep.step {v w : State S E} (h : StopStep M sem E t r v w) :
    (sys M sem E).step v w := by
  cases h with | mk _ hf hs hd => exact EStep.mk hf hs hd

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- The event consumes the token and deposits the part in the table or the rest. -/
theorem StopStep.deposit {σ τ : Pool.Cfg A S W F X} {K : Finset A}
    (h : StopStep M sem E t r (D, σ, q) (K, τ, q')) :
    q' = q ∧ ∃ Q, σ.tok.val t = some Q ∧ r ∈ sem Q ∧
      ((σ.th.val t = some (Q, .running) ∧
        τ = ((σ.withTbl (σ.toTbl.thIns t (Q, .stopped r))).dropThr t).dropTok t) ∨
       (σ.th.val t = none ∧ ∃ r', Join r σ.rest r' ∧ τ = ((σ.dropThr t).setRest r').dropTok t)) :=
  Proofs.deposit h

theorem of_outbox (h : Outbox.Valid M sem Post Sp s c p) : ValidRuns M sem Post Sp s c p :=
  Proofs.of_outbox h

/-- For fixed stop predicates the live-node test and actual stop history
agree, even for a knowledge-sensitive return predicate. -/
theorem fixed_stop_iff {Q : Set (Part A W F)} :
    ValidRuns M sem Post (fun _ => Q) s c p ↔ Outbox.Valid M sem Post (fun _ => Q) s c p :=
  ⟨Proofs.fixed_stop, of_outbox⟩

/-- Indexed H2 under growth of both predicates. -/
theorem of_safe (hs : Monotone Sp) (hp : Monotone Post) (h : M.SafeDRev sem Post Sp s c p) :
    ValidRuns M sem Post Sp s c p :=
  of_outbox (Outbox.valid_of_safe hs hp h)

theorem of_fixed {P : Set (X × Part A W F)} {Q : Set (Part A W F)}
    (h : M.SafeDRev sem (fun _ => P) (fun _ => Q) s c p) :
    ValidRuns M sem (fun _ => P) (fun _ => Q) s c p :=
  of_safe monotone_const monotone_const h

/-- The original SC method suffices for the original calculus, whose
principal thread has an empty stop post. -/
theorem of_original {P : Set (X × Part A W F)}
    (h : M.SafeD sem (fun _ => P) (fun _ => ∅) s c p) :
    ValidRuns M sem (fun _ => P) (fun _ => ∅) s c p :=
  Proofs.original h

namespace ValidRuns

/-- Change only the return test. The stop condition also controls admissible starts. -/
theorem conseq {P : Finset A → Set (X × Part A W F)} (h : ValidRuns M sem Post Sp s c p)
    (hp : ∀ K, Post K ⊆ P K) : ValidRuns M sem P Sp s c p :=
  ⟨h.supports, fun E _ D q t T o hd he ho hf K σ q' hr i x r hi =>
    (h.returns E D q t T o hd he ho hf K σ q' hr i x r hi).imp_right (hp K ·), h.prefixes⟩

/-- Intersection at the level of observed result/part pairs. -/
theorem inter {P : Finset A → Set (X × Part A W F)} (h : ValidRuns M sem Post Sp s c p)
    (k : ValidRuns M sem P Sp s c p) : ValidRuns M sem (fun K => Post K ∩ P K) Sp s c p :=
  ⟨h.supports, fun E _ D q t T o hd he ho hf K σ q' hr i x r hi =>
    (h.returns E D q t T o hd he ho hf K σ q' hr i x r hi).imp_right
      (fun hx => ⟨hx, (k.returns E D q t T o hd he ho hf K σ q' hr i x r hi).2⟩), h.prefixes⟩

/-- Finite coverage transports the exit predicate. The lower specification
supplies support, exclusion of local faults and its own stop history. -/
theorem refine_exit {P : Set (X × Part A W F)} (hl : ValidRuns M sem Post Sp s c p)
    (hle : ShowsFinS M sem Sp s c c' p) (hu : ValidRuns M sem (fun _ => P) Sp s c' p) :
    ValidRuns M sem (fun _ => P) Sp s c p :=
  ⟨hl.supports, Outbox.constant hle hu.returns, hl.prefixes⟩

/-- Subsumption on the released order. No assumption that the lower
program is safe for the requested return predicate. -/
theorem down {P : Set (X × Part A W F)} (h : ValidRuns M sem (fun _ => P) Sp s c' p)
    (hle : LeSRev M sem Sp s c c' p) (hs : Monotone Sp) :
    ValidRuns M sem (fun _ => P) Sp s c p :=
  (of_safe hs monotone_const hle.safe).refine_exit hle.shows.finRev h

end ValidRuns
end SSA.Refinement.RunValidity
