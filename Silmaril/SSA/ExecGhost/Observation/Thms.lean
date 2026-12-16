module

public import Silmaril.SSA.ExecGhost.Observation.Defs
import Silmaril.Proofs.SSA.ExecGhost.Observation

/-! # Decision 41 in Neel Krishnaswami's unrestricted and typed ghost machines -/

public section

namespace SSA.ExecGhost

open Nom SepAlg Machine

variable {𝔸 W A Sorts X : Type} {El : Sorts → Type} {S : ActSig}
  [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 A] [NomSepAlg 𝔸 W]
  [∀ s, Nominal 𝔸 (El s)] {w : W}

/-- Any permutation fixing the family and the whole fixes the unique
witness, even if it permutes the splits of that whole. -/
theorem determines_supp {P : Fam 𝔸 A W} {e : A} (h : Determines P w e) :
    supp (𝔸 := 𝔸) e ⊆ supp P ∪ supp w :=
  Proofs.determines_supp h

theorem observe_set {P : Fam 𝔸 A W} {e : A} (h : Determines P w e) :
    observeSet P w = {Res.mk ∅ (e, w)} :=
  Proofs.observe_set h

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {s : Sorts} {P : Fam 𝔸 (El s) W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem observe_step {e : El s} (h : Determines P w e) :
    (M.withGhost El).step (obsA S s P) w = some {Res.mk ∅ (e, w)} :=
  Proofs.observe_step h

/-- A fixed witness at the framed precondition suffices for the concurrent
read-only predicate. Unrelated states need not have unique witnesses. -/
theorem observe_readonly (D : Finset 𝔸) {v : W} {e : El s}
    (h : ∀ g w, Join v g w → Determines P w e) :
    (M.withGhost El).psiRo (El s) D (observeT S s P) v :=
  Proofs.observe_readonly D h

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- On the pinned typed machine an observation either faults or has a
unique witness and a singleton outcome. -/
theorem typed_observe (hn : (M.withGhostT El).step (obsA S s P) w ≠ none) :
    ∃ e, Determines P w e ∧ (M.withGhostT El).step (obsA S s P) w = some {Res.mk ∅ (e, w)} :=
  Proofs.typed_observe hn

/-- No separate observation hypothesis is needed on a fault-free typed run. -/
theorem valid_of_no_fault [Nominal 𝔸 X] (exec : S.Kind → Prop) {σ : St 𝔸 (ghostSig 𝔸 S El W) X}
    (hn : ¬ (M.withGhostT El).PoolFaults σ w) :
    Valid (kinds exec) (M.withGhostT El) σ w :=
  Proofs.valid_of_no_fault exec hn

/-- Agreement with pure return includes the absence of extra exits,
divergence and blocking beside fitting frames. -/
theorem observe_agrees (D : Finset 𝔸) {v : W} {e : El s}
    (h : ∀ g w, Join v g w → Determines P w e) :
    (M.withGhost El).AgreeNom D (observeT S s P) (Tree.ret e) v :=
  Proofs.observe_agrees D h

/-- Precondition-local functionality suffices on the unrestricted machine. -/
theorem valid_of_determines [Nominal 𝔸 X] (exec : S.Kind → Prop)
    {σ : St 𝔸 (ghostSig 𝔸 S El W) X}
    (h : ∀ τ v, (M.withGhost El).PoolReaches σ w τ v →
      ∀ i s (P : Fam 𝔸 (El s) W) f, τ.tree i = some (Tree.node ⟨.inl (.inr (.observe s)), P⟩ f) →
        ∃ e, Determines P v e) :
    Valid (kinds exec) (M.withGhost El) σ w :=
  Proofs.valid_of_determines exec h

end SSA.ExecGhost
