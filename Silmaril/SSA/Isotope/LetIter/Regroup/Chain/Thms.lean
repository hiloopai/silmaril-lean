module

public import Silmaril.SSA.Isotope.LetIter.Regroup.Chain.Defs
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Defs
import Silmaril.Proofs.SSA.Isotope.LetIter.Regroup.Chain

/-! # Phase-splitting a bounded chain of visible phases

**Theorem** (`Chain.regroup_equiv`). Let `c` be a chain of `k ≥ 1` phases on
the loop state `S`:

`p₀ : S ⊢ B + M₁`, `p₁ : M₁ ⊢ B + M₂`, …, `p_{k-1} : M_{k-1} ⊢ B + S`,

typed by `Chain.WT Γ B S S c`. Each phase is an arbitrary one-variable term
and may contain requests, calls, cases or loops. In any context, the batched
loop runs all phases in each iteration. It is natively equal (LetIter
`Equiv`, hence `AbortEquiv`) to the phase-split loop, which runs one phase
per iteration on the state `((S + M₁) + …) + M_{k-1}`:

`iter a (c.batch) ≡ iter (c.entry a) (c.split)`.

**Derivation.** Every step uses only the LetIter axioms; there is no
observation or rank argument and no outer-loop induction.
- The first phase is split off by the two-phase `regroup` (#7869).
- Each later phase is split off by `regroupP`, the two-phase regrouping of
  the active summand `A` in `C + A` behind a passive dispatcher for `C`.
  `regroupP` uses uniformity along `inl`, an inner iteration identified by
  `fixpoint`, and then `codiagonal`.
- Between steps, case-of-case moves the injection of the remaining batch
  into the batch's last phase (`inlLast`).
- The induction is on the chain depth, which is the bounded, syntactic
  number of intermediate states.

**Scope and limits.**
- *Captures*: phases read only their input. Captured variables must be
  threaded through the intermediate types explicitly.
- *Pure tests*: dispatch between phases is on the sum tag of the
  continuation, which the phase itself chooses. A phase may branch on pure
  data internally; no pure test is moved between phases.
- *Silent cycles*: a cycle among phases that makes no request is not a
  chain. Chains are acyclic, and the only cycle is the outer loop back to
  `S`. Inner loops may still occur inside a phase.
- *State*: no finiteness is needed. `S`, the `Mᵢ` and `B` are arbitrary
  types. Finite enumerated states are needed only to compose with the
  observational quotient (#7831). That composition is
  `PChain.batched_abortEquiv_iff_obsRuns` in
  `Bridge/Acyclic/FlatLetCase/Iter/Observe/Chain/Thms.lean`.
-/

public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Regroup.Chain

open Silmaril (coprod)

variable {τ : Type} [TypeFormers τ] {ν Φ ε : Type} [DecidableEq ν] [HasTy Φ τ] [HasEff Φ ε] {pe : ε}
  {Γ : Isotope.Ctx ν τ} {B S : τ} {c : Chain τ ν Φ} {m : Nat} {β : BoundCtx τ m} {a : Tm ν Φ m}

/-- **Phase-splitting a chain**, natively. -/
theorem regroup_equiv (hc : WT Γ B S S c) (ha : HasType Φ Γ β a S) :
    Equiv pe Γ β (.iter a (c.batch (.bv 0))) (.iter (c.entry a) (c.split (.bv 0))) B :=
  regroupChain hc ha

/-- **Phase-splitting a chain**, as repaired equivalence. -/
theorem regroup_abortEquiv (hc : WT Γ B S S c) (ha : HasType Φ Γ β a S) :
    AbortEquiv pe Γ β (.iter a (c.batch (.bv 0))) (.iter (c.entry a) (c.split (.bv 0))) B :=
  .equiv (regroupChain hc ha)

/-- The split loop is well typed on `splitState S c`, entered by `entry`. -/
theorem entry_hasType (hc : WT Γ B S S c) (ha : HasType Φ Γ β a S) :
    HasType Φ Γ β (c.entry a) (c.splitState S) :=
  entry_hasType_proof hc ha

omit [TypeFormers τ] [DecidableEq ν] [HasTy Φ τ] in
/-- The batch commutes with renaming of its input. -/
theorem batch_rename (c : Chain τ ν Φ) {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (c.batch v) = c.batch (Tm.rename ρ v) :=
  Chain.rename_batch c ρ v

omit [TypeFormers τ] [DecidableEq ν] [HasTy Φ τ] in
theorem splitWith_last' (r q : Tm ν Φ 1) {m : Nat} (v : Tm ν Φ m) :
    splitWith r (Chain.last (τ := τ) q) v = .case v (pl (.bv 0) r) (pl (.bv 0) q) := by
  rw [splitWith]

omit [TypeFormers τ] [DecidableEq ν] [HasTy Φ τ] in
theorem splitWith_cons' (r p : Tm ν Φ 1) (M : τ) (c : Chain τ ν Φ) {m : Nat} (v : Tm ν Φ m) :
    splitWith r (.cons p M c) v = splitWith (.case (.bv 0) (Rk r (.bv 0)) (Pk p (.bv 0))) c.inlLast v := by
  rw [splitWith]

section Three

variable {p₀ p₁ p₂ : Tm ν Φ 1} {M₁ M₂ : τ}

omit [DecidableEq ν] [HasTy Φ τ] in
/-- Three phases: the split state is `(S + M₁) + M₂`, entered at `inl (inl a)`. -/
theorem splitState_three (S : τ) :
    (Chain.cons p₀ M₁ (.cons p₁ M₂ (.last p₂))).splitState S = coprod (coprod S M₁) M₂ := rfl

omit [TypeFormers τ] [DecidableEq ν] [HasTy Φ τ] in
theorem entry_three : (Chain.cons p₀ M₁ (.cons (τ := τ) p₁ M₂ (.last p₂))).entry a = .inl (.inl a) := rfl

/-- **Three visible phases per iteration ≡ one phase per iteration.** -/
theorem regroup_three_equiv
    (h₀ : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc S) p₀ (coprod B M₁))
    (h₁ : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc M₁) p₁ (coprod B M₂))
    (h₂ : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc M₂) p₂ (coprod B S)) (ha : HasType Φ Γ β a S) :
    Equiv pe Γ β
      (.iter a (.case (pl (.bv 0) p₀) (.inl (.bv 0)) (.case (pl (.bv 0) p₁) (.inl (.bv 0)) (pl (.bv 0) p₂))))
      (.iter (.inl (.inl a)) ((Chain.cons p₀ M₁ (.cons p₁ M₂ (.last p₂))).split (.bv 0))) B :=
  regroupChain (.cons h₀ (.cons h₁ (.last h₂))) ha

end Three

end Silmaril.Isotope.LetIter.LocallyNameless.Regroup.Chain
