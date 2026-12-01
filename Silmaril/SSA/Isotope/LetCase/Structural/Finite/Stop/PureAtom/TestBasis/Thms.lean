module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis

/-! # An explicit basis for different trees of fixed pure tests

**Replay into the basis** (`basis_replay`). Let `B` be a duplicate-free
list of typed pure keys covering a test tree `T`. Then `T`, with arbitrary
well-typed leaf bodies, is natively a fill of the explicit basis tree
`basisTree B`. That tree tests every basis key in order on every path, and
depends on `B` only.
- **Insert.** Insert the basis cases around the whole typed program by
  repeated `case_insert`. The program is weakened under each branch, and
  each execution reaches exactly one copy.
- **Specialize.** Every test of a copy exactly repeats a basis ancestor.
  One pruning round of the control-tree normalization reads it as the
  ancestor's payload injection, justified only under that ancestor's case
  (`case_known`). Case beta and a typed contraction then select the
  original residual, with its payload slots renamed.
- **Only tests are removed.** The specialized tree is exactly `basisTree B`,
  and the residuals are kept up to renaming. No request is reordered:
  residual bodies stay at the leaves.

**With spine leaves** (`basis_replay_spine`). When the residuals are typed
terminal request spines, they stay spine leaves through every renaming.

**Completeness** (`basis_iff`). Two test trees over the same input may
differ in test order, omit tests on any path, and stop at different points.
Each has its own terminal request spines, whose arguments may use selected
payloads. They are valid-equal exactly when natively equal.
- Both trees are replayed into the duplicate-free union of their typed keys.
- `basis_keysOK`: that basis gives a path-distinct shared tree, from
  duplicate-freeness and injectivity of weakening.
- `ControlTree.spine_iff` then compares the two fills.

No semantic nonaliasing of distinct keys is assumed; only separated
environments are used.

Not covered: test keys on earlier test payloads, and tests between
different requests.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d}

/-- **Replay into the explicit basis, for arbitrary residuals.** -/
theorem basis_replay (T : TestTree Φ Δ Δ) (B : List (TKey Φ Δ)) (hnd : (B.map TKey.key).Nodup)
    (hpure : ∀ k ∈ B, IsPure pe k.key.op) (hT : T.TestsPure pe)
    (hcov : ∀ k ∈ T.keys, k ∈ B.map TKey.key) {C : Ty α} (F : T.Fill C) :
    ∃ G : (basisTree B (BoundCtx.Renaming.id Δ)).Fill C,
      Equiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) F) ((basisTree B (BoundCtx.Renaming.id Δ)).term G) C :=
  ⟨_, TestBasisProofs.basis_replay T B hnd hpure hT hcov F⟩

/-- **Replay into the explicit basis, with spine leaves.** -/
theorem basis_replay_spine (T : TestTree Φ Δ Δ) (B : List (TKey Φ Δ))
    (hnd : (B.map TKey.key).Nodup) (hpure : ∀ k ∈ B, IsPure pe k.key.op) (hT : T.TestsPure pe)
    (hcov : ∀ k ∈ T.keys, k ∈ B.map TKey.key) {C : Ty α} (F : T.SFill C) (hF : T.SpineOK pe F) :
    ∃ G : (basisTree B (BoundCtx.Renaming.id Δ)).SpineFill C,
      (basisTree B (BoundCtx.Renaming.id Δ)).SpineOK pe G ∧
      Equiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) (T.toFill F))
        ((basisTree B (BoundCtx.Renaming.id Δ)).spineTerm G) C :=
  TestBasisProofs.basis_replay_spine T B hnd hpure hT hcov F hF

/-- A duplicate-free basis of pure keys gives a path-distinct shared tree. -/
theorem basis_keysOK (B : List (TKey Φ Δ)) (hnd : (B.map TKey.key).Nodup)
    (hpure : ∀ k ∈ B, IsPure pe k.key.op) :
    (basisTree B (BoundCtx.Renaming.id Δ)).KeysOK pe .root :=
  TestBasisProofs.keysOK_basis B _ (fun _ _ h => h) [] .root rfl hnd (fun _ _ h => by cases h) hpure

/-- **Completeness for different test trees with spine leaves.** -/
theorem basis_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T T' : TestTree Φ Δ Δ) {C : Ty α}
    (F : T.SFill C) (F' : T'.SFill C) (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hF : T.SpineOK pe F) (hF' : T'.SpineOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) (T.toFill F))
        (T'.term (BoundCtx.Renaming.id Δ) (T'.toFill F')) C ↔
      ValidAt pe (T.derivation (BoundCtx.Renaming.id Δ) (T.toFill F))
        (T'.derivation (BoundCtx.Renaming.id Δ) (T'.toFill F')) :=
  TestBasisProofs.basis_iff hps T T' F F' hP hP' hF hF'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
