module

public import Silmaril.SSA.SeparationComparison.RA.Defs
import Silmaril.Proofs.SSA.SeparationComparison.Effects
import Silmaril.Proofs.SSA.SeparationComparison.Stores

/-! Silmaril companion results for Neel Krishnaswami's *ssa-v2*,
`notes/lab-assertions-par.md` §9. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison
open Nom SepAlg Machine RA
open scoped Pointwise

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 𝕍]

/-- A nonfaulting read tree can violate both effect predicates, even with identical payloads. -/
theorem read_effects {τ x : 𝔸} (hne : τ ≠ x) (v : 𝕍) :
    let a : (raSig 𝔸 𝕍).Act := ⟨RKind.read, (τ, x)⟩
    let M := raMachine 𝔸 𝕍
    ∃ w, M.step a w ≠ none ∧ ¬ M.Det (Tree.op a) {w} ∧ ¬ M.Ro (Tree.op a) {w} :=
  Proofs.read_effects hne v

/-- Copying a view cell is deterministic modulo the bound name of the new cell. -/
theorem fork_det (τ : 𝔸) :
    let a : (raSig 𝔸 𝕍).Act := ⟨RKind.fork, τ⟩
    (raMachine 𝔸 𝕍).Det (Tree.op a) {h | ∃ V, h.val τ = some (.view V)} :=
  Proofs.fork_det τ

/-- Merging two distinct owned view cells is deterministic in every frame. -/
theorem join_det {τ τ' : 𝔸} (hn : τ ≠ τ') :
    let a : (raSig 𝔸 𝕍).Act := ⟨RKind.join, (τ, τ')⟩
    (raMachine 𝔸 𝕍).Det (Tree.op a) {h | ∃ V U, h.val τ = some (.view V) ∧ h.val τ' = some (.view U)} :=
  Proofs.join_det hn

/-- Freshening part of a raw RA store preserves disjointness. -/
theorem raw_w2 : NomSepAlg.W2 𝔸 (Store 𝔸 𝕍) :=
  Proofs.raw_w2

omit [Infinite 𝔸] in
/-- A raw union is well formed precisely when both halves and all cross references fit. -/
theorem wf_join_iff {p w v : Store 𝔸 𝕍} (j : Join p w v) :
    WF v ↔ WF p ∧ WF w ∧ Cross p w ∧ Cross w p :=
  Proofs.wf_join_iff j

/-- Freshening preserves compatibility of well-formed stores initialized at timestamp zero. -/
theorem initialized_w2 (p w : WStore 𝔸 𝕍) (π : FinPerm 𝔸) (C C' : Finset 𝔸)
    (zp : HasZero p.1) (zw : HasZero w.1) (fit : ∃ v, Join w p v)
    (hd : Disjoint C' (supp p ∪ supp w)) (hc : ∀ a ∈ C, π a ∈ C')
    (hc' : ∀ a ∈ C', π a ∈ C) (fix : ∀ a, a ∉ C → a ∉ C' → π a = a) :
    ∃ v, Join w (π • p) v :=
  Proofs.initialized_w2 p w π C C' zp zw fit hd hc hc' fix

/-- A history starting at one can invalidate (W2) in the well-formed subalgebra. -/
theorem not_wstore_w2 (τ x : 𝔸) (hn : τ ≠ x) (v : 𝕍) :
    ¬ NomSepAlg.W2 𝔸 (WStore 𝔸 𝕍) :=
  Proofs.not_wstore_w2 τ x hn v

end SSA.SeparationComparison
