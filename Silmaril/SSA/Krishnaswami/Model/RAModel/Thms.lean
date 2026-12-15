module

public import Silmaril.SSA.Krishnaswami.Model.RAModel.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.RAModel.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAModel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

open RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸]

namespace RA

omit [Infinite 𝔸] in
theorem supports_scA {s : Finset 𝔸} {σ : 𝔸 → Option 𝕍} (hσ : FunSupports (↑s : Set 𝔸) σ)
    (τ : 𝔸) : Supports (↑(insert τ s) : Set 𝔸) (scA (𝕍 := 𝕍) τ σ) :=
  proof_supports_scA hσ τ

end RA

/-! ## Triples on well-formed stores -/

/-- A triple of an action on the well-formed stores is a statement about the steps of the
machine from the part alone. -/
theorem raW_triple {a : (raSig 𝔸 𝕍).Act} {P : Set (WStore 𝔸 𝕍)}
    {Q : Set ((raSig 𝔸 𝕍).R a × WStore 𝔸 𝕍)} {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (H : ∀ x ∈ P, (raMachine 𝔸 𝕍).step a x.1 ≠ none ∧
      ∀ (O : Set (Res 𝔸 ((raSig 𝔸 𝕍).Ret a.kind × Store 𝔸 𝕍))) (B : Finset 𝔸)
        (b : (raSig 𝔸 𝕍).Ret a.kind) (h' : WStore 𝔸 𝕍),
        (raMachine 𝔸 𝕍).step a x.1 = some O → Res.mk B (b, h'.1) ∈ O → B ⊆ supp (b, h'.1) →
        Disjoint B (supp a) → Disjoint B (supp x.1) → (b, h') ∈ Q) :
    (raW 𝔸 𝕍).Triple (Tree.op a) P Q :=
  proof_raW_triple hQ H

/-- `read(τ, x)` at a store that is a heap for `τ`: the value of the heap. -/
theorem raW_triple_read {τ x : 𝔸} {σ : 𝔸 → Option 𝕍} {v : 𝕍} (hx : σ x = some v) :
    (raW 𝔸 𝕍).Triple (Tree.op (⟨RKind.read, (τ, x)⟩ : (raSig 𝔸 𝕍).Act)) (scA τ σ)
      {q | q.1 = v ∧ q.2 ∈ scA τ σ} :=
  proof_raW_triple_read hx

/-- `write(τ, x, v)` at a store that is a heap for `τ`: the heap with `v` at `x`. -/
theorem raW_triple_write {τ x : 𝔸} {σ : 𝔸 → Option 𝕍} (v : 𝕍) (hx : σ x ≠ none) :
    (raW 𝔸 𝕍).Triple (Tree.op (⟨RKind.write, (τ, x, v)⟩ : (raSig 𝔸 𝕍).Act)) (scA τ σ)
      {q | q.2 ∈ scA τ (upd σ x (some v))} :=
  proof_raW_triple_write v hx

/-- `cas(τ, x, v, v')` at a store that is a heap for `τ`: it compares with the value of the heap,
and writes as a heap does.  This is `Current` for `cas`. -/
theorem raW_triple_cas {τ x : 𝔸} {σ : 𝔸 → Option 𝕍} {u : 𝕍} (v v' : 𝕍) (hx : σ x = some u) :
    (raW 𝔸 𝕍).Triple (Tree.op (⟨RKind.cas, (τ, x, v, v')⟩ : (raSig 𝔸 𝕍).Act)) (scA τ σ)
      {q | (q.1 = false ∧ u ≠ v ∧ q.2 ∈ scA τ σ) ∨
        (q.1 = true ∧ u = v ∧ q.2 ∈ scA τ (upd σ x (some v')))} :=
  proof_raW_triple_cas v v' hx

/-- `alloc(τ, v)` at a store that is a heap for `τ`: the heap with `v` at the new location. -/
theorem raW_triple_alloc {τ : 𝔸} {σ : 𝔸 → Option 𝕍} (v : 𝕍) :
    (raW 𝔸 𝕍).Triple (Tree.op (⟨RKind.alloc, (τ, v)⟩ : (raSig 𝔸 𝕍).Act)) (scA τ σ)
      {q | q.2 ∈ scA τ (upd σ q.1 (some v))} :=
  proof_raW_triple_alloc v

/-- `join(l, τ)`, from a store that is `σ₁` for `τ` beside one that is `σ₂` for `l`: the store is both
heaps for `l`.  The view of `l` after it is current for the locations of both. -/
theorem raW_triple_sync {τ l : 𝔸} {σ₁ σ₂ : 𝔸 → Option 𝕍} :
    (raW 𝔸 𝕍).Triple (Tree.op (⟨RKind.join, (l, τ)⟩ : (raSig 𝔸 𝕍).Act))
      (star (scA τ σ₁) (scA l σ₂)) {q | q.2 ∈ scA l (hunion σ₁ σ₂)} :=
  proof_raW_triple_sync

/-- `fork(l)`, from a store that is two heaps for `l`: a store that is the first heap for the new
name, beside one that is the second for `l`.  The new view is current for the first heap. -/
theorem raW_triple_unsync {l : 𝔸} {σ₁ σ₂ : 𝔸 → Option 𝕍}
    (hsep : ∀ y, σ₁ y = none ∨ σ₂ y = none) :
    (raW 𝔸 𝕍).Triple (Tree.op (⟨RKind.fork, l⟩ : (raSig 𝔸 𝕍).Act)) (scA l (hunion σ₁ σ₂))
      {q | q.2 ∈ star (scA q.1 σ₁) (scA l σ₂)} :=
  proof_raW_triple_unsync hsep

end SSA
