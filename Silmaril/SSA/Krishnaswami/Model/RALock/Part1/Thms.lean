module

public import Silmaril.SSA.Krishnaswami.Model.RALock.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.RALock.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RALock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

theorem pm_fix {π : FinPerm 𝔸} {s : Finset 𝔸} {σ : 𝔸 → Option 𝕍}
    (hσ : FunSupports (↑s : Set 𝔸) σ) (hπ : ∀ a ∈ (↑s : Set 𝔸), π a = a) : pm π σ = σ :=
  proof_pm_fix hσ hπ

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] in
/-- Two parts of a store that are heaps with the same locations, for the same view cell, are
the same. -/
theorem SC.val_eq {p₁ p₂ w : Store 𝔸 𝕍} {l : 𝔸} {σ σ' : 𝔸 → Option 𝕍} (h₁ : SC p₁ l σ)
    (h₂ : SC p₂ l σ') (hd : ∀ y, σ y = none ↔ σ' y = none)
    (le₁ : ∀ a c, p₁.val a = some c → w.val a = some c)
    (le₂ : ∀ a c, p₂.val a = some c → w.val a = some c) (a : 𝔸) : p₁.val a = p₂.val a :=
  SC.proof_val_eq h₁ h₂ hd le₁ le₂ a

/-- The invariant "the lock guards the location `x`": the heaps whose one location is `x`. -/
def cellInv (x : 𝔸) : HInv 𝔸 𝕍 where
  pred σ := ∀ y, σ y ≠ none ↔ y = x
  s := {x}
  smul := by exact proof_cellInv_smul x
  dom σ σ' hσ hσ' y := by
    rw [← not_iff_not]
    exact (hσ y).trans (hσ' y).symm

variable [Infinite 𝔸] {Srt : Type} {El : Srt → Type} [∀ s, Nominal 𝔸 (El s)]

theorem viewSat_smul (I : HInv 𝔸 𝕍) (l : 𝔸) {s : Srt} (e : El s) {ρ : FinPerm 𝔸}
    (hρ : ∀ n ∈ (↑(insert l I.s ∪ supp e) : Set 𝔸), ρ n = n) {a : El s} {p : WStore 𝔸 𝕍}
    (hp : p ∈ viewSat I l e a) : ρ • p ∈ viewSat I l e (ρ • a) :=
  proof_viewSat_smul I l e hρ hp

/-- The family of a lock that holds the view cell `l` and a heap of the invariant. -/
def viewLock (I : HInv 𝔸 𝕍) (l : 𝔸) (s : Srt) (e : El s) : Fam 𝔸 (El s) (WStore 𝔸 𝕍) where
  sat := viewSat I l e
  fs := ⟨insert l I.s ∪ supp e, by exact proof_viewSat_supports I l e⟩

theorem viewLock_one (I : HInv 𝔸 𝕍) (l : 𝔸) (s : Srt) (e : El s) (a : El s)
    (p : WStore 𝔸 𝕍) (hp : p ∈ (viewLock I l s e).sat a) : a = e := hp.1

end RA

open RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] {Srt : Type}
  {El : Srt → Type} [∀ s, Nominal 𝔸 (El s)] {X : Type} [Nominal 𝔸 X]

theorem raLockM_equivariant : (raLockM 𝔸 𝕍 El).Equivariant :=
  Machine.withTake_equivariant (Machine.withGhost_equivariant raW_equivariant)

/-- A triple of an action of the memory holds in the machine of the threads. -/
theorem raLockM_triple {a : (raSig 𝔸 𝕍).Act} {P : Set (WStore 𝔸 𝕍)}
    {Q : Set ((raSig 𝔸 𝕍).Ret a.kind × WStore 𝔸 𝕍)}
    (hT : (raW 𝔸 𝕍).Triple (Tree.op a) P Q) : (raLockM 𝔸 𝕍 El).Triple (memOp El a) P Q :=
  Machine.Triple.withTake (Machine.Triple.withGhost hT)

theorem exists_supports_memOp (a : (raSig 𝔸 𝕍).Act) :
    ∃ t : Finset 𝔸, Supports (↑t : Set 𝔸) (memOp El a) :=
  ⟨_, Tree.supports_op (supp_supports _)⟩

omit [Infinite 𝔸] in
theorem supports_unsyncPost {s₁ s₂ : Finset 𝔸} {σ₁ σ₂ : 𝔸 → Option 𝕍}
    (hs₁ : FunSupports (↑s₁ : Set 𝔸) σ₁) (hs₂ : FunSupports (↑s₂ : Set 𝔸) σ₂) (l : 𝔸) :
    Supports (↑(s₁ ∪ insert l s₂) : Set 𝔸)
      {q : 𝔸 × WStore 𝔸 𝕍 | q.2 ∈ star (scA q.1 σ₁) (scA l σ₂)} :=
  proof_supports_unsyncPost hs₁ hs₂ l

namespace RA

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem pm_hunion (π : FinPerm 𝔸) (σ₁ σ₂ : 𝔸 → Option 𝕍) :
    pm π (hunion σ₁ σ₂) = hunion (pm π σ₁) (pm π σ₂) :=
  funext fun y => by
    show π • ((σ₁ (π⁻¹ y)).or (σ₂ (π⁻¹ y))) = (π • σ₁ (π⁻¹ y)).or (π • σ₂ (π⁻¹ y))
    cases σ₁ (π⁻¹ y) <;> rfl

omit [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem upd_hunion_right {σ₁ σ₂ : 𝔸 → Option 𝕍} {x : 𝔸} (hx : σ₁ x = none) (o : Option 𝕍) :
    upd (hunion σ₁ σ₂) x o = hunion σ₁ (upd σ₂ x o) :=
  proof_upd_hunion_right hx o

end RA

end SSA
