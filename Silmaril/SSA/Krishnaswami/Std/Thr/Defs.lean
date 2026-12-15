module

public import Silmaril.SSA.Krishnaswami.Std.Thr.Body.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Std.Thr.Body

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Thr.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

variable {𝔸 : Type}

namespace Body

variable [DecidableEq 𝔸]

theorem smul_eq_self {π : FinPerm 𝔸} : (φ : Body 𝔸) → (∀ a ∈ φ.names, π a = a) → π • φ = φ :=
  proof_smul_eq_self

omit [DecidableEq 𝔸] in
theorem one_smul' : (φ : Body 𝔸) → (1 : FinPerm 𝔸) • φ = φ :=
  proof_one_smul'

omit [DecidableEq 𝔸] in
theorem mul_smul' (π σ : FinPerm 𝔸) : (φ : Body 𝔸) → (π * σ) • φ = π • σ • φ :=
  proof_mul_smul' π σ

instance : Nominal 𝔸 (Body 𝔸) where
  one_smul := one_smul'
  mul_smul := mul_smul'
  exists_supports φ := ⟨φ.names, fun _ hπ => smul_eq_self φ fun a ha => hπ a (Finset.mem_coe.2 ha)⟩

end Body

namespace Fml

instance : SMul (FinPerm 𝔸) (Fml 𝔸) := ⟨fun π φ => ⟨π • φ.body, φ.lv⟩⟩

instance [DecidableEq 𝔸] : Nominal 𝔸 (Fml 𝔸) where
  one_smul φ := Fml.ext (one_smul _ φ.body) rfl
  mul_smul π σ φ := Fml.ext (mul_smul π σ φ.body) rfl
  exists_supports φ := by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) φ.body
    exact ⟨s, fun π hπ => Fml.ext (hs π hπ) rfl⟩

instance : Nonempty (Fml 𝔸) := ⟨⟨.emp, 0⟩⟩

end Fml

variable [DecidableEq 𝔸] [Infinite 𝔸]

/-- The part with the state `h` and no token. -/
def statePart (h : Heap 𝔸) : Part 𝔸 (Heap 𝔸) (Fml 𝔸) := (h, FMap.empty, FMap.empty, FMap.empty)

/-- The cell of `lock_q(ℓ, (R, n))`. -/
def lockCell (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (R : Body 𝔸) (n : ℕ) : LCell (Fml 𝔸) :=
  ⟨q, false, ⟨R, n⟩, hq, hq'⟩

/-- The meaning of a formula, without its level: a set of parts. -/
def Body.sem : Body 𝔸 → Set (Part 𝔸 (Heap 𝔸) (Fml 𝔸))
  | .emp => {SepAlg.emp}
  | .pt l v => {statePart (Heap.single l v)}
  | .ptAny l => {p | ∃ v, p = statePart (Heap.single l v)}
  | .star φ ψ => SepAlg.star φ.sem ψ.sem
  | .lock q hq hq' ℓ R n => {SSA.cell (Heap 𝔸) ℓ (lockCell q hq hq' R n)}
  | .hdl a Q n => {SSA.hdl (Heap 𝔸) a ⟨Q, n⟩}

/-- The meaning of a formula. -/
def Fml.sem (φ : Fml 𝔸) : Set (Part 𝔸 (Heap 𝔸) (Fml 𝔸)) := φ.body.sem

end Std

end SSA
