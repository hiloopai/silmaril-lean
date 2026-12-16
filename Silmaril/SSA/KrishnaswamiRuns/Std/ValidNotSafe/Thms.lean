module

public import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Std.ValidNotSafe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/ValidNotSafe.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem supports_readRet {s : Set 𝔸} {l : 𝔸} (hl : l ∈ s) : Supports s (readRet l) :=
  proof_supports_readRet hl

theorem supports_n5 {s : Set 𝔸} {l : 𝔸} (hl : l ∈ s) : Supports s (n5 l) :=
  proof_supports_n5 hl

/-- The outcomes of `read(l)` in the machine of threads, at a heap with `l ↦ v`. -/
theorem mt_read_iff {l : 𝔸} {v b : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} (e : w.val l = some v) :
    (modelD16 𝔸).Mt.ActStep ⟨.inl SEOpD16.read, l⟩ w B b w' ↔ B = ∅ ∧ b = v ∧ w' = w :=
  proof_mt_read_iff e

/-- `let x = read(l); ret ()` is safe with `l ↦ v`, for a postcondition that has `l ↦ v`. -/
theorem readRet_safeD {l : 𝔸} {v : Val 𝔸} {D : Finset 𝔸} (hl : l ∈ D)
    {Q : Finset 𝔸 → Set (PUnit.{1} × Part 𝔸 (Heap 𝔸) (Fml 𝔸))}
    {Sp : Finset 𝔸 → Set (Part 𝔸 (Heap 𝔸) (Fml 𝔸))}
    (hQ : ∀ D', (PUnit.unit, statePart (Heap.single l v)) ∈ Q D') :
    (modelD16 𝔸).Mt.SafeDRev (thrD16 𝔸).sem Q Sp D (readRet l) (statePart (Heap.single l v)) :=
  proof_readRet_safeD hl hQ

/-- `let x = read(l); ret ()` is not safe with `l ↦ v` for the exit `l ↦ 0`, if `v` is not `0`. -/
theorem readRet_not_safeD {l : 𝔸} {v : Val 𝔸} (hv : v ≠ Val.num 0) (D : Finset 𝔸)
    {Sp : Finset 𝔸 → Set (Part 𝔸 (Heap 𝔸) (Fml 𝔸))} :
    ¬ (modelD16 𝔸).Mt.SafeDRev (thrD16 𝔸).sem (n5Post l) Sp D (readRet l)
      (statePart (Heap.single l v)) :=
  proof_readRet_not_safeD hv D

/-- **(H4), (N5): `r` is valid on runs** with `l ↦ 0`, for the exit `l ↦ 0`. -/
theorem n5_validRuns {l : 𝔸} {D : Finset 𝔸} (hl : l ∈ D) :
    Pool.ValidRuns (modelD16 𝔸).Mt (thrD16 𝔸).sem (n5Post l) (fun _ => ∅) D (n5 l)
      (statePart (Heap.single l (Val.num 0))) :=
  proof_n5_validRuns hl

/-- **(H4), (N5): `r` is not safe** with `l ↦ 0` for the exit `l ↦ 0`, whatever names are known. -/
theorem n5_not_safeD (l : 𝔸) (D : Finset 𝔸) :
    ¬ (modelD16 𝔸).Mt.SafeDRev (thrD16 𝔸).sem (n5Post l) (fun _ => ∅) D (n5 l)
      (statePart (Heap.single l (Val.num 0))) :=
  Pool.fjThen_not_safeD (p₁ := statePart (Heap.single l (Val.num 1)))
    (Body.mem_sem_ptAny.2 ⟨_, rfl⟩) (Body.mem_sem_ptAny.2 ⟨_, rfl⟩)
    fun D' => readRet_not_safeD (fun h => by cases h) D'

theorem supports_n7 (n : ℕ) (s : Set 𝔸) : Supports s (n7 (𝔸 := 𝔸) (Val.num n)) :=
  Pool.supports_fjBot (fun _ _ => rfl) (fun _ _ => rfl)

/-- **(N7): the two trees are equal** in the order of pools, at `emp`: no run passes the `join`. -/
theorem n7_equivS (D : Finset 𝔸) :
    Pool.EquivSRev (modelD16 𝔸).Mt (thrD16 𝔸).sem (fun _ => ∅) D (n7 (Val.num 1)) (n7 (Val.num 0)) emp :=
  Pool.fjBot_equivS_fjBot Heap.w1 (ModelD16.mt_equivariant equivariantD16) (thrD16 𝔸).sem_smul
    (thr_preciseD16 _) (Body.mem_sem_emp.2 rfl) (supports_n7 1 _) (supports_n7 0 _)

/-- **(N7): the tree with `ret 0` is safe** at `emp`, for "the result is `0`". -/
theorem n7_zero_safeD (D : Finset 𝔸) :
    (modelD16 𝔸).Mt.SafeDRev (thrD16 𝔸).sem n7Post (fun _ => ∅) D (n7 (Val.num 0)) emp :=
  Pool.fjBot_safeD (thr_preciseD16 _) (Body.mem_sem_emp.2 rfl) (supports_n7 0 _) fun _ _ _ => rfl

/-- **(N7): the tree with `ret 1` is valid on runs** at `emp`, for "the result is `0`". -/
theorem n7_validRuns (D : Finset 𝔸) :
    Pool.ValidRuns (modelD16 𝔸).Mt (thrD16 𝔸).sem n7Post (fun _ => ∅) D (n7 (Val.num 1)) emp :=
  Pool.fjBot_validRuns Heap.w1 (ModelD16.mt_equivariant equivariantD16) (thrD16 𝔸).sem_smul
    (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ _ _ _ h => h) (thr_preciseD16 _)
    (Body.mem_sem_emp.2 rfl) (supports_n7 1 _)

/-- **(N7): the tree with `ret 1` is not safe** at `emp` for "the result is `0`", whatever names are known.
Every formula in it has one part. -/
theorem n7_not_safeD (D : Finset 𝔸) :
    ¬ (modelD16 𝔸).Mt.SafeDRev (thrD16 𝔸).sem n7Post (fun _ => ∅) D (n7 (Val.num 1)) emp :=
  Pool.fjBot_not_safeD (Body.mem_sem_emp.2 rfl) fun _ h => by cases h

end

end Std

end SSA
