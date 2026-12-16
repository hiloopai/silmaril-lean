module

public import Silmaril.SSA.Refinement.OpenLock.Defs
import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawAcquire.Thms
import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Acquire

/-! Both comparisons hold with the original four observations, on safe trees. -/

public section

namespace SSA.Refinement.OpenLock.Proofs

universe u
open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {K H D : Finset A} {R : F} {ℓ m t : A} {sem : F → Set (Part A W F)}

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {E : Pool.Env A W F X}
  {T : Tbl A W F} {p g g' : Part A W F} {r : Tree (thrSigF A F S).R X}
variable [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {x : X} {Sp : Finset A → Set (Part A W F)}

omit [Infinite A] in
private theorem support_acquire (hl : ℓ ∈ D) (hr : Supports (↑D : Set A) r) :
    Supports (↑D : Set A) (acquireN ℓ r) := by
  intro π fix
  unfold acquireN
  rw [Tree.smul_node, hr π fix]
  change acquireN (π ℓ) r = acquireN ℓ r
  rw [fix ℓ hl]

omit [Infinite A] in
private theorem support_release (hl : ℓ ∈ D) (hr : Supports (↑D : Set A) r) :
    Supports (↑D : Set A) (releaseN ℓ r) := by
  intro π fix
  unfold releaseN
  rw [Tree.smul_node, hr π fix]
  change releaseN (π ℓ) r = releaseN ℓ r
  rw [fix ℓ hl]

private theorem support_return (hx : supp x ⊆ D) :
    Supports (↑D : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) := by
  intro π fix
  rw [Tree.smul_ret, supports_iff_supp.mpr hx π fix]

private theorem pair_safe (hl : ℓ ∈ D) (hm : m ∈ D) (hx : supp x ⊆ D)
    (ne : ℓ ≠ m) :
    M.SafeDRev sem (fun _ => Set.univ) Sp D (pair ℓ m (Tree.ret x)) (shares W {ℓ, m} ∅ R) := by
  have ret := support_return (F := F) (S := S) hx
  have second := support_acquire hm ret
  apply Machine.safeD_acquireRev (support_acquire hl second) (cl := half false R) rfl
    (split_free (by simp) (by simp))
  intro v _ p₁ p' j j'
  have held : p₁ = shares W {ℓ, m} {ℓ} R := join_func j (split_held (by simp))
  have free := split_free (W := W) (R := R) (K := {ℓ, m}) (H := {ℓ})
    (ℓ := m) (by simp) (by simp [ne.symm])
  rw [held] at j'
  obtain ⟨_, _, keep⟩ := join_assoc (join_comm free) j'
  apply Machine.safeD_acquireRev (second.mono (by simp)) (cl := half false R) rfl (join_comm keep)
  intro v _ _ _ _ _
  exact Machine.safeD_retRev (ret.mono (by simp)) (Set.mem_univ _)

theorem pair_old (hl : ℓ ∈ D) (hm : m ∈ D) (hx : supp x ⊆ D)
    (ne : ℓ ≠ m) :
    EquivSRev M sem Sp D (pair ℓ m (Tree.ret x)) (pair m ℓ (Tree.ret x)) (shares W {ℓ, m} ∅ R) := by
  have rev := pair_safe (M := M) (sem := sem) (R := R) (Sp := Sp) hm hl hx ne.symm
  rw [Finset.pair_comm m ℓ] at rev
  exact EquivSRev.acquire_acquire (pair_safe hl hm hx ne) rev

theorem single_old (pr : Precise sem R) (hl : ℓ ∈ D) (hx : supp x ⊆ D) :
    LeSRev M sem Sp D (acquireN ℓ (releaseN ℓ (Tree.ret x))) (Tree.ret x) (shares W {ℓ} ∅ R) := by
  have ret := support_return (F := F) (S := S) hx
  have second := support_release hl ret
  apply LeSRev.acquire_release _ (Machine.safeD_retRev ret (Set.mem_univ _))
  apply Machine.safeD_acquireRev (support_acquire hl second) (cl := half false R) rfl
    (split_free (by simp) (by simp))
  intro v hv _ _ j j'
  obtain ⟨a, ja, rest⟩ := join_assoc (join_comm j) j'
  exact Machine.safeD_releaseRev (second.mono (by simp)) (cl := half true R) rfl pr
    (join_comm rest) hv (join_comm ja)
    (fun _ _ => Machine.safeD_retRev (ret.mono (by simp)) (Set.mem_univ _))

end SSA.Refinement.OpenLock.Proofs
