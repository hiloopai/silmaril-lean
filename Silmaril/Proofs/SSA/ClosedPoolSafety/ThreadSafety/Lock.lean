module

public import Silmaril.SSA.ClosedPoolSafety.ThreadSafety.Defs
import Silmaril.SSA.Krishnaswami.Thread.Held.Thms

/-! A witness for the support problem in the erased version of K3(i). -/

public section

universe u

namespace SSA.ClosedPoolSafety.Proofs

open Nom SepAlg Machine
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W)

theorem bareLock_counterexample (tot : Prop) (a : 𝔸) :
    Supports (∅ : Set 𝔸) (bareLock 𝔸 S) ∧
    M.SafeTot tot nameSem (fun _ => 0) (fun _ _ => Set.univ) (fun _ _ => ∅)
      {a} (bareLock 𝔸 S) emp ⊤ ∅ ∧
    ∀ Q Sp, ¬ M.SafeT tot nameSem (fun _ => 0) Q Sp ∅ (bareLock 𝔸 S) emp ⊤ ∅ := by
  have h : ∀ s : Set 𝔸, Supports s (bareLock 𝔸 S) := fun _ =>
    Tree.supports_op (fun _ _ => rfl)
  refine ⟨h ∅, ?_, ?_⟩
  · refine safeTot_newlock (Rf := a) (h _) (by rw [supp_name]) (Set.mem_singleton _)
      (join_emp emp) (fun _ => noHeld_emp) fun ℓ _ p' _ => ?_
    exact safeTot_ret (Tree.supports_ret_iff.2 fun π hπ => hπ ℓ (by simp)) (Set.mem_univ _)
  · intro Q Sp hs
    obtain ⟨f, _, _, hf, _⟩ := hs.unfold.newlock Tree.ret rfl
    rw [supp_name] at hf
    exact Finset.notMem_empty f (hf (Finset.mem_singleton_self _))

end SSA.ClosedPoolSafety.Proofs
