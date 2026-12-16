module

public import Silmaril.SSA.ResumptionModel.Heads.Defs

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 Fml X : Type u} [DecidableEq 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem readEnd_smul (π : FinPerm 𝔸) (e : Tree.End 𝔸 Fml S X) :
    readEnd (π • e) = π • readEnd e := by
  let z : RawHead 𝔸 Fml X (Threads 𝔸 Fml S X) := .op .stop .unit PEmpty.elim
  have fixed : z = π • z := by
    change z = z.rename π
    unfold z RawHead.rename
    congr 1
    funext r
    exact PEmpty.elim r
  cases e with
  | inl x => rfl
  | inr t =>
    change (π • t.1).elim (fun _ => z) readNode z = π • t.1.elim (fun _ => z) readNode z
    rcases t.1.cases with h | ⟨x, h⟩ | ⟨⟨k, v⟩, κ, h⟩
    · rw [h, Tree.smul_bot, Tree.elim_bot]
      exact fixed
    · rw [h, Tree.smul_ret, Tree.elim_ret, Tree.elim_ret]
      exact fixed
    · rw [h, Tree.smul_node_mk, Tree.elim_node, Tree.elim_node]
      cases k with
      | inl k => exact fixed
      | inr k =>
        change ThrKind.ArgF 𝔸 Fml k at v
        change ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X at κ
        exact congrArg (RawHead.op (X := X) k (π • v))
          (funext fun r => (Tree.smul_fs π (κ (π⁻¹ • r))).symm)

end Silmaril.SSA.ResumptionModel.Proofs
