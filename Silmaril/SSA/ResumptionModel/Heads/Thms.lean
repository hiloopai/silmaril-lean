module

public import Silmaril.SSA.ResumptionModel.Heads.Defs
import Silmaril.Proofs.SSA.ResumptionModel.Heads

/-! # Reading the thread nodes reached by a cut -/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 Fml X Y Z T : Type u} [DecidableEq 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 T]
  {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem Head.map_id (e : Head 𝔸 Fml X Y) : Head.map (MulActionHom.id _) e = e := by
  apply Subtype.ext
  rcases e with ⟨(_ | _), h⟩ <;> rfl

theorem Head.map_comp (f : Arrow 𝔸 Y Z) (g : Arrow 𝔸 Z T) (e : Head 𝔸 Fml X Y) :
    Head.map (g.comp f) e = Head.map g (Head.map f e) := by
  apply Subtype.ext
  rcases e with ⟨(_ | _), h⟩ <;> rfl

theorem readEnd_smul (π : FinPerm 𝔸) (e : Tree.End 𝔸 Fml S X) :
    readEnd (π • e) = π • readEnd e :=
  Proofs.readEnd_smul π e

/-- An actual end, with all its continuations retained. -/
noncomputable def project : Arrow 𝔸 (Tree.End 𝔸 Fml S X) (Head 𝔸 Fml X (Threads 𝔸 Fml S X)) where
  toFun e := ⟨readEnd e, by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) e
    exact ⟨s, fun π hπ => by rw [← readEnd_smul, hs π hπ]⟩⟩
  map_smul' π e := Subtype.ext (readEnd_smul π e)

theorem readEnd_node {t : Threads 𝔸 Fml S X} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (h : t.1 = SSA.Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) :
    readEnd (.inr t) = .op k v (fun r => Tree.fs 𝔸 (κ r)) := by
  simp only [readEnd]
  rw [h]
  exact Tree.elim_node _ _ _ _ _

end Silmaril.SSA.ResumptionModel
