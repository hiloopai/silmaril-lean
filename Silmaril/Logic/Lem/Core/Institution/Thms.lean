module

public import Silmaril.Logic.Lem.Core.Institution.Defs
public import Silmaril.Logic.Lem.Core.ToHOL.Thms

/-! # Soundness for universally closed Boolean assertions -/

@[expose] public section

namespace Silmaril.Logic.Lem.Core

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d}

def Term.close (t : Term F Γ .bool) : Sentence F := ⟨n, d, Γ, t⟩

/-- The hypotheses and conclusion of the HOL certificate share a context.
Each hypothesis is universally closed in the source institution. -/
theorem ToHOL.entails_of_proves {ps : List (Term F Γ .bool)} {q : Term F Γ .bool}
    (proof : HOL.Proves (ctx F Γ) (ps.map fun p => term p.erase) (term q.erase)) :
    Silmaril.Inst.Institution.Entails institution (S := F)
      {p | p ∈ ps.map Term.close} q.close := by
  intro M h δ ρ
  apply ToHOL.sound proof M δ ρ
  exact fun p hp => h p.close (List.mem_map_of_mem hp) δ ρ

/-- Adding fresh, unconstrained declarations is conservative. Pointed
carriers supply a total interpretation for the additional symbols. -/
theorem entails_left_iff (G : Fragment) (ps : Set (Sentence F)) (q : Sentence F) :
    Silmaril.Inst.Institution.Entails institution (S := F) ps q ↔
    Silmaril.Inst.Institution.Entails institution (S := F.sum G)
      (Sentence.map Hom.left '' ps) (q.map Hom.left) := by
  let N : Model G := fun s _ δ => (s.body.denote δ).point
  exact (plain.corridor (Hom.left (F := F) (G := G))).entails_map_iff
    (fun M => ⟨Model.sum M N, rfl⟩) ps q

end Silmaril.Logic.Lem.Core
