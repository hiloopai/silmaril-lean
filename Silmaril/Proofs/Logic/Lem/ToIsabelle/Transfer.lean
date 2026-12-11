module

public import Silmaril.Logic.Lem.ToIsabelle.Institution

public section

namespace Silmaril.Logic.Lem.ToIsabelle.Proofs

open Core Isabelle

variable {F : Fragment} {n d k : Nat} {Γ : Ctx n d} {q : Term F Γ .bool}
  {L : Frame F n} {ι : Type} {depth : ι → Nat} {γ : ∀ i, Ctx n (depth i)}
  {ps : ∀ i, Term F (γ i) .bool} {offset : ι → Nat}

theorem entails_of_room (hp : ∀ i, L.Fits (offset i) (ps i)) (hq : L.Fits k q)
    (e : ((rooms.{0} Isabelle.HOL.axioms).obj L.sig).Entails
      (Set.range fun i => (hp i).sentence) hq.sentence) :
    (Core.plain.room F).Entails (Set.range fun i => (ps i).close) q.close := by
  intro M h δ
  apply (hq.valid_iff M.terms δ).mp
  apply e (Isabelle.HOL.model (L.model M.terms δ))
  rintro _ ⟨i, rfl⟩
  exact ((hp i).valid_iff M.terms δ).mpr (h _ ⟨i, rfl⟩ δ)

end Silmaril.Logic.Lem.ToIsabelle.Proofs
