module

public import Silmaril.SSA.RecordObstruction.Thms

public section

namespace SSA.RecordBasis.Proofs

open Ref Nom SepAlg SSA.Std RecordObstruction Relation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {A : sig.Ty}

theorem path_smul (P : Assn (model N) Γ) (π : FinPerm N) {γ : (model N).env Γ} {p q : Heap N}
    (h : ReflTransGen (Edge (P.sat γ)) p q) :
    ReflTransGen (Edge (P.sat (π • γ))) (π • p) (π • q) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨a, b, _, _, _, j, k⟩ := e
    exact ih.tail ⟨P.smul_mem π _ _ a, P.smul_mem π _ _ b, _, _, _,
      NomSepAlg.join_smul π j, NomSepAlg.join_smul π k⟩

end SSA.RecordBasis.Proofs
