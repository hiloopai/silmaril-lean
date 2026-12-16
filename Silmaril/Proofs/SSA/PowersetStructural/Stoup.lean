module

public import Silmaril.SSA.PowersetStructural.Defs

/-! # Composition of finite powerset equations

New proofs of S4 in Neel Krishnaswami's *ssa-v2*. See
`NOTICES/KrishnaswamiSSA`. The intermediate refinement comes from
the contract transformer, including at a feedback label.
-/

public section

namespace Silmaril.SSA.PowersetStructural.Proofs

open _root_.SSA AssertionPowerset PowersetC1.Finite PowersetNormal PowersetFrame
open _root_.SSA.SepAlg

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S} {I : Type}
    {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} {r s : LTm S Γ M P} {u v : Lbl S Γ L M}
    {U : Pred C I Γ P} {K : Pred C I Γ (.lab M)} {Q : Pred C I Γ (.lab L)}
    {Ax : Leaves.{0} C} {effects : Bool}

theorem need_ssubst (r : LTm S Γ M P) (u : Lbl S Γ L M) (Q : Pred C I Γ (.lab L)) :
    need C (r.ssubst u) Q = need C r (need C u Q) := by
  funext i γ x
  unfold need Spec.need
  rw [Spec.eval_ssubst]
  rfl

theorem normal_ssubst_iff (G : Ghosts C) :
    Normal C (r.ssubst u) U Q ↔ Normal C r U (need C u Q) := by
  rw [normal_iff_need G, normal_iff_need G, need_ssubst]

theorem typing_ssubst_iff (G : Ghosts C) :
    Typing C (r.ssubst u) U Q ↔ ∃ K, Typing C r U K ∧ Typing C u K Q := by
  constructor
  · intro d
    have h := (normal_ssubst_iff G).mp ((finite_iff_normal G).mp d)
    exact ⟨need C u Q, h.typing, ((normal_iff_need G).mpr le_rfl).typing⟩
  · rintro ⟨K, d, h⟩
    exact (typing_eq G (Spec.plain_lab (.slet_beta u r))).mp (.slet h d)

-- Forget the equations when extracting typing premises. Even arbitrary
-- signature leaves are introduced with two typings. No soundness premise
-- for these leaves is needed at any stage.
theorem free_endpoints (G : Ghosts C) (e : Free C Ax effects r s U K) :
    Normal C r U K ∧ Normal C s U K := by
  let A : C.Schemas := fun _ _ _ => True
  have ok : ∀ {I Γ L} (a b : Reg S Γ L) (W : Pred C I Γ .reg) R,
      Ax a b W R → fromSchemas C A a b W R := by
    intro _ _ _ _ _ _ _ _ _ _
    exact ⟨Set.univ, trivial, fun w _ => ⟨w, emp, trivial, trivial, join_emp w⟩⟩
  have h := fun i γ x => Spec.eqder_typed (e.specialize ok i γ x)
  exact ⟨(normal_iff_need G).mpr (fun i γ x => Spec.der_need (h i γ x).1),
    (normal_iff_need G).mpr (fun i γ x => Spec.der_need (h i γ x).2)⟩

theorem free_ssubst (G : Ghosts C) (body : Free C Ax effects r s U K)
    (labels : Free C Ax effects u v K Q) : Free C Ax effects (r.ssubst u) (s.ssubst v) U Q := by
  have h := Free.slet labels body
  obtain ⟨a, b⟩ := free_endpoints G h
  have l := Spec.Plain.slet_beta u r
  have t := Spec.Plain.slet_beta v s
  exact .trans (.symm (.plain l a ((normal_eq G (Spec.plain_lab l)).mp a)))
    (.trans h (.plain t b ((normal_eq G (Spec.plain_lab t)).mp b)))

theorem proof_ssubst (G : Ghosts C) (body : Proof C Ax r s U K) (labels : Proof C Ax u v K Q) :
    Proof C Ax (r.ssubst u) (s.ssubst v) U Q := by
  have h := Proof.slet labels body
  obtain ⟨a, b⟩ := endpoints h
  have l := Spec.Plain.slet_beta u r
  have t := Spec.Plain.slet_beta v s
  exact .trans (.symm (.plain l a ((typing_eq G (Spec.plain_lab l)).mp a)))
    (.trans h (.plain t b ((typing_eq G (Spec.plain_lab t)).mp b)))

end Silmaril.SSA.PowersetStructural.Proofs
