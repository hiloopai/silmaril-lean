module

public import Silmaril.SSA.PowersetStructural.Defs
import Silmaril.Proofs.SSA.PowersetStructural.Stoup

/-! # Finite structural rules for Neel Krishnaswami's powerset SSA

New Silmaril proofs about `notes/lab-assertions-powerset.md` §7.1.
See `NOTICES/KrishnaswamiSSA` for attribution and revision.
-/

public section

namespace Silmaril.SSA.PowersetStructural

open _root_.SSA AssertionPowerset PowersetC1.Finite PowersetNormal PowersetFrame

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S} {I : Type}
    {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} {r s : LTm S Γ M P} {u v : Lbl S Γ L M}
    {U : Pred C I Γ P} {K : Pred C I Γ (.lab M)} {Q : Pred C I Γ (.lab L)}
    {Ax : Leaves.{0} C} {effects : Bool}

/-! ## S4. Substitution for the stoup -/

/-- The contract transformer of the inserted label gives a single
intermediate refinement for all environments and logical parameters. -/
theorem need_ssubst (r : LTm S Γ M P) (u : Lbl S Γ L M) (Q : Pred C I Γ (.lab L)) :
    need C (r.ssubst u) Q = need C r (need C u Q) :=
  Proofs.need_ssubst r u Q

/-- Normal typing at the largest intermediate domain. -/
theorem normal_ssubst_iff (G : Ghosts C) :
    Normal C (r.ssubst u) U Q ↔ Normal C r U (need C u Q) :=
  Proofs.normal_ssubst_iff G

/-- Finite substitution and splitting, for regions and labels. -/
theorem typing_ssubst_iff (G : Ghosts C) :
    Typing C (r.ssubst u) U Q ↔ ∃ K, Typing C r U K ∧ Typing C u K Q :=
  Proofs.typing_ssubst_iff G

/-- The receiving and inserted typings may both use structural framing. -/
theorem typing_ssubst (G : Ghosts C) (body : Typing C r U K) (label : Typing C u K Q) :
    Typing C (r.ssubst u) U Q :=
  (typing_ssubst_iff G).mpr ⟨K, body, label⟩

/-- S4 for two varying terms, in one finite proof with the original
signature leaves. Neither substitution nor frame closure is needed. -/
theorem proof_ssubst (G : Ghosts C) (body : Proof C Ax r s U K) (labels : Proof C Ax u v K Q) :
    Proof C Ax (r.ssubst u) (s.ssubst v) U Q :=
  Proofs.proof_ssubst G body labels

/-- Use a fixed typed label on both sides of the receiver equation. -/
theorem proof_ssubst_same (G : Ghosts C) (body : Proof C Ax r s U K) (label : Typing C u K Q) :
    Proof C Ax (r.ssubst u) (s.ssubst u) U Q :=
  proof_ssubst G body (.refl label)

/-- Both endpoints have normal typings even with effectful simulation. -/
theorem free_endpoints (G : Ghosts C) (e : Free C Ax effects r s U K) :
    Normal C r U K ∧ Normal C s U K :=
  Proofs.free_endpoints G e

/-- Both equations have no frame rules. Preserve this restriction
and the chosen simulation flag without any hypothesis on the leaves. -/
theorem free_ssubst (G : Ghosts C) (body : Free C Ax effects r s U K)
    (labels : Free C Ax effects u v K Q) : Free C Ax effects (r.ssubst u) (s.ssubst v) U Q :=
  Proofs.free_ssubst G body labels

/-- Only the receiver equation must already be frame-free. S5 removes
framing from the inserted equation when the leaves permit framing. -/
theorem free_ssubst_of_proof (G : Ghosts C) (fr : Stable C Ax) (body : Free C Ax effects r s U K)
    (labels : Proof C Ax u v K Q) : Free C Ax effects (r.ssubst u) (s.ssubst v) U Q :=
  free_ssubst G body (remove G fr labels)

/-- A fixed inserted term may have a framed typing even without
frame closure of the equation leaves. -/
theorem free_ssubst_same (G : Ghosts C) (body : Free C Ax effects r s U K) (label : Typing C u K Q) :
    Free C Ax effects (r.ssubst u) (s.ssubst u) U Q :=
  free_ssubst G body (.refl ((finite_iff_normal G).mp label))

end Silmaril.SSA.PowersetStructural
