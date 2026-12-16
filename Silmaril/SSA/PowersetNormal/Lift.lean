module

public import Silmaril.SSA.PowersetNormal.Thms
import Silmaril.Proofs.SSA.PowersetNormal.Lift

/-!
# Finite proofs of simple λ_lab equations at powerset refinements

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-powerset.md` §7.1 (S8).
See NOTICES/KrishnaswamiSSA. This is a new proof using all predicates,
valid entailments and a fixed ghost sort per instruction. It uses only
pure uniformity and works with an empty table of extra equations.
-/

public section

namespace Silmaril.SSA.PowersetNormal

open _root_.SSA AssertionPowerset PowersetC1.Finite

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {I : Type}
    {t s : LTm S Γ L P} {U : Pred C I Γ P} {Q : Pred C I Γ (.lab L)}
    {Ax : Leaves.{0} C}

/-- One finite refined proof for all logical parameters, environments
and inputs. Either endpoint typing suffices by symmetry. -/
theorem lift_lab (G : Ghosts C) (e : LEqv t s) (d : Typing C t U Q) :
    Proof C Ax t s U Q :=
  Proofs.lift G e ((finite_iff_normal G).mp d)

/-- For a simple equation, typability is the only obstacle to a
finite refined proof. The reverse direction uses the typing presupposition. -/
theorem proof_iff_typing (G : Ghosts C) (e : LEqv t s) :
    Proof C Ax t s U Q ↔ Typing C t U Q :=
  ⟨fun h => (endpoints h).1, lift_lab G e⟩

/-- With the four heap contracts, semantic correctness of one endpoint
suffices. This applies even to finite address spaces. -/
theorem heap_lift_iff (D : HeapTheory.Data) [DecidableEq D.Loc]
    {Δ : Ctx D.sig} {M : D.sig.LTy} {K : D.sig.CTy} {a b : LTm D.sig Δ M K}
    {G : Leaves.{0} D.spec} (e : LEqv a b)
    (W : Pred D.spec I Δ K) (R : Pred D.spec I Δ (.lab M)) :
    Proof D.spec G a b W R ↔ ∀ i, D.spec.Correct a (W i) (R i) :=
  (proof_iff_typing (heapGhosts D) e).trans (heap_iff D a W R)

end Silmaril.SSA.PowersetNormal
