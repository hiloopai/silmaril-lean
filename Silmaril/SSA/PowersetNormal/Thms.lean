module

public import Silmaril.SSA.PowersetNormal.Defs
import Silmaril.Proofs.SSA.PowersetNormal.Normalize

/-!
# Finite typing normalization and instruction inversion

New proofs of Neel Krishnaswami's powerset S6 with a full predicate
oracle. The normalization rebuilds the proof from the program and
its contract transformer. It never tests the implementation of
an instruction. See NOTICES/KrishnaswamiSSA.
-/

public section

namespace Silmaril.SSA.PowersetNormal

open _root_.SSA AssertionPowerset PowersetC1.Finite

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {I : Type}
    {t : LTm S Γ L P} {U : Pred C I Γ P} {Q : Pred C I Γ (.lab L)}

/-- Expand the fixed structural block at each node into the original finite rules. -/
theorem Normal.typing (h : Normal C t U Q) : Typing C t U Q :=
  Proofs.typing h

theorem le_need (h : Typing C t U Q) : U ≤ need C t Q :=
  fun i γ x => Spec.der_need (specialize_typing h i γ x)

theorem normal_iff_need (G : Ghosts C) : Normal C t U Q ↔ U ≤ need C t Q :=
  ⟨fun h => le_need h.typing, Proofs.normalize G t⟩

/-- No finiteness assumptions on inputs, stores, results, loop states
or ghost sorts. Both sides are single finite derivations. -/
theorem finite_iff_normal (G : Ghosts C) : Typing C t U Q ↔ Normal C t U Q :=
  ⟨fun h => (normal_iff_need G).mpr (le_need h), Normal.typing⟩

/-- Uniform reconstruction for all logical parameters and environments. -/
theorem finite_iff_pointwise (G : Ghosts C) :
    Typing C t U Q ↔ ∀ i, C.Typed t (U i) (Q i) :=
  ⟨specialize_typing, fun h =>
    ((normal_iff_need G).mpr (fun i γ x => Spec.der_need (h i γ x))).typing⟩

/-- Every intermediate term of a simple λ_lab equation has the same
normal typings. No validity hypothesis on the contracts is needed. -/
theorem normal_eq (G : Ghosts C) {s : LTm S Γ L P} (e : LEqv t s) :
    Normal C t U Q ↔ Normal C s U Q := by
  rw [normal_iff_need G, normal_iff_need G]
  unfold need Spec.need
  rw [Spec.eval_eq e]

theorem typing_eq (G : Ghosts C) {s : LTm S Γ L P} (e : LEqv t s) :
    Typing C t U Q ↔ Typing C s U Q := by
  rw [finite_iff_normal G, finite_iff_normal G, normal_eq G e]

variable (G : Ghosts C) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
    (r : Reg S (S.etrg f :: Γ) L)

/-- One finite derivation checks the continuation uniformly at every
instantiation of the contract, with the same frame for every result. -/
theorem op_continuation :
    Normal C r (opWitness C G f v r Q).post (extend (fun ij => Q ij.1)) :=
  (normal_iff_need G).mpr (Proofs.op_post G f v r)

/-- One existential clause suffices for the finite disjunction of S6.
The frame is allowed to depend on the ghost but cannot depend on the result. -/
theorem op_inversion {W : Pred C I Γ .reg} :
    Typing C (.op f v r) W Q ↔ W ≤ hide C (opWitness C G f v r Q).pre :=
  ⟨fun h => (le_need h).trans (Proofs.op_pre G f v r),
    fun h => (Normal.op _ (op_continuation G f v r) h).typing⟩

/-- Empty ghost sorts cover exactly false preconditions. -/
theorem op_empty_iff [IsEmpty (G.sort f)] {W : Pred C I Γ .reg} :
    Typing C (.op f v r) W Q ↔ W = ⊥ := by
  rw [op_inversion G]
  have he : hide C (opWitness C G f v r Q).pre = ⊥ := by ext; simp [hide]
  rw [he, le_bot_iff]

/-- Relative completeness for finite *typing* with the four actual
heap contracts. Equation derivations are a separate judgement. -/
theorem heap_iff (D : HeapTheory.Data) [DecidableEq D.Loc]
    {Δ : Ctx D.sig} {M : D.sig.LTy} {K : D.sig.CTy}
    (s : LTm D.sig Δ M K) (W : Pred D.spec I Δ K) (R : Pred D.spec I Δ (.lab M)) :
    Typing D.spec s W R ↔ ∀ i, D.spec.Correct s (W i) (R i) := by
  rw [finite_iff_pointwise (heapGhosts D)]
  exact forall_congr' fun _ => HeapTheory.typed_iff D

end Silmaril.SSA.PowersetNormal
