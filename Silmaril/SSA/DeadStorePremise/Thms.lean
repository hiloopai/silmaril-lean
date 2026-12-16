module

public import Silmaril.SSA.DeadStorePremise.Defs
public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
import Silmaril.Proofs.SSA.DeadStorePremise.Counterexample

/-!
# Why the sequential dead-store rule needs more than one initial value

New proofs of Neel Krishnaswami's example in *ssa-v2*, proof §1.9 and base §9 item 12.
See the [guide](../../../docs/projects/compilers/ssa-dead-store-premise.md) and
[notice](../../../NOTICES/KrishnaswamiSSA/README.md).
-/

public section
namespace SSA.DeadStorePremise
open Nom Ref SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {γ : (model 𝔸).env Context} {v : Val 𝔸} {w : Heap 𝔸} {l : 𝔸}

/-- The old side condition and typed premise hold. Even the written region
is well-typed, yet the proposed semantic equation is false. -/
theorem counterexample :
    (cell 𝔸 0).Entails ((ptAny addr).star .top) ∧
    EqReg (exits 𝔸) (region 𝔸) (havocked 𝔸) (cell 𝔸 0) ∧
    TypReg (exits 𝔸) (written 𝔸) (cell 𝔸 0) ∧
    ¬ EqReg (exits 𝔸) (written 𝔸) (region 𝔸) (cell 𝔸 0) :=
  Proofs.counterexample

/-- Keep the same assertion frame throughout. If the input is inhabited,
both the old conclusion and the corrected all-contents premise fail at the level of agreement. -/
theorem framed (F : Assn (model 𝔸) Context)
    (live : ∃ γ w, w ∈ ((cell 𝔸 0).star F).sat γ) :
    ((cell 𝔸 0).star F).Entails ((ptAny addr).star .top) ∧
    EqReg ((exits 𝔸).star F) (region 𝔸) (havocked 𝔸) ((cell 𝔸 0).star F) ∧
    TypReg ((exits 𝔸).star F) (written 𝔸) ((cell 𝔸 0).star F) ∧
    ¬ AgreeReg (written 𝔸) (region 𝔸) ((cell 𝔸 0).star F) ∧
    ¬ AgreeReg (region 𝔸) (havocked 𝔸) ((ptAny addr).star F) :=
  Proofs.framed F live

/-- The full fixed-frame equation, including the two semantic typings. -/
theorem old_premise : EqReg (exits 𝔸) (region 𝔸) (havocked 𝔸) (cell 𝔸 0) :=
  Proofs.old_premise

/-- All three regions are safe at every contents and restore the owned cell. -/
theorem typings :
    TypReg (exits 𝔸) (region 𝔸) (ptAny addr) ∧
    TypReg (exits 𝔸) (havocked 𝔸) (ptAny addr) ∧
    TypReg (exits 𝔸) (written 𝔸) (ptAny addr) :=
  Proofs.typings

/-- Soundness excludes a derivation of the old conclusion with the pinned
standard table, for every effect algebra. -/
theorem not_derivable (E : EffAlg (model 𝔸)) :
    ¬ Der (specs 𝔸) E (.eqReg (exits 𝔸) (written 𝔸) (region 𝔸) (cell 𝔸 0)) :=
  fun d => counterexample.2.2.2
    (Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ h => h.elim) d)

/-- The second label with the original whole heap is lost after writing one. -/
theorem lost_exit (hl : (model 𝔸).val addr γ = l) (h : w.val l = some (.num 0)) :
    (model 𝔸).M.ExitsTo ((region 𝔸).den γ) w (Res.mk ∅ (second, w)) ∧
    (model 𝔸).M.ExitsTo ((havocked 𝔸).den γ) w (Res.mk ∅ (second, w)) ∧
    ¬ (model 𝔸).M.ExitsTo ((written 𝔸).den γ) w (Res.mk ∅ (second, w)) :=
  Proofs.lost_exit hl h

/-- Havoc changes no outcome exactly when the initial contents are zero. -/
theorem havoc_iff (hl : (model 𝔸).val addr γ = l) (h : w.val l = some v) :
    (model 𝔸).M.out ((region 𝔸).den γ) w = (model 𝔸).M.out ((havocked 𝔸).den γ) w ↔
      v = .num 0 :=
  Proofs.havoc_iff hl h

/-- Prefixing the write of one changes no outcome exactly when the initial contents are not zero. -/
theorem store_iff (hl : (model 𝔸).val addr γ = l) (h : w.val l = some v) :
    (model 𝔸).M.out ((written 𝔸).den γ) w = (model 𝔸).M.out ((region 𝔸).den γ) w ↔
      v ≠ .num 0 :=
  Proofs.store_iff hl h

/-- Read the cell, restore zero, and choose according to the saved value. -/
theorem region_out (hl : (model 𝔸).val addr γ = l) (h : w.val l = some v) :
    (model 𝔸).M.OutIs ((region 𝔸).den γ) w (results v (w.set l (.num 0))) :=
  Proofs.region_out hl h

/-- Havoc followed by the region attains both exits with the restored heap. -/
theorem havocked_out (hl : (model 𝔸).val addr γ = l) (h : w.val l = some v) :
    (model 𝔸).M.OutIs ((havocked 𝔸).den γ) w (results (.num 0) (w.set l (.num 0))) :=
  Proofs.havocked_out hl h

/-- Writing one first leaves only the first exit with the same restored heap. -/
theorem written_out (hl : (model 𝔸).val addr γ = l) (h : l ∈ w.dom) :
    (model 𝔸).M.OutIs ((written 𝔸).den γ) w (results (.num 1) (w.set l (.num 0))) :=
  Proofs.written_out hl h

/-- The first label is always possible. -/
theorem first_mem : Res.mk ∅ (first, w) ∈ results v w := ⟨first, .inl rfl, rfl⟩

/-- Only a zero read permits the second label. -/
theorem second_iff : Res.mk ∅ (second, w) ∈ results v w ↔ v = .num 0 :=
  Proofs.second_iff

end SSA.DeadStorePremise
