module

public import Silmaril.SSA.SpawnLaws.Havoc.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Havoc.Terms
import Silmaril.Proofs.SSA.SpawnLaws.Havoc.Order
import Silmaril.Proofs.SSA.SpawnLaws.Havoc.Outcomes

/-! # Typed counterexample to unrestricted serialization in Neel Krishnaswami’s standard model -/

public section

namespace Silmaril.SSA.SpawnLaws

namespace Havoc

open _root_.SSA Nom Ref Std Heap InhalePar SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {k l : 𝔸}

/-- The term assertion denotes the original two-heap family when the locations differ. -/
theorem family_eq (ne : k ≠ l) :
    ((alternatives 𝔸).wk (A := .unit)).fam (env 𝔸 k l) = havocFam k l :=
  Proofs.family_eq ne

/-- The exhale premise holds even when the two variables denote the same location. -/
theorem determinate (γ : (model 𝔸).env context) :
    (((alternatives 𝔸).wk (A := .unit)).fam γ).Determinate :=
  Proofs.determinate γ

/-- The heap in the note satisfies the precondition. -/
theorem start_mem (ne : k ≠ l) : hStart k l ∈ (pre 𝔸).sat (env 𝔸 k l) :=
  Proofs.start_mem ne

/-- The reset may inhale and satisfies the original thread condition. -/
theorem reset_thr : (reset 𝔸).Thr :=
  Proofs.reset_thr

/-- The standard free instruction satisfies the thread condition. -/
theorem release_thr : (release 𝔸).Thr :=
  Proofs.release_thr

/-- Havoc can start at the zero cell and leaves one of the two alternatives. -/
theorem reset_typed : ∃ ε, Der (specs 𝔸) (observationEffects (model 𝔸))
    (.reg .part (.arr .unit (alternatives 𝔸).wk Fx.one) (reset 𝔸) (first 𝔸) ε) :=
  Proofs.reset_typed

/-- The thread consuming the second cell leaves the empty part. -/
theorem release_typed : ∃ ε, Der (specs 𝔸) (observationEffects (model 𝔸))
    (.reg .part (.arr .unit .emp Fx.one) (release 𝔸) (ptAny (.var .z)) ε) :=
  Proofs.release_typed

/-- A derivation in the pinned calculus with its standard specifications. -/
theorem typed : ∃ ε, Der (specs 𝔸) (observationEffects (model 𝔸))
    (.reg .part (.arr .unit (alternatives 𝔸).wk Fx.one) (program 𝔸) (pre 𝔸) ε) :=
  Proofs.typed

/-- The parallel judgment is valid by soundness of the standard specifications. -/
theorem valid : ∃ ε, ValidReg .part (.arr .unit (alternatives 𝔸).wk Fx.one)
    (program 𝔸) (pre 𝔸) ε :=
  Proofs.valid

/-- In every compatible frame, the local thread may run first. -/
theorem agree_freeFirst : AgreeReg (program 𝔸) (freeFirst 𝔸) (pre 𝔸) :=
  Proofs.agree_freeFirst

/-- The sequential image performs the havoc before the free. -/
theorem image_eq : serial (program 𝔸) = ordered (reset 𝔸) (release 𝔸) (.exit .unit) :=
  Proofs.image_eq

/-- In the sequential image the freed cell is still occupied at the inhale. -/
theorem serial_out (ne : k ≠ l) :
    (model 𝔸).M.OutIs ((serial (program 𝔸)).den (env 𝔸 k l)) (hStart k l)
      {Res.mk ∅ ((), single k (.num 0))} :=
  Proofs.serial_out ne

/-- Freeing first enables both alternatives. -/
theorem reverse_out (ne : k ≠ l) :
    (model 𝔸).M.OutIs ((freeFirst 𝔸).den (env 𝔸 k l)) (hStart k l)
      {Res.mk ∅ ((), single k (.num 0)), Res.mk ∅ ((), hTwo k l)} :=
  Proofs.reverse_out ne

/-- These are all the parallel outcomes. Neither a fault nor divergence is possible. -/
theorem parallel_out (ne : k ≠ l) :
    (model 𝔸).M.OutIs ((program 𝔸).den (env 𝔸 k l)) (hStart k l)
      {Res.mk ∅ ((), single k (.num 0)), Res.mk ∅ ((), hTwo k l)} :=
  Proofs.parallel_out ne

/-- The two result classes are distinct even after nominal abstraction. -/
theorem out_ne (ne : k ≠ l) :
    (model 𝔸).M.out ((program 𝔸).den (env 𝔸 k l)) (hStart k l) ≠
      (model 𝔸).M.out ((serial (program 𝔸)).den (env 𝔸 k l)) (hStart k l) :=
  Proofs.out_ne ne

/-- The original parallel term fails to agree with its image on its derivable precondition. -/
theorem not_agree : ¬ AgreeReg (program 𝔸) (serial (program 𝔸)) (pre 𝔸) := by
  obtain ⟨k, l, ne⟩ := exists_pair_ne 𝔸
  exact fun eq => out_ne ne (eq _ _ (start_mem ne) _ _ (join_emp _))

end Havoc

end Silmaril.SSA.SpawnLaws
