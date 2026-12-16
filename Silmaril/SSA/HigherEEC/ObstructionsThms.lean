module

public import Silmaril.SSA.HigherEEC.Obstructions
import Silmaril.Proofs.SSA.HigherEEC.Obstructions

/-!
# Limits of extending Neel Krishnaswami's value types

The obstruction concerns the full function space. It gives no
cardinality obstruction to compiling a countable family of programs.
-/

public section

namespace Silmaril.SSA.HigherEEC.Obstructions

open CategoryTheory MonoidalCategory MonoidalClosed
open _root_.SSA (ElgotModel)
open _root_.SSA.EEC (VTy ofTy)
open _root_.SSA.TypeModel
open scoped CategoryTheory.SemilatticeInf

/-- Existence of abstraction and application already fails in native contexts. -/
theorem no_context_arrow :
    ¬ ∃ E : Sets, ∀ Γ : _root_.SSA.EEC.Ctx (sorts ℕ),
      Nonempty (setsInterp.ctx Γ ⟶ E) ↔
        Nonempty (setsInterp.ctx (.base 0 :: Γ) ⟶ setsInterp.vt .zero) :=
  Silmaril.Proofs.SSA.HigherEEC.Obstructions.no_context_arrow

/-- No candidate for the exponential of the empty type by the zeroth base
sort in `setsInterp` works in all contexts, even at the level of existence. -/
theorem no_exponential :
    ¬ ∃ E : Sets, ∀ Γ : Sets, Nonempty (Γ ⟶ E) ↔ Nonempty (Γ ⊗ atom 0 ⟶ (⊥ : Sets)) := by
  rintro ⟨E, h⟩
  exact no_context_arrow ⟨E, fun Γ => h (setsInterp.ctx Γ)⟩

/-- Existence of both native iterators and all the native connectives
does not entail cartesian closure of the base. -/
theorem model_without_closure : Nonempty (ElgotModel Sets) ∧ ¬ Nonempty (MonoidalClosed Sets) := by
  refine ⟨⟨pointModel Sets⟩, fun ⟨c⟩ => ?_⟩
  let _ := c
  exact no_exponential ⟨(ihom (atom 0)).obj ⊥, fun Γ => (StrongIndexed.Closed.unc Γ _ _).nonempty_congr⟩

/-- Interpret the sole base sort as the naturals. First-order data are
countable in every computation model, including the relational model. -/
theorem data_countable (N : ElgotModel (Type)) (A : oneSort.Ty) :
    Countable ((interpretation N ℕ).vt (ofTy A)) :=
  Silmaril.Proofs.SSA.HigherEEC.Obstructions.data_countable N A

theorem no_data_encoding (N : ElgotModel (Type)) (A : oneSort.Ty)
    (encode : vt (interpretation N ℕ) endofunction → (interpretation N ℕ).vt (ofTy A)) :
    ¬ Function.Injective encode := by
  have := data_countable N A
  exact Silmaril.Proofs.SSA.HigherEEC.Obstructions.no_injection encode

/-- For the terminal computation category even all native linear
function types are countable, regardless of the computation types. -/
theorem native_countable (A : VTy oneSort.Base) :
    Countable ((interpretation (pointModel (Type)) ℕ).vt A) :=
  Silmaril.Proofs.SSA.HigherEEC.Obstructions.native_countable A

theorem no_native_encoding (A : VTy oneSort.Base)
    (encode : vt (interpretation (pointModel (Type)) ℕ) endofunction →
      (interpretation (pointModel (Type)) ℕ).vt A) :
    ¬ Function.Injective encode := by
  have := native_countable A
  exact Silmaril.Proofs.SSA.HigherEEC.Obstructions.no_injection encode

/-- In the relational model no first-order representation can recover
all mathematical endofunctions on the naturals. -/
theorem no_data_retraction (A : oneSort.Ty) :
    let I := interpretation relElgot.{0} ℕ
    ¬ ∃ (encode : vt I endofunction → I.vt (ofTy A)) (decode : I.vt (ofTy A) → vt I endofunction),
      Function.LeftInverse decode encode := by
  rintro _ ⟨encode, _, h⟩
  exact no_data_encoding relElgot A encode h.injective

end Silmaril.SSA.HigherEEC.Obstructions
