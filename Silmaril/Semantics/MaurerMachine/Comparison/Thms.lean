module

public import Silmaril.Semantics.MaurerMachine.Comparison.Defs
public import Silmaril.Semantics.MaurerMachine.Category.Thms
import Silmaril.Proofs.Semantics.MaurerMachine.Comparison.Extension

/-! When can a four-tuple be extended while keeping all four components? -/

public section

namespace Silmaril.Semantics.MaurerMachine

open CategoryTheory
universe u

theorem forget_factorization :
    Machine.forgetToMemory.{u} ⋙ inducedFunctor _ = Machine.forget := rfl

theorem silentSection_forget :
    silentSection.{u} ⋙ Machine.forgetToMemory = 𝟭 WithMemory := rfl

namespace Computer

variable (C : Computer.{u})

theorem exists_extension_iff :
    (∃ H : Machine, H.computer = C) ↔ Nonempty C.M :=
  ⟨fun ⟨H, e⟩ => e ▸ H.memory_nonempty, fun hm => ⟨C.silent hm, rfl⟩⟩

theorem exists_named_extension_iff :
    (∃ H : Machine, H.computer = C ∧ Nonempty H.A) ↔
      Nonempty C.Op ∧ Nonempty C.BooleanCell :=
  Proofs.Semantics.MaurerMachine.exists_named_extension_iff C

/-- With no operations, an empty alphabet already covers all of them. -/
theorem exists_covering_extension_iff :
    (∃ H : Machine, H.computer = C ∧ Function.Surjective H.op) ↔
      Nonempty C.M ∧ (Nonempty C.Op → Nonempty C.BooleanCell) :=
  Proofs.Semantics.MaurerMachine.exists_covering_extension_iff C

@[simp] theorem nameAll_computer (r : C.BooleanCell) : (C.nameAll r).computer = C := rfl

@[simp] theorem nameAll_op (r : C.BooleanCell) (o : C.Op) : (C.nameAll r).op o = o := rfl

/-- Naming by the operations themselves keeps the entire word category. -/
theorem nameAll_interpret (r : C.BooleanCell) :
    (C.nameAll r).interpret = 𝟭 C.StateObj :=
  C.stateFunctor_id

end Computer
end Silmaril.Semantics.MaurerMachine
