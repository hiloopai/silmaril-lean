module

public import Silmaril.SSA.AssertionPowerset.HeapTheory.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.HeapTheory.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.HeapTheory

open _root_.SSA SSA.SepAlg Silmaril.Relational.UB

variable (D : Data) [DecidableEq D.Loc]

theorem valid : D.spec.Valid :=
  Proofs.valid D

theorem precise : D.spec.Precise :=
  Proofs.precise D

variable {Γ : Ctx D.sig} {L : D.sig.LTy} {P : D.sig.CTy}
    {t s : LTm D.sig Γ L P} {U : D.spec.Refine Γ P} {Q : D.spec.Refine Γ (.lab L)}

theorem typed_iff : D.spec.Typed t U Q ↔ D.spec.Correct t U Q :=
  Proofs.typed_iff D

/-- (C4) Includes arbitrary loops, data and pure instructions. Extensionality is enabled. -/
theorem complete {G : D.spec.Schemas} (g : D.spec.Models G) :
    D.spec.Proves G true t s U Q ↔ D.spec.Equivalent t s U Q :=
  Proofs.complete D g

theorem typing_transfer (eq : ∀ γ x, Agree (U γ x) (D.spec.run t γ x) (D.spec.run s γ x)) :
    D.spec.Typed t U Q ↔ D.spec.Typed s U Q :=
  Proofs.typing_transfer D eq

end Silmaril.SSA.AssertionPowerset.HeapTheory
