module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Take
public import Silmaril.SSA.BaseInsertion.Signature.Rules

/-! # Vary just the extra contract to analyze the redirected code -/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref SepAlg

variable {N : Type} [DecidableEq N] [Infinite N]

abbrev chooseContract (sp : Spec (Std.model N) .alloc) (f : Op) : Spec (Std.model N) f.impl :=
  match f with
  | .builtin g => (Std.specs N).sp g
  | .reserve => sp

abbrev withReserve (sp : Spec (Std.model N) .alloc) : Specs (model N) :=
  { specs N with sp := fun f =>
      let c := chooseContract sp f
      ⟨c.G, c.pre, c.post, c.pre_smul, c.post_smul⟩ }

theorem result_iff (a : N) (b : Val N) (w : Heap N) :
    w ∈ (result N).sat ((PUnit.unit, a), b) ↔ b = Val.name a ∧ w = emp := by
  change (b = (model N).val (ptr (Γ := [loc]) .z) (PUnit.unit, a) ∧ w = emp) ↔ _
  rw [val_ptr]
  rfl

end SSA.BaseInsertion.Signature.Proofs
