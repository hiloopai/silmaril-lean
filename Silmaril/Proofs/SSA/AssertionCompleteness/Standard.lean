module

public import Silmaril.SSA.AssertionCompleteness.Defs
public import Silmaril.SSA.AssertionCompleteness.Targets.Defs
import Silmaril.Proofs.SSA.AssertionCompleteness.Structural
import Silmaril.Proofs.SSA.AssertionCompleteness.Search

public section

namespace Silmaril.SSA.AssertionCompleteness.Proofs

open Standard _root_.SSA
open Nat.Partrec (Code)

theorem leftOnly_iff (c : Code) : LeftOnly c ↔ ¬ (c.eval 0).Dom := by
  rw [LeftOnly, jumps_iff, bounded_iff]
  constructor
  · rintro ⟨_, eq⟩ ⟨k, hk⟩
    have bad := eq ((.unit, .num k), .inr .unit) ⟨SepAlg.emp, .inr hk⟩
    simp only [Ref.Model.val, Ref.Model.var] at bad
    cases bad
  · intro hn
    refine ⟨fun _ _ _ => trivial, fun γ ⟨_, h⟩ => ?_⟩
    simp only [Ref.Model.val, Ref.Model.var]
    exact h.resolve_right (fun ht => hn ⟨_, ht⟩)

theorem std_jump_der_iff {N : Type} [DecidableEq N] [Infinite N]
    (e : Ref.EffAlg (Std.model N)) {Γ : Ctx Std.sig} {A : Std.sig.Ty}
    {P : Ref.Assn (Std.model N) Γ} {Q : Ref.Assn (Std.model N) (A :: Γ)}
    {φ : Fx} {v u : Tm Std.sig .pure Γ A} :
    Ref.Der (Std.specs N) e (.eqReg (.arr A Q φ) (.app .stoup v) (.app .stoup u) P) ↔
      Ref.EqReg (.arr A Q φ) (.app .stoup v) (.app .stoup u) P := by
  refine ⟨fun h => ?_, jumps_complete⟩
  exact Ref.Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid
    (fun _ _ _ _ hn => hn.elim) h

end Silmaril.SSA.AssertionCompleteness.Proofs
