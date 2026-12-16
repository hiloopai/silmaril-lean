module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Dialect.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Dialect.Proofs

open _root_.SSA Institution

variable {I : Interface.{0, 0}} {T E : Type} (M : Extension.Model I T E)
    {Γ : Ctx (sig I T E)} (γ : (interp M).ctx Γ) (s u : M.State)

theorem step_iff (a : Letter I T E) : runs M (step a) γ s u ↔ a.step M s u := by
  cases a with
  | env =>
    change (∃ v, v = s ∧ M.env v u) ↔ M.env s u
    exact exists_eq_left
  | call t c r e =>
    change (∃ p : I.Reply c × E × M.State,
      (∃ v, v = s ∧ M.handle t c p.1 p.2.1 v p.2.2) ∧ p = (r, e, u)) ↔ M.handle t c r e s u
    simp

theorem compile_iff (w : List (Letter I T E)) :
    runs M (compile w) γ s u ↔ path M w s u := by
  induction w generalizing Γ s with
  | nil => exact eq_comm
  | cons a w ih =>
    change (∃ v, runs M (step a) γ s v ∧
      runs M (compile (Γ := stateTy :: Γ) w) (γ, s) v u) ↔ _
    simp only [step_iff, ih, path]

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Dialect.Proofs
