module

public import Silmaril.Machine.CBackend.Lir.Bag.Defs
import Silmaril.Proofs.Machine.CBackend.Lir.Bag.Run

namespace Silmaril.Machine.Lir.Bag

variable {Method R Hook : Type} [DecidableEq R]
variable {bag : Bag Method R} {link : Installation R} {watch : FuncId → Option Hook}

public theorem Run.behaves {start calls values mem} (run : bag.Run link watch start calls values mem) :
    Behaves link.program start (.returned values mem) :=
  Proofs.behaves run

/-- A method contract excludes stuck, trapped, and diverging Lir behaviors,
by determinism of the underlying Lir execution. -/
public theorem MethodContract.onlyReturns {f args mem post}
    (h : bag.MethodContract link watch f args mem post) :
    ∃ start values final, link.program.start f args mem = some start ∧
      ∀ behavior, Behaves link.program start behavior ↔ behavior = .returned values final := by
  obtain ⟨start, entry, ⟨_, values, final, run⟩, _⟩ := h
  exact ⟨start, values, final, entry, fun _ => ⟨fun other => Behaves.unique other run.behaves,
    fun eq => eq ▸ run.behaves⟩⟩

/-- Weaken the return predicate at the same installed entry. -/
public theorem MethodContract.mono {f args mem post post'}
    (h : bag.MethodContract link watch f args mem post)
    (implies : ∀ calls values out, post calls values out → post' calls values out) :
    bag.MethodContract link watch f args mem post' := by
  obtain ⟨start, entry, progress, returns⟩ := h
  exact ⟨start, entry, progress, fun calls values out run => implies _ _ _ (returns _ _ _ run)⟩

end Silmaril.Machine.Lir.Bag
