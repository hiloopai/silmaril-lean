module

public import Silmaril.Logic.HOL4.FromLem.Mapping.Check
import Mathlib.Data.List.Nodup

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem

open Silmaril.Logic Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem
open Mapping

theorem planned_origin {p : Plan} {thy occupied fixed pending} (ok : Planned thy occupied fixed pending p)
    {r : Route} (hr : r ∈ p.val) :
    (r.origin = .imported ∧ r.target ∈ occupied) ∨
      (r.origin ≠ .imported ∧ r.target.thy = thy ∧ r.target ∉ occupied) := by
  obtain ⟨hf, h, e⟩ := ok
  rw [e, List.mem_append] at hr
  rcases hr with hr | hr
  · rcases hf r hr with h | ⟨orig, same, fresh⟩
    · exact .inl h
    · exact .inr ⟨by simp [orig], same, fresh⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    let used := occupied ++ fixed.map Route.target
    let stems := fun j => (pending.get j).2
    exact .inr ⟨by simp [locals], ((Names.keys_spec thy (Names.reserved ++ used) stems).1 i).1,
      fun m => Names.avoids thy h used stems i (List.mem_append_left _ m)⟩

theorem link_injective {O : TypeOps} (p : Plan) (w : Lem.Elaboration.World) (B : Library O)
    (S : Signature O) : Function.Injective (link p w B S).name := by
  rintro ⟨s, c, r, hr, hc, _, _⟩ ⟨s', c', r', hr', hc', _, _⟩ e
  have same : r = r' := List.inj_on_of_nodup_map p.property.2.1 hr hr' e
  subst r'
  have eq := Option.some.inj (hc.symm.trans hc')
  cases eq
  rfl

end Silmaril.Proofs.Logic.HOL4.FromLem
