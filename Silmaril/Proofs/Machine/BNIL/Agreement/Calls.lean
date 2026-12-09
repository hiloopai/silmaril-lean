module

public import Silmaril.Machine.BNIL.Agreement.Defs
import Silmaril.Proofs.Machine.BNIL.Agreement.Length
import Silmaril.Proofs.Machine.BNIL.Agreement.Put
import Silmaril.Proofs.Machine.BNIL.Source

public section

namespace Silmaril.Machine.BNIL.Agreement.Proofs

open Silmaril.Proofs.Machine.BNIL.Simulation

theorem calls {domain : Invocation → Prop} {ll ml hl : Program} {l : MemoryLayout}
    {fuel : Nat} (agree : AgreesOn domain ll ml hl l fuel) (cs : List Invocation)
    (hc : ∀ c ∈ cs, domain c) (s : State) : AgreeCalls ll ml hl l cs s fuel := by
  unfold AgreeCalls
  dsimp only
  by_cases valid : l.valid = true
  · induction cs generalizing s with
    | nil => simp only [runInvocations_nil _ _ _ _ valid, and_self]
    | cons c cs ih =>
      obtain ⟨left, right⟩ := agree c (hc c (by simp)) s
      have tail := ih (fun d hd => hc d (List.mem_cons_of_mem _ hd))
      simp only [runInvocations_cons _ _ _ _ _ _ valid, left, right]
      cases run hl l c.tag c.target c.args s fuel with
      | error => exact ⟨rfl, rfl⟩
      | ok out =>
        obtain ⟨w, next⟩ := out
        obtain ⟨a, b⟩ := tail next
        rw [show (Except.ok (ε := String) (w, next)) = pure (w, next) from rfl]
        simp only [pure_bind, a, b, and_self]
  · simp only [runInvocations, valid]
    exact ⟨rfl, rfl⟩

theorem covered {ll ml hl : Program} (link : Linked ll ml hl) (l : MemoryLayout)
    (fuel : Nat) (hf : 50 ≤ fuel) : AgreesOn Covered ll ml hl l fuel := by
  intro call h s
  obtain ⟨⟨a, u⟩, ⟨b, v⟩, ⟨c, w⟩⟩ := link
  cases h with
  | length tag x sp =>
    by_cases valid : l.valid = true
    · have ha := length_eq ll l tag x sp s fuel hf valid (.inl a)
      have hb := length_eq ml l tag x sp s fuel hf valid (.inr (.inl b))
      have hc := length_eq hl l tag x sp s fuel hf valid (.inr (.inr c))
      exact ⟨ha.trans hb.symm, hb.trans hc.symm⟩
    · simp only [run, valid]
      exact ⟨rfl, rfl⟩
  | put tag addr x sp hx =>
    have h10 : 10 ≤ fuel := by omega
    have ha := putLL_eq ll l tag addr x sp s fuel h10 u hx
    have hb := putML_eq ml l tag addr x sp s fuel h10 v hx
    have hc := putHL_eq hl l tag addr x sp s fuel h10 w hx
    exact ⟨ha.trans hb.symm, hb.trans hc.symm⟩

end Silmaril.Machine.BNIL.Agreement.Proofs
