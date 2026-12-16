module

public import Silmaril.Semantics.CallSpec.Defs

public section

namespace Silmaril.Proofs.Semantics.CallSpec

open Silmaril.Semantics.CallSpec

variable {L V : Type _} [DecidableEq L]

theorem commit_frame (m : Store L V) (ws : List (L × V)) {k : L}
    (h : k ∉ ws.map Prod.fst) : commit m ws k = m k := by
  induction ws generalizing m with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    change commit (fun x => if x = w.1 then w.2 else m x) rest k = m k
    rw [ih _ h.2, ite_eq_right h.1]

theorem seq_assoc {A B C D : Type _} (s : Spec A B) (t : Spec B C) (u : Spec C D) :
    (s.seq t).seq u = s.seq (t.seq u) := by
  unfold Spec.seq
  congr 1
  · funext a
    apply propext
    exact ⟨fun ⟨⟨p, h⟩, j⟩ => ⟨p, fun b hb => ⟨h b hb, fun c hc => j c ⟨b, hb, hc⟩⟩⟩,
      fun ⟨p, h⟩ => ⟨⟨p, fun b hb => (h b hb).1⟩, fun c ⟨b, hb, hc⟩ => (h b hb).2 c hc⟩⟩
  · funext a d
    apply propext
    exact ⟨fun ⟨c, ⟨b, h, j⟩, k⟩ => ⟨b, h, c, j, k⟩,
      fun ⟨b, h, c, j, k⟩ => ⟨c, ⟨b, h, j⟩, k⟩⟩

end Silmaril.Proofs.Semantics.CallSpec
