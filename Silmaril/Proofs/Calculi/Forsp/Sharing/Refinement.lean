module

public import Silmaril.Calculi.Forsp.Sharing.Spec
public import Silmaril.Calculi.Forsp.Thms
import Silmaril.Proofs.Calculi.Forsp.Sharing.Images

public section
namespace Silmaril.Calculi.Forsp.Sharing.Proofs

open Reference (Prim World rules)

private theorem mapStep {rel spec : PrimSpec String Int64 Prim World} {c : Cfg} {out : Out}
    (h : Step rules rel c out)
    (map : ∀ p rest a, c.ctrl = .force (.prim p) rest → rel p c.store a → spec p c.store a) :
    Step rules spec c out := by
  cases h with
  | done => exact .done
  | ret => exact .ret
  | improper h => exact .improper h
  | quote => exact .quote
  | missingQuote => exact .missingQuote
  | improperQuote h => exact .improperQuote h
  | resolve hx hv => exact .resolve hx hv
  | unbound hx hv => exact .unbound hx hv
  | thunk h => exact .thunk h
  | literal h => exact .literal h
  | call => exact .call
  | passive h => exact .passive h
  | next h => exact .next (map _ _ _ rfl h)
  | force h => exact .force (map _ _ _ rfl h)
  | compute h => exact .compute (map _ _ _ rfl h)
  | fail h => exact .fail (map _ _ _ rfl h)

theorem stepSound (c : Cfg) (r : Roots) : Step rules Replies c (step c r).result := by
  have h : Step rules (graph (handler r)) c (step c r).result := step_iff.mpr rfl
  apply mapStep h
  rintro p _ _ _ rfl
  exact reply r p c.store

theorem driveSound (n : Nat) (c : Cfg) (r : Roots) :
    Within rules Replies n c (drive n ⟨.more c, r⟩).result := by
  induction n generalizing c r with
  | zero => exact ⟨0, Nat.le_refl _, .zero, .inl rfl⟩
  | succ n ih =>
    have hs := stepSound c r
    rw [drive]
    generalize step c r = m at hs ⊢
    obtain ⟨u, roots⟩ := m
    cases u with
    | more d =>
      obtain ⟨k, hk, runs, halt⟩ := ih d roots
      exact ⟨k + 1, Nat.succ_le_succ hk, .step hs runs, halt.imp_left (congrArg Nat.succ)⟩
    | done | error =>
      cases n <;> exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), hs.single, .inr True.intro⟩

theorem ordinaryStep (c : Cfg) (r : Roots) (ho : Ordinary c) :
    (step c r).result = Forsp.step rules Reference.handler c := by
  symm
  apply step_iff.mp
  apply mapStep (stepSound c r)
  intro p rest a he ha
  simp only [Ordinary, he] at ho
  cases ha with
  | reference => rfl
  | stack => exact False.elim (ho.2 rfl)
  | env => exact False.elim (ho.1 rfl)

theorem ordinaryDrive (n : Nat) (c : Cfg) (r : Roots) (ho : NoReflection n c) :
    (drive n ⟨.more c, r⟩).result = Forsp.run rules Reference.handler n c := by
  induction n generalizing c r with
  | zero => rfl
  | succ n ih =>
    rw [NoReflection] at ho
    rw [drive, Forsp.run, ← ordinaryStep c r ho.1]
    rw [← ordinaryStep c r ho.1] at ho
    generalize step c r = m at ho ⊢
    obtain ⟨u, roots⟩ := m
    cases u with
    | more d => exact ih d roots ho.2
    | done | error => cases n <;> rfl

theorem driveAdd (n k : Nat) (m : Machine) : drive (n + k) m = drive k (drive n m) := by
  induction n generalizing m with
  | zero => simp [drive]
  | succ n ih =>
    rw [Nat.succ_add]
    obtain ⟨u, roots⟩ := m
    cases u with
    | more => exact ih _
    | done | error => cases k <;> rfl

end Silmaril.Calculi.Forsp.Sharing.Proofs
