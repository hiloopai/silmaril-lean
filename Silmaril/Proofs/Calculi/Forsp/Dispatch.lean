module

public import Silmaril.Calculi.Forsp.Spec
public import Silmaril.Calculi.Forsp.Machine

public section
namespace Silmaril.Calculi.Forsp.Proofs

variable {S D P W : Type} [DecidableEq S] {rules : Rules S W} {rel : PrimSpec S D P W}
variable {c : ListConfig S D P W} {r : ListResult S D P W}

@[expose] def Allowed (rel : PrimSpec S D P W) (c : ListConfig S D P W)
    (r : ListResult S D P W) : Dispatch S D P (Env S D P) (Stack S D P) W → Prop
  | .inl u => u = r
  | .inr (p, rest) => ∃ reply, rel p c.store reply ∧ resume rest c.kont reply = r

theorem allowed (h : Step rules rel c r) : Allowed rel c r (dispatch rules c) := by
  cases h with
  | done | ret | call => rfl
  | quote | missingQuote => simp [dispatch, Allowed, StackOps.push]
  | @improper body _ _ h => cases body <;> first | rfl | contradiction
  | @improperQuote tail _ _ _ h =>
    cases tail <;> first | contradiction | simp [dispatch, Allowed]
  | resolve hx hv | unbound hx hv => simp [dispatch, hx, EnvOps.lookup, hv, Allowed]
  | @thunk body _ _ _ _ h => cases body <;> first | rfl | contradiction
  | @literal v _ _ _ _ h => cases v <;> first | rfl | contradiction
  | @passive v _ _ _ h => cases v <;> first | rfl | contradiction
  | next h | force h | compute h | fail h => exact ⟨_, h, rfl⟩

theorem ofAllowed (h : Allowed rel c r (dispatch rules c)) : Step rules rel c r := by
  obtain ⟨ctrl, st, k⟩ := c
  cases ctrl with
  | force v rest =>
    cases v with
    | closure => rw [← h]; exact .call
    | prim p =>
      obtain ⟨⟨a, st'⟩, hp, rfl⟩ := h
      cases a with
      | next => exact .next hp
      | force => exact .force hp
      | compute => exact .compute hp
      | fail => exact .fail hp
    | nil | sym | data | pair => rw [← h]; exact .passive rfl
  | code body =>
    cases body with
    | nil =>
      cases k with
      | nil => rw [← h]; exact .done
      | cons f k => cases f; rw [← h]; exact .ret
    | sym | data | closure | prim => rw [← h]; exact .improper rfl
    | pair cmd rest i =>
      cases cmd with
      | nil | pair => rw [← h]; exact .thunk rfl
      | data | prim | closure => rw [← h]; exact .literal rfl
      | sym x =>
        by_cases hx : x = rules.quote
        · subst x
          simp only [dispatch, ↓reduceIte] at h
          cases rest with
          | nil => rw [← h]; exact .missingQuote
          | pair => rw [← h]; exact .quote
          | sym | data | prim | closure => rw [← h]; exact .improperQuote rfl
        · cases hv : lookup x st.env <;>
            simp only [dispatch, ite_eq_right hx, EnvOps.lookup, hv, Allowed] at h <;> subst r
          · exact .unbound hx hv
          · exact .resolve hx hv

theorem stepIff {f : ListHandler S D P W} :
    Step rules (graph f) c r ↔ step rules f c = r := by
  rw [show Step rules (graph f) c r ↔ Allowed (graph f) c r (dispatch rules c) from
    ⟨allowed, ofAllowed⟩]
  unfold step
  cases dispatch rules c with
  | inl => rfl
  | inr req => cases req; simp [Allowed, graph]

theorem stuckIff : Stuck rules rel c ↔
    ∃ p rest, c.ctrl = .force (.prim p) rest ∧ ¬ ∃ a, rel p c.store a := by
  constructor
  · intro hc
    cases hd : dispatch rules c with
    | inl u => exact False.elim (hc ⟨u, ofAllowed (by rw [hd]; rfl)⟩)
    | inr req =>
      obtain ⟨p, rest⟩ := req
      refine ⟨p, rest, ?_, ?_⟩
      · unfold dispatch at hd
        grind
      · rintro ⟨a, ha⟩
        exact hc ⟨_, ofAllowed (by rw [hd]; exact ⟨a, ha, rfl⟩)⟩
  · rintro ⟨p, rest, he, hn⟩ ⟨r, hr⟩
    have h := allowed hr
    simp only [dispatch, he, Allowed] at h
    obtain ⟨a, ha, _⟩ := h
    exact hn ⟨a, ha⟩

end Silmaril.Calculi.Forsp.Proofs
