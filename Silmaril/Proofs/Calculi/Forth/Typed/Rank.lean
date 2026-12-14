module

public import Silmaril.Calculi.Forth.Typed.Rank
public import Silmaril.Calculi.Forth.Typed.Framing

/-! # Expanding a ranked dictionary -/

namespace Silmaril.Calculi.Forth.Typed.Proofs

variable {A N P T : Type} {S : Spec A P T} {sig : Signatures N T}
variable {d : Dictionary A N P} {ws : Code A N P} {i o : Shape T}

private def Expands (S : Spec A P T) (sig : Signatures N T) (d : Dictionary A N P) (n : N) : Prop :=
  ∀ i o, CallType sig n i o → Nonempty (Finite S d [.call n] i o)

private theorem block (f : HasType S sig ws i o)
    (hc : ∀ w ∈ ws, ∀ n ∈ targets w, Expands S sig d n) : Nonempty (Finite S d ws i o) := by
  induction f with
  | nil => exact ⟨.skip⟩
  | cons ins _ ih =>
    obtain ⟨tail⟩ := ih (fun w hw => hc w (.tail _ hw))
    have head := hc _ (.head _)
    cases ins with
    | lit a => exact ⟨.seq (.lit a) tail⟩
    | prim h => exact ⟨.seq (.prim h) tail⟩
    | call h =>
      obtain ⟨body⟩ := head _ (.head _) _ _ h
      exact ⟨.seq body tail⟩
    | branch ok left right =>
      obtain ⟨yes⟩ := head _ (.head _) _ _ left
      obtain ⟨no⟩ := head _ (.tail _ (.head _)) _ _ right
      exact ⟨.seq (.branch ok yes no) tail⟩

public theorem ranked {rank : N → Nat} (hd : DictTyped S sig d) (hr : Ranked sig d rank)
    (f : HasType S sig ws i o) : Nonempty (Finite S d ws i o) := by
  have calls (bound : Nat) : ∀ n, rank n < bound → Expands S sig d n := by
    induction bound with
    | zero => intro n hn; exact (Nat.not_lt_zero _ hn).elim
    | succ b ih =>
      intro n hn _ _ h
      obtain ⟨e, he, u, rfl, rfl⟩ := h
      obtain ⟨body, found, ⟨p⟩⟩ := hd n e he
      obtain ⟨q⟩ := block p fun w hw k hk =>
        ih k (Nat.lt_of_lt_of_le (hr n e body he found w hw k hk) (Nat.le_of_lt_succ hn))
      exact ⟨.call found (q.frame u)⟩
  exact block f (fun _ _ n _ => calls (rank n + 1) n (Nat.lt_succ_self _))

end Silmaril.Calculi.Forth.Typed.Proofs
