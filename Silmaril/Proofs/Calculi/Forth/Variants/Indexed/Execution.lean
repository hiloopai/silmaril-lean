module

public import Silmaril.Calculi.Forth.Variants.Indexed.Defs
import Std.Data.HashMap.Lemmas

public section

namespace Silmaril.Calculi.Forth.Variants.Indexed.Proofs

variable {A N P W : Type}

theorem indexLookup (es : List (Nat × Code A Nat P)) (n : Nat) :
    (index es)[n]? = (lookup n es).map List.toArray := by
  induction es with
  | nil => simp [index, lookup]
  | cons kv es ih =>
    rcases kv with ⟨k, ws⟩
    change ((index es).insert k ws.toArray)[n]? = _
    rw [Std.HashMap.getElem?_insert, ih]
    by_cases e : n = k
    · simp [lookup, e]
    · simp [lookup, e, Ne.symm e]

private theorem fetch (k : Cursor A N P) :
    k.view = match k.block[k.pc]? with
      | none => []
      | some x => x :: k.next.view := by
  unfold Cursor.view Cursor.next
  rw [← Array.getElem?_toList]
  by_cases h : k.pc < k.block.toList.length
  · rw [List.getElem?_eq_getElem h, List.drop_eq_getElem_cons h]
  · rw [List.getElem?_eq_none (by omega), List.drop_eq_nil_of_le (by omega)]

universe v
variable {m : Type → Type v} [Monad m] [LawfulMonad m]
variable (dict : Table A N P) (rules : Effects.Rules A N P) (h : Effects.HandlerM m A P W)
  (hd : ∀ n, (dict n).map Array.toList = rules.dict n)

theorem runAdd (test : A → Bool) (i j : Nat) (c : Config A N P W) :
    runM dict test h (i + j) c = (runM dict test h i c >>= fun
      | .inl o => pure (.inl o)
      | .inr d => runM dict test h j d) := by
  induction i generalizing c with
  | zero => simp [runM]
  | succ i ih =>
    rw [Nat.succ_add, runM, runM, bind_assoc]
    apply bind_congr
    intro r
    cases r <;> simp [ih]

include hd

theorem stepView (c : Config A N P W) :
    view <$> stepM dict rules.test h c = Effects.stepM rules h c.view := by
  rcases c with ⟨k, ⟨s, w⟩, ks⟩
  simp only [stepM, Config.view, Effects.stepM, fetch k]
  cases k.block[k.pc]? with
  | none => cases ks <;> simp [Effects.dispatch, view, Config.view]
  | some word =>
    cases word with
    | lit a => simp [Effects.dispatch, view, Config.view]
    | branch y n => cases s <;> simp [Effects.dispatch, view, Config.view, Cursor.view]
    | call n =>
      cases e : dict n <;> simp [Effects.dispatch, ← hd, e, view, Config.view, Cursor.view]
    | prim op =>
      simp only [Effects.dispatch, map_bind]
      apply bind_congr
      intro r
      cases r <;> simp [view, Config.view, Effects.resume]

theorem runView (n : Nat) (c : Config A N P W) :
    view <$> runM dict rules.test h n c = Effects.runM rules h n c.view := by
  induction n generalizing c with
  | zero => simp [runM, Effects.runM, view]
  | succ n ih =>
    rw [runM, Effects.runM, map_bind, ← stepView dict rules h hd, map_eq_pure_bind, bind_assoc]
    apply bind_congr
    intro r
    rw [pure_bind]
    cases r with
    | inl reply => simp [view]
    | inr d => exact ih d

end Silmaril.Calculi.Forth.Variants.Indexed.Proofs
