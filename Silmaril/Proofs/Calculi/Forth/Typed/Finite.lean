module

public import Silmaril.Calculi.Forth.Typed.Model
public import Silmaril.Calculi.Forth.Thms

/-! # Realization by the actual call and return machine -/

public section
namespace Silmaril.Calculi.Forth.Typed.Proofs

variable {A N P T : Type} {S : Spec A P T} {M : Machine A N P} {h : Handler S Id}
variable {i o : Shape T} {ws : Code A N P}

theorem prepend (hm : Models M h) (f : Finite S M.dict ws i o) (x : Stack S i)
    (k : Code A N P) (ks : List (Code A N P)) {r : Outcome A}
    (hk : Eval M ⟨k, (f.denote M.test h x).val, ks⟩ r) :
    Eval M ⟨ws ++ k, x.val, ks⟩ r := by
  induction f generalizing k ks with
  | skip => exact hk
  | seq f g ih ig =>
    rw [List.append_assoc]
    exact ih x _ ks (ig (f.denote M.test h x) k ks hk)
  | lit a => exact .more rfl hk
  | prim hp =>
    apply Eval.more _ hk
    simp only [List.singleton_append, Machine.step, hm _ _ _ hp x]
    rfl
  | call he f ih =>
    have body := ih x [] (k :: ks) (.more rfl hk)
    rw [List.append_nil] at body
    exact .more (by simp [Machine.step, he]) body
  | branch ok yes no iy ino =>
    obtain ⟨_, hx⟩ := x
    cases hx with
    | @cons _ a _ xs ha hs =>
      change Eval M ⟨k, (if M.test a then yes.denote M.test h ⟨xs, hs⟩
        else no.denote M.test h ⟨xs, hs⟩).val, ks⟩ r at hk
      split at hk
      · rename_i ht
        exact .more (by simp [Machine.step, ht]) (iy ⟨xs, hs⟩ [] (k :: ks) (.more rfl hk))
      · rename_i ht
        exact .more (by simp [Machine.step, ht]) (ino ⟨xs, hs⟩ [] (k :: ks) (.more rfl hk))

theorem eval (hm : Models M h) (f : Finite S M.dict ws i o) (x : Stack S i) :
    Eval M ⟨ws, x.val, []⟩ (.ok (f.denote M.test h x).val) := by
  simpa only [List.append_nil] using prepend hm f x [] [] (.halt rfl)

end Silmaril.Calculi.Forth.Typed.Proofs
