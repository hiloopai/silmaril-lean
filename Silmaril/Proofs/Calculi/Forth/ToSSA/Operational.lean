module

public import Silmaril.Calculi.Forth.Typed.Thms
public import Silmaril.Proofs.Calculi.Forth.ToSSA.Agreement

/-! A failed primitive bypasses the entire saved continuation. -/

public section
namespace Silmaril.Calculi.Forth.ToSSA.Proofs

open Typed Isotope Isotope.LambdaSSA.Semantics

variable {A N P T : Type} {S : Spec A P T} {M : Machine A N P} {i o : Shape T}
  {ws : Code A N P} {h : Handler S (Except Fault)}

private def Continues (M : Machine A N P) (k : Code A N P) (ks : List (Code A N P))
    (r : Outcome A) : Except Fault (Stack S o) → Prop
  | .ok y => Eval M ⟨k, y.val, ks⟩ r
  | .error e => r = .error e

private theorem save {k ks r} {y : Except Fault (Stack S o)} (hr : Continues M k ks r y) :
    Continues M [] (k :: ks) r y := by
  cases y with
  | ok => exact .more rfl hr
  | error => exact hr

private theorem prepend (hm : ModelsExcept M h) (f : Finite S M.dict ws i o) (x : Stack S i)
    (k : Code A N P) (ks : List (Code A N P)) {r : Outcome A}
    (hk : Continues M k ks r (f.denote M.test h x)) :
    Eval M ⟨ws ++ k, x.val, ks⟩ r := by
  induction f generalizing k ks with
  | skip => exact hk
  | lit a => exact .more rfl hk
  | seq f g ih ig =>
    rw [List.append_assoc]
    apply ih x
    change Continues M k ks r (f.denote M.test h x >>= g.denote M.test h) at hk
    cases hey : f.denote M.test h x with
    | error => rw [hey] at hk; exact hk
    | ok y => rw [hey] at hk; exact ig y k ks hk
  | @prim p _ _ hp =>
    change Continues M k ks r (h p hp x) at hk
    have hx := hm p _ _ hp x
    cases hey : h p hp x with
    | error e =>
      rw [hey] at hk hx
      change r = .error e at hk
      subst r
      exact .halt (by simp [Machine.step, hx])
    | ok y =>
      rw [hey] at hk hx
      exact .more (by simp [Machine.step, hx]) hk
  | call found _ ih =>
    have body := ih x [] (k :: ks) (save hk)
    rw [List.append_nil] at body
    exact .more (by simp [Machine.step, found]) body
  | branch _ f g ih ig =>
    obtain ⟨_, hx⟩ := x
    cases hx with
    | @cons _ a _ xs ha hs =>
      change Continues M k ks r (if M.test a then f.denote M.test h ⟨xs, hs⟩
        else g.denote M.test h ⟨xs, hs⟩) at hk
      split at hk
      · rename_i ht
        exact .more (by simp [Machine.step, ht]) (ih ⟨xs, hs⟩ [] (k :: ks) (save hk))
      · rename_i ht
        exact .more (by simp [Machine.step, ht]) (ig ⟨xs, hs⟩ [] (k :: ks) (save hk))

theorem eval (hm : ModelsExcept M h) (f : Finite S M.dict ws i o) (x : Stack S i) :
    Eval M ⟨ws, x.val, []⟩ (Except.map Subtype.val (f.denote M.test h x)) := by
  have hk : Continues M [] [] (Except.map Subtype.val (f.denote M.test h x)) (f.denote M.test h x) := by
    cases f.denote M.test h x with
    | error => rfl
    | ok => exact .halt rfl
  simpa only [List.append_nil] using prepend hm f x [] [] hk

theorem eval_except_iff {instr} (bad : Except Fault (Value A))
    (f : Finite S M.dict ws i o) (hm : ModelsExcept M h) (compat : Compatible M.test h instr)
    (x : Stack S i) (r : Outcome A) :
    Eval M ⟨ws, x.val, []⟩ r ↔ execute bad instr (compile f) (encode x) = pack <$> r := by
  unfold execute
  rw [agreement bad f compat x _ rfl]
  have e := eval hm f x
  constructor
  · intro hr
    rw [hr.deterministic e]
    cases f.denote M.test h x <;> rfl
  · intro hr
    cases hy : f.denote M.test h x <;> rw [hy] at hr e
    · cases r <;> cases hr
      exact e
    · cases r with
      | error => cases hr
      | ok ys =>
        have hh := pack_injective (Except.ok.inj hr)
        subst ys
        exact e

theorem eval_id_iff {g : Handler S Id} {instr} (bad : Id (Value A))
    (f : Finite S M.dict ws i o) (hm : Models M g) (compat : Compatible M.test g instr)
    (x : Stack S i) (ys : List A) :
    Eval M ⟨ws, x.val, []⟩ (.ok ys) ↔ execute bad instr (compile f) (encode x) = pack ys := by
  unfold execute
  rw [agreement bad f compat x _ rfl]
  change Eval M ⟨f.erase, x.val, []⟩ (.ok ys) ↔ pack (f.denote M.test g x).val = pack ys
  rw [f.eval_iff hm x, Except.ok.injEq]
  exact ⟨fun eq => congrArg pack eq.symm, fun eq => (pack_injective eq).symm⟩

end Silmaril.Calculi.Forth.ToSSA.Proofs
