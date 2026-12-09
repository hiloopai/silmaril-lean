module

public import Silmaril.Proofs.Logic.ACL2.Translated.RecursiveLowering
public import Silmaril.Logic.ACL2.Translated.Guards.Defs

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.Translated.RecursiveLowering

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Translated Silmaril.Logic.ACL2.Translated.Recursive
open Silmaril.Logic.ACL2.Translated.Guards Silmaril.Logic.ACL2.Standard

section Guards

variable {S : Signature} {P : Profile} {I : Interpretation S}
  {interp : ∀ {n}, P.old.Symbol n → (Fin n → Object) → Object} {members : Signature}
  (G : GuardTable S) {scope : List Name} (env : Fin scope.length → Object)

/-- The member-call guard predicate of a lowered body over the object model of the profile. -/
abbrev Guarded (b : Recursive.Body P.old members scope.length) : Prop :=
  b.CallsSatisfy (objectModel P.old interp) env (MemberGuard G)

theorem base_calls {raw : Raw} (c : Checked S scope raw) (b : Recursive.Body P.old members scope.length)
    (reduce : lowerBodyWith P members c = Recursive.Body.base <$> oldTermWith P c)
    (h : lowerBodyWith P members c = some b) : Guarded (interp := interp) G env b := by
  rw [reduce] at h
  obtain ⟨_, _, rfl⟩ := option_map_some h
  trivial

variable (laws : Laws P I interp)
include laws

theorem ite_calls {test yes no : Raw} (ct : Checked S scope test) (cy : Checked S scope yes)
    (cn : Checked S scope no) (b : Recursive.Body P.old members scope.length)
    (ihy : ∀ b, lowerBodyWith P members cy = some b → obligation I G env cy = true →
      Guarded (interp := interp) G env b)
    (ihn : ∀ b, lowerBodyWith P members cn = some b → obligation I G env cn = true →
      Guarded (interp := interp) G env b)
    (h : (do return .ite (← oldTermWith P ct) (← lowerBodyWith P members cy)
                      (← lowerBodyWith P members cn)) = some b)
    (ob : obligation I G env (.ite ct cy cn) = true) : Guarded (interp := interp) G env b := by
  cases ht : oldTermWith P ct <;> cases hy : lowerBodyWith P members cy <;>
    cases hn : lowerBodyWith P members cn <;> simp only [ht, hy, hn, Option.bind_eq_bind,
      Option.bind_none, Option.bind_some, Option.pure_def, reduceCtorEq] at h
  rename_i tt byes bno
  cases h
  have test := oldTermWith_sound P I interp laws env ct tt ht
  simp only [obligation, Bool.and_eq_true] at ob
  obtain ⟨_, branch⟩ := ob
  refine ⟨fun taken => ?_, fun taken => ?_⟩
  · have hc : ¬ ct.eval I env = Object.nil := fun e => taken (test.trans e)
    simp only [hc, ↓reduceIte] at branch
    exact ihy byes hy branch
  · have hc : ct.eval I env = Object.nil := test.symm.trans taken
    simp only [hc, ↓reduceIte] at branch
    exact ihn bno hn branch

theorem endp_calls {arg yes no : Raw} (declared : S.arity endpName = some (RawArgs.cons arg .nil).arity)
    (ca : Checked S scope arg) (cy : Checked S scope yes) (cn : Checked S scope no)
    (b : Recursive.Body P.old members scope.length)
    (ihy : ∀ b, lowerBodyWith P members cy = some b → obligation I G env cy = true →
      Guarded (interp := interp) G env b)
    (ihn : ∀ b, lowerBodyWith P members cn = some b → obligation I G env cn = true →
      Guarded (interp := interp) G env b)
    (h : (do return .ite (.consp (← oldTermWith P ca)) (← lowerBodyWith P members cn)
                      (← lowerBodyWith P members cy)) = some b)
    (ob : obligation I G env (.ite (.call (.external declared) (.cons ca .nil)) cy cn) = true) :
    Guarded (interp := interp) G env b := by
  cases ht : oldTermWith P ca <;> cases hn : lowerBodyWith P members cn <;>
    cases hy : lowerBodyWith P members cy <;> simp only [ht, hy, hn, Option.bind_eq_bind,
      Option.bind_none, Option.bind_some, Option.pure_def, reduceCtorEq] at h
  rename_i ta bno byes
  cases h
  have sound := oldTermWith_sound P I interp laws env ca ta ht
  have test : (Term.consp ta).eval (objectModel P.old interp) env = Object.ofBool (ca.eval I env).consp := by
    show Object.ofBool (ta.eval (objectModel P.old interp) env).consp = _
    rw [sound]
  have endp : (Checked.call (.external declared) (.cons ca .nil)).eval I env =
      Object.ofBool (!(ca.eval I env).consp) :=
    laws.endp declared ((CheckedArgs.cons ca .nil).eval I env)
  simp only [obligation, Bool.and_eq_true] at ob
  obtain ⟨_, branch⟩ := ob
  rw [endp] at branch
  refine ⟨fun taken => ?_, fun taken => ?_⟩
  · have hc : (ca.eval I env).consp = true := by
      cases hc : (ca.eval I env).consp
      · exact absurd (test.trans (by rw [hc]; rfl)) taken
      · rfl
    simp only [hc, Bool.not_true] at branch
    exact ihn bno hn branch
  · have hc : (ca.eval I env).consp = false := by
      cases hc : (ca.eval I env).consp
      · rfl
      · exact absurd (test.symm.trans taken) (by rw [hc]; exact (by decide : Object.ofBool true ≠ Object.nil))
    simp only [hc, Bool.not_false] at branch
    have : ¬ Object.ofBool true = Object.nil := by decide
    simp only [this, ↓reduceIte] at branch
    exact ihy byes hy branch

omit laws in
theorem pair_calls {hd tl : Raw} (chd : Checked S scope hd) (ctl : Checked S scope tl)
    (ctx : Term P.old 2) (b : Recursive.Body P.old members scope.length)
    (ih1 : ∀ b, lowerBodyWith P members chd = some b → obligation I G env chd = true →
      Guarded (interp := interp) G env b)
    (ih2 : ∀ b, lowerBodyWith P members ctl = some b → obligation I G env ctl = true →
      Guarded (interp := interp) G env b)
    (h : (do
      let left ← lowerBodyWith P members chd
      let right ← lowerBodyWith P members ctl
      return .apply ctx (Fin.cases left (Fin.cases right Fin.elim0))) = some b)
    (ob1 : obligation I G env chd = true) (ob2 : obligation I G env ctl = true) :
    Guarded (interp := interp) G env b := by
  cases h1 : lowerBodyWith P members chd <;> cases h2 : lowerBodyWith P members ctl <;>
    simp only [h1, h2, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
      reduceCtorEq] at h
  rename_i l r
  cases h
  intro i
  refine Fin.cases (ih1 l h1 ob1) (fun j => Fin.cases (ih2 r h2 ob2) (fun k => k.elim0) j) i

theorem call_calls {name : Name} {actuals : RawArgs} (declared : S.arity name = some actuals.arity)
    (args : CheckedArgs S scope actuals) (b : Recursive.Body P.old members scope.length)
    (h : (match members.resolve name actuals.arity with
      | some f => Recursive.Body.call f <$> oldArgsWith P args
      | none => Recursive.Body.base <$> oldTermWith P (.call (.external declared) args)) = some b)
    (ob : obligation I G env (.call (.external declared) args) = true) :
    Guarded (interp := interp) G env b := by
  cases hr : members.resolve name actuals.arity with
  | none =>
    rw [hr] at h
    obtain ⟨_, _, rfl⟩ := option_map_some h
    trivial
  | some f =>
    rw [hr] at h
    obtain ⟨ts, hts, rfl⟩ := option_map_some h
    unfold Signature.resolve at hr
    split at hr
    · rename_i hm
      cases hr
      simp only [obligation, Bool.and_eq_true] at ob
      refine ⟨declared, ?_⟩
      have values : (fun i => (ts i).eval (objectModel P.old interp) env) = args.eval I env :=
        funext (oldArgsWith_sound P I interp laws env args ts hts)
      change G.external ⟨name, declared⟩ (fun i => (ts i).eval (objectModel P.old interp) env) = true
      rw [values]
      exact ob.2
    · cases hr

/-- Bridge: a successful lowering of a body whose checked guard obligations hold satisfies the
member guard at every recursive call on the taken branches. Only the profile laws are assumed. -/
theorem lowerBodyWith_guards :
    ∀ {raw : Raw} (c : Checked S scope raw) (b : Recursive.Body P.old members scope.length),
      lowerBodyWith P members c = some b → obligation I G env c = true →
        Guarded (interp := interp) G env b
  | _, .var slot bound, b, h, _ => base_calls G env (.var slot bound) b rfl h
  | _, .quote value decoded, b, h, _ => base_calls G env (.quote value decoded) b rfl h
  | _, .lambda distinct arity body args, b, h, _ =>
    base_calls G env (.lambda distinct arity body args) b rfl h
  | _, .ite (.call (name := name) callee (.cons arg .nil)) yes no, b, h, ob => by
    cases callee with
    | primitive _ _ binary => exact absurd binary (by simp [RawArgs.arity])
    | external declared =>
      change (if name = endpName then
          (do return .ite (.consp (← oldTermWith P arg)) (← lowerBodyWith P members no)
                (← lowerBodyWith P members yes))
        else
          (do return .ite (← oldTermWith P (.call (.external declared) (.cons arg .nil)))
                (← lowerBodyWith P members yes) (← lowerBodyWith P members no))) = some b at h
      split at h
      · rename_i same
        subst same
        exact endp_calls G env laws declared arg yes no b (lowerBodyWith_guards yes)
          (lowerBodyWith_guards no) h ob
      · exact ite_calls G env laws _ yes no b (lowerBodyWith_guards yes) (lowerBodyWith_guards no) h ob
  | _, .ite (.var s bd) yes no, b, h, ob => ite_calls G env laws (.var s bd) yes no b
      (lowerBodyWith_guards yes) (lowerBodyWith_guards no) h ob
  | _, .ite (.quote v d) yes no, b, h, ob => ite_calls G env laws (.quote v d) yes no b
      (lowerBodyWith_guards yes) (lowerBodyWith_guards no) h ob
  | _, .ite (.ite t1 t2 t3) yes no, b, h, ob => ite_calls G env laws (.ite t1 t2 t3) yes no b
      (lowerBodyWith_guards yes) (lowerBodyWith_guards no) h ob
  | _, .ite (.lambda d a bo ar) yes no, b, h, ob => ite_calls G env laws (.lambda d a bo ar) yes no b
      (lowerBodyWith_guards yes) (lowerBodyWith_guards no) h ob
  | _, .ite (.call callee .nil) yes no, b, h, ob => ite_calls G env laws (.call callee .nil) yes no b
      (lowerBodyWith_guards yes) (lowerBodyWith_guards no) h ob
  | _, .ite (.call callee (.cons a1 (.cons a2 rest))) yes no, b, h, ob =>
    ite_calls G env laws (.call callee (.cons a1 (.cons a2 rest))) yes no b
      (lowerBodyWith_guards yes) (lowerBodyWith_guards no) h ob
  | _, .call (.primitive .cons named binary) (.cons hd (.cons tl .nil)), b, h, ob => by
    simp only [obligation, obligationArgs, Bool.and_eq_true, Bool.and_true] at ob
    exact pair_calls G env hd tl _ b (lowerBodyWith_guards hd) (lowerBodyWith_guards tl) h ob.1.1 ob.1.2
  | _, .call (.primitive .equal named binary) (.cons l (.cons r .nil)), b, h, _ =>
    base_calls G env (.call (.primitive .equal named binary) (.cons l (.cons r .nil))) b rfl h
  | _, .call (.primitive .binaryAdd named binary) (.cons hd (.cons tl .nil)), b, h, ob => by
    change (match P.plus with
      | some plus => do
          let left ← lowerBodyWith P members hd
          let right ← lowerBodyWith P members tl
          return .apply (.app plus (Fin.cases (.var (0 : Fin 2)) (Fin.cases (.var 1) Fin.elim0)))
            (Fin.cases left (Fin.cases right Fin.elim0))
      | none => Recursive.Body.base <$>
          oldTermWith P (.call (.primitive .binaryAdd named binary) (.cons hd (.cons tl .nil)))) =
        some b at h
    cases hp : P.plus with
    | none =>
      rw [hp] at h
      obtain ⟨_, _, rfl⟩ := option_map_some h
      trivial
    | some plus =>
      rw [hp] at h
      simp only [obligation, obligationArgs, Bool.and_eq_true, Bool.and_true] at ob
      exact pair_calls G env hd tl _ b (lowerBodyWith_guards hd) (lowerBodyWith_guards tl) h
        ob.1.1 ob.1.2
  | _, .call (.primitive _ _ binary) .nil, _, _, _ => absurd binary (by decide)
  | _, .call (.primitive _ _ binary) (.cons _ .nil), _, _, _ => absurd binary (by simp [RawArgs.arity])
  | _, .call (.primitive _ _ binary) (.cons _ (.cons _ (.cons _ _))), _, _, _ =>
    absurd binary (by simp [RawArgs.arity])
  | _, .call (.external declared) .nil, b, h, ob => call_calls G env laws declared .nil b h ob
  | _, .call (.external declared) (.cons a .nil), b, h, ob =>
    call_calls G env laws declared (.cons a .nil) b h ob
  | _, .call (.external declared) (.cons a (.cons a' .nil)), b, h, ob =>
    call_calls G env laws declared (.cons a (.cons a' .nil)) b h ob
  | _, .call (.external declared) (.cons a (.cons a' (.cons a'' rest))), b, h, ob =>
    call_calls G env laws declared (.cons a (.cons a' (.cons a'' rest))) b h ob

end Guards

end Silmaril.Proofs.Logic.ACL2.Translated.RecursiveLowering
