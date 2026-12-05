module

public import Silmaril.Proofs.Logic.ACL2.Translated.RecursiveLowering
public import Silmaril.Logic.ACL2.Translated.Guards.Defs

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.Translated.RecursiveLowering

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Translated Silmaril.Logic.ACL2.Translated.Recursive
open Silmaril.Logic.ACL2.Translated.Guards Silmaril.Logic.ACL2.Standard

section OldGuards

variable {S : Signature} {P : Profile} {I : Interpretation S}
  {interp : ∀ {n}, P.old.Symbol n → (Fin n → Object) → Object}
  (G : GuardTable S) {scope : List Name} (env : Fin scope.length → Object)

/-- The reached-old-call guard predicate of a term over the object model of the profile. -/
abbrev OldGuarded (t : Term P.old scope.length) : Prop :=
  oldCallsSatisfy (objectModel P.old interp) env (fun f args => OldGuard G (P := P) f args) t

/-- A projected old call whose arguments are guarded, at a call whose source guard holds. -/
theorem oldCallWith_guards {name : Name} {k : Nat} (declared : S.arity name = some k)
    (args : Fin k → Term P.old scope.length) (values : Fin k → Object)
    (hargs : ∀ i, (args i).eval (objectModel P.old interp) env = values i)
    (guardedArgs : ∀ i, OldGuarded (interp := interp) G env (args i))
    (holds : G.external ⟨name, declared⟩ values = true)
    (t : Term P.old scope.length) (h : oldCallWith P (.external declared) args = some t) :
    OldGuarded (interp := interp) G env t := by
  change (if P.calls ∧ name ∉ reservedNames then (P.old.resolve name k).map (fun f => Term.app f args)
    else none) = some t at h
  split at h
  · cases hr : P.old.resolve name k with
    | none => rw [hr] at h; cases h
    | some f =>
      rw [hr] at h
      cases h
      unfold Signature.resolve at hr
      split at hr
      · cases hr
        refine ⟨guardedArgs, declared, ?_⟩
        rw [funext hargs]
        exact holds
      · cases hr
  · cases h

variable (laws : Laws P I interp)
include laws

/-- Old terms: a projection of a term whose checked obligation holds guards every old call it
reaches. BINARY-+ under `plus` is excluded (`P.plus = none`): its guard is the primitive's. -/
theorem oldTermWith_guards (noPlus : P.plus = none) :
    ∀ {raw : Raw} (c : Checked S scope raw) (t : Term P.old scope.length),
      oldTermWith P c = some t → obligation I G env c = true → OldGuarded (interp := interp) G env t
  | _, .var slot _, t, h, _ => by
    change some (.var slot) = some t at h
    cases h; trivial
  | _, .quote (literal := .symbol name) _ _, t, h, _ => by
    change (if name = Symbol.nil.toName then some .nil else none) = some t at h
    split at h
    · cases h; trivial
    · cases h
  | _, .quote (literal := .integer v) _ _, t, h, _ => by
    change (if P.integers then some (.int v) else none) = some t at h
    split at h
    · cases h; trivial
    · cases h
  | _, .quote (literal := .cons _ _) _ _, t, h, _ => by cases h
  | _, .ite test yes no, t, h, ob => by
    change (do return .ite (← oldTermWith P test) (← oldTermWith P yes) (← oldTermWith P no)) =
      some t at h
    cases ht : oldTermWith P test <;> cases hy : oldTermWith P yes <;>
      cases hn : oldTermWith P no <;> simp only [ht, hy, hn, Option.bind_eq_bind, Option.bind_none,
        Option.bind_some, Option.pure_def, reduceCtorEq] at h
    rename_i tt ty tn
    cases h
    have sound := oldTermWith_sound P I interp laws env test tt ht
    simp only [obligation, Bool.and_eq_true] at ob
    obtain ⟨obt, branch⟩ := ob
    refine ⟨oldTermWith_guards noPlus test tt ht obt, fun taken => ?_, fun taken => ?_⟩
    · have hc : ¬ test.eval I env = Object.nil := fun e => taken (sound.trans e)
      simp only [hc, ↓reduceIte] at branch
      exact oldTermWith_guards noPlus yes ty hy branch
    · have hc : test.eval I env = Object.nil := sound.symm.trans taken
      simp only [hc, ↓reduceIte] at branch
      exact oldTermWith_guards noPlus no tn hn branch
  | _, .lambda _ _ _ _, t, h, _ => by cases h
  | _, .call (.primitive .binaryAdd named binary) (.cons lhs (.cons rhs .nil)), t, h, _ => by
    change (match P.plus with
      | some plus => do
          let left ← oldTermWith P lhs
          let right ← oldTermWith P rhs
          return .app plus (Fin.cases left (Fin.cases right Fin.elim0))
      | none => none) = some t at h
    rw [noPlus] at h
    cases h
  | _, .call (.primitive .cons named binary) (.cons lhs (.cons rhs .nil)), t, h, _ => by
    subst named
    change (if Primitive.cons.name = eqName ∨ Primitive.cons.name = Primitive.equal.name then
      (do return .equal (← oldTermWith P lhs) (← oldTermWith P rhs)) else do
        let left ← oldTermWith P lhs
        let right ← oldTermWith P rhs
        oldCallWith P (.primitive .cons rfl binary) (Fin.cases left (Fin.cases right Fin.elim0))) =
      some t at h
    split at h
    · rename_i which; exact absurd which (by decide)
    · cases hl : oldTermWith P lhs <;> cases hr : oldTermWith P rhs <;>
        simp only [hl, hr, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq] at h
      cases h
  | _, .call (.primitive .equal named binary) (.cons lhs (.cons rhs .nil)), t, h, ob => by
    subst named
    change (if Primitive.equal.name = eqName ∨ Primitive.equal.name = Primitive.equal.name then
      (do return .equal (← oldTermWith P lhs) (← oldTermWith P rhs)) else none) = some t at h
    simp only [or_true, ite_true] at h
    cases hl : oldTermWith P lhs <;> cases hr : oldTermWith P rhs <;>
      simp only [hl, hr, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
        reduceCtorEq] at h
    rename_i tl tr
    cases h
    simp only [obligation, obligationArgs, Bool.and_eq_true, Bool.and_true] at ob
    exact ⟨oldTermWith_guards noPlus lhs tl hl ob.1.1, oldTermWith_guards noPlus rhs tr hr ob.1.2⟩
  | _, .call (.primitive _ _ binary) .nil, _, _, _ => absurd binary (by decide)
  | _, .call (.primitive _ _ binary) (.cons _ .nil), _, _, _ => absurd binary (by simp [RawArgs.arity])
  | _, .call (.primitive _ _ binary) (.cons _ (.cons _ (.cons _ _))), _, _, _ =>
    absurd binary (by simp [RawArgs.arity])
  | _, .call (.external _) .nil, t, h, _ => by cases h
  | _, .call (name := name) (.external declared) (.cons arg .nil), t, h, ob => by
    change (do
      let t ← oldTermWith P arg
      if name = conspName then some (.consp t)
      else if name = cdrName then some (.cdr t)
      else if name = carName then some (.car t)
      else oldCallWith P (.external declared) (Fin.cases t Fin.elim0)) = some t at h
    simp only [obligation, obligationArgs, Bool.and_eq_true, Bool.and_true] at ob
    obtain ⟨oba, guard⟩ := ob
    cases ha : oldTermWith P arg with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h
      have sound := oldTermWith_sound P I interp laws env arg ta ha
      have inner := oldTermWith_guards noPlus arg ta ha oba
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · cases h; exact inner
      · split at h
        · cases h; exact inner
        · split at h
          · cases h; exact inner
          · exact oldCallWith_guards G env declared _ _
              (fun i => Fin.cases sound (fun j => j.elim0) i)
              (fun i => Fin.cases inner (fun j => j.elim0) i) guard t h
  | _, .call (name := name) (.external declared) (.cons lhs (.cons rhs .nil)), t, h, ob => by
    change (if name = eqName ∨ name = Primitive.equal.name then
      (do return .equal (← oldTermWith P lhs) (← oldTermWith P rhs)) else do
        let left ← oldTermWith P lhs
        let right ← oldTermWith P rhs
        oldCallWith P (.external declared) (Fin.cases left (Fin.cases right Fin.elim0))) = some t at h
    simp only [obligation, obligationArgs, Bool.and_eq_true, Bool.and_true] at ob
    obtain ⟨⟨obl, obr⟩, guard⟩ := ob
    cases hl : oldTermWith P lhs <;> cases hr : oldTermWith P rhs <;>
      simp only [hl, hr, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
        reduceCtorEq, ite_self] at h
    rename_i tl tr
    have gl := oldTermWith_guards noPlus lhs tl hl obl
    have gr := oldTermWith_guards noPlus rhs tr hr obr
    split at h
    · cases h; exact ⟨gl, gr⟩
    · exact oldCallWith_guards G env declared _ _
        (fun i => Fin.cases (oldTermWith_sound P I interp laws env lhs tl hl)
          (fun j => Fin.cases (oldTermWith_sound P I interp laws env rhs tr hr) (fun l => l.elim0) j) i)
        (fun i => Fin.cases gl (fun j => Fin.cases gr (fun l => l.elim0) j) i) guard t h
  | _, .call (.external _) (.cons _ (.cons _ (.cons _ _))), t, h, _ => by cases h

theorem oldArgsWith_guards (noPlus : P.plus = none) :
    ∀ {raw : RawArgs} (c : CheckedArgs S scope raw) (ts : Fin raw.arity → Term P.old scope.length),
      oldArgsWith P c = some ts → obligationArgs I G env c = true →
        ∀ i, OldGuarded (interp := interp) G env (ts i)
  | _, .nil, _, _, _, i => i.elim0
  | _, .cons head tail, ts, h, ob, i => by
    change (do return Fin.cases (← oldTermWith P head) (← oldArgsWith P tail)) = some ts at h
    cases hh : oldTermWith P head <;> cases ht : oldArgsWith P tail <;>
      simp only [hh, ht, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
        reduceCtorEq] at h
    rename_i th tt
    cases h
    simp only [obligationArgs, Bool.and_eq_true] at ob
    refine Fin.cases ?_ (fun j => ?_) i
    · exact oldTermWith_guards G env laws noPlus head th hh ob.1
    · exact oldArgsWith_guards noPlus tail tt ht ob.2 j

end OldGuards

section BodyOldGuards

variable {S : Signature} {P : Profile} {I : Interpretation S}
  {interp : ∀ {n}, P.old.Symbol n → (Fin n → Object) → Object} {members : Signature}
  (G : GuardTable S) {scope : List Name} (env : Fin scope.length → Object)

/-- The reached-old-call guard predicate of a lowered body over the object model of the profile. -/
abbrev BodyOldGuarded (b : Recursive.Body P.old members scope.length) : Prop :=
  bodyOldCallsSatisfy (objectModel P.old interp) env (fun f args => OldGuard G (P := P) f args) b

variable (laws : Laws P I interp) (noPlus : P.plus = none)
include laws noPlus

theorem base_old {raw : Raw} (c : Checked S scope raw) (b : Recursive.Body P.old members scope.length)
    (reduce : lowerBodyWith P members c = Recursive.Body.base <$> oldTermWith P c)
    (h : lowerBodyWith P members c = some b) (ob : obligation I G env c = true) :
    BodyOldGuarded (interp := interp) G env b := by
  rw [reduce] at h
  obtain ⟨t, ht, rfl⟩ := option_map_some h
  exact oldTermWith_guards G env laws noPlus c t ht ob

theorem ite_old {test yes no : Raw} (ct : Checked S scope test) (cy : Checked S scope yes)
    (cn : Checked S scope no) (b : Recursive.Body P.old members scope.length)
    (ihy : ∀ b, lowerBodyWith P members cy = some b → obligation I G env cy = true →
      BodyOldGuarded (interp := interp) G env b)
    (ihn : ∀ b, lowerBodyWith P members cn = some b → obligation I G env cn = true →
      BodyOldGuarded (interp := interp) G env b)
    (h : (do return .ite (← oldTermWith P ct) (← lowerBodyWith P members cy)
                      (← lowerBodyWith P members cn)) = some b)
    (ob : obligation I G env (.ite ct cy cn) = true) : BodyOldGuarded (interp := interp) G env b := by
  cases ht : oldTermWith P ct <;> cases hy : lowerBodyWith P members cy <;>
    cases hn : lowerBodyWith P members cn <;> simp only [ht, hy, hn, Option.bind_eq_bind,
      Option.bind_none, Option.bind_some, Option.pure_def, reduceCtorEq] at h
  rename_i tt byes bno
  cases h
  have test := oldTermWith_sound P I interp laws env ct tt ht
  simp only [obligation, Bool.and_eq_true] at ob
  obtain ⟨obt, branch⟩ := ob
  refine ⟨oldTermWith_guards G env laws noPlus ct tt ht obt, fun taken => ?_, fun taken => ?_⟩
  · have hc : ¬ ct.eval I env = Object.nil := fun e => taken (test.trans e)
    simp only [hc, ↓reduceIte] at branch
    exact ihy byes hy branch
  · have hc : ct.eval I env = Object.nil := test.symm.trans taken
    simp only [hc, ↓reduceIte] at branch
    exact ihn bno hn branch

theorem endp_old {arg yes no : Raw} (declared : S.arity endpName = some (RawArgs.cons arg .nil).arity)
    (ca : Checked S scope arg) (cy : Checked S scope yes) (cn : Checked S scope no)
    (b : Recursive.Body P.old members scope.length)
    (ihy : ∀ b, lowerBodyWith P members cy = some b → obligation I G env cy = true →
      BodyOldGuarded (interp := interp) G env b)
    (ihn : ∀ b, lowerBodyWith P members cn = some b → obligation I G env cn = true →
      BodyOldGuarded (interp := interp) G env b)
    (h : (do return .ite (.consp (← oldTermWith P ca)) (← lowerBodyWith P members cn)
                      (← lowerBodyWith P members cy)) = some b)
    (ob : obligation I G env (.ite (.call (.external declared) (.cons ca .nil)) cy cn) = true) :
    BodyOldGuarded (interp := interp) G env b := by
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
  obtain ⟨obt, branch⟩ := ob
  simp only [obligationArgs, Bool.and_true] at obt
  rw [endp] at branch
  refine ⟨oldTermWith_guards G env laws noPlus ca ta ht obt.1, fun taken => ?_, fun taken => ?_⟩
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

omit laws noPlus in
theorem pair_old {hd tl : Raw} (chd : Checked S scope hd) (ctl : Checked S scope tl)
    (ctx : Term P.old 2) (b : Recursive.Body P.old members scope.length)
    (ih1 : ∀ b, lowerBodyWith P members chd = some b → obligation I G env chd = true →
      BodyOldGuarded (interp := interp) G env b)
    (ih2 : ∀ b, lowerBodyWith P members ctl = some b → obligation I G env ctl = true →
      BodyOldGuarded (interp := interp) G env b)
    (h : (do
      let left ← lowerBodyWith P members chd
      let right ← lowerBodyWith P members ctl
      return .apply ctx (Fin.cases left (Fin.cases right Fin.elim0))) = some b)
    (ob1 : obligation I G env chd = true) (ob2 : obligation I G env ctl = true) :
    BodyOldGuarded (interp := interp) G env b := by
  cases h1 : lowerBodyWith P members chd <;> cases h2 : lowerBodyWith P members ctl <;>
    simp only [h1, h2, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
      reduceCtorEq] at h
  rename_i l r
  cases h
  intro i
  refine Fin.cases (ih1 l h1 ob1) (fun j => Fin.cases (ih2 r h2 ob2) (fun k => k.elim0) j) i

theorem call_old {name : Name} {actuals : RawArgs} (declared : S.arity name = some actuals.arity)
    (args : CheckedArgs S scope actuals) (b : Recursive.Body P.old members scope.length)
    (h : (match members.resolve name actuals.arity with
      | some f => Recursive.Body.call f <$> oldArgsWith P args
      | none => Recursive.Body.base <$> oldTermWith P (.call (.external declared) args)) = some b)
    (ob : obligation I G env (.call (.external declared) args) = true) :
    BodyOldGuarded (interp := interp) G env b := by
  cases hr : members.resolve name actuals.arity with
  | none =>
    rw [hr] at h
    obtain ⟨t, ht, rfl⟩ := option_map_some h
    exact oldTermWith_guards G env laws noPlus _ t ht ob
  | some f =>
    rw [hr] at h
    obtain ⟨ts, hts, rfl⟩ := option_map_some h
    simp only [obligation, Bool.and_eq_true] at ob
    exact oldArgsWith_guards G env laws noPlus args ts hts ob.1

/-- Bridge for old calls: a successful lowering of a body whose checked guard obligations hold
satisfies, at every old-symbol call it reaches outside contexts, the source guard of that name at
the call's arguments. Only the profile laws and `P.plus = none` are assumed. -/
theorem lowerBodyWith_oldGuards :
    ∀ {raw : Raw} (c : Checked S scope raw) (b : Recursive.Body P.old members scope.length),
      lowerBodyWith P members c = some b → obligation I G env c = true →
        BodyOldGuarded (interp := interp) G env b
  | _, .var slot bound, b, h, ob => base_old G env laws noPlus (.var slot bound) b rfl h ob
  | _, .quote value decoded, b, h, ob => base_old G env laws noPlus (.quote value decoded) b rfl h ob
  | _, .lambda distinct arity body args, b, h, ob =>
    base_old G env laws noPlus (.lambda distinct arity body args) b rfl h ob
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
        exact endp_old G env laws noPlus declared arg yes no b (lowerBodyWith_oldGuards yes)
          (lowerBodyWith_oldGuards no) h ob
      · exact ite_old G env laws noPlus _ yes no b (lowerBodyWith_oldGuards yes)
          (lowerBodyWith_oldGuards no) h ob
  | _, .ite (.var s bd) yes no, b, h, ob => ite_old G env laws noPlus (.var s bd) yes no b
      (lowerBodyWith_oldGuards yes) (lowerBodyWith_oldGuards no) h ob
  | _, .ite (.quote v d) yes no, b, h, ob => ite_old G env laws noPlus (.quote v d) yes no b
      (lowerBodyWith_oldGuards yes) (lowerBodyWith_oldGuards no) h ob
  | _, .ite (.ite t1 t2 t3) yes no, b, h, ob => ite_old G env laws noPlus (.ite t1 t2 t3) yes no b
      (lowerBodyWith_oldGuards yes) (lowerBodyWith_oldGuards no) h ob
  | _, .ite (.lambda d a bo ar) yes no, b, h, ob => ite_old G env laws noPlus (.lambda d a bo ar) yes no b
      (lowerBodyWith_oldGuards yes) (lowerBodyWith_oldGuards no) h ob
  | _, .ite (.call callee .nil) yes no, b, h, ob => ite_old G env laws noPlus (.call callee .nil) yes no b
      (lowerBodyWith_oldGuards yes) (lowerBodyWith_oldGuards no) h ob
  | _, .ite (.call callee (.cons a1 (.cons a2 rest))) yes no, b, h, ob =>
    ite_old G env laws noPlus (.call callee (.cons a1 (.cons a2 rest))) yes no b
      (lowerBodyWith_oldGuards yes) (lowerBodyWith_oldGuards no) h ob
  | _, .call (.primitive .cons named binary) (.cons hd (.cons tl .nil)), b, h, ob => by
    simp only [obligation, obligationArgs, Bool.and_eq_true, Bool.and_true] at ob
    exact pair_old G env hd tl _ b (lowerBodyWith_oldGuards hd) (lowerBodyWith_oldGuards tl) h
      ob.1.1 ob.1.2
  | _, .call (.primitive .equal named binary) (.cons l (.cons r .nil)), b, h, ob =>
    base_old G env laws noPlus (.call (.primitive .equal named binary) (.cons l (.cons r .nil))) b rfl h ob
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
    rw [noPlus] at h
    obtain ⟨t, ht, rfl⟩ := option_map_some h
    exact oldTermWith_guards G env laws noPlus _ t ht ob
  | _, .call (.primitive _ _ binary) .nil, _, _, _ => absurd binary (by decide)
  | _, .call (.primitive _ _ binary) (.cons _ .nil), _, _, _ => absurd binary (by simp [RawArgs.arity])
  | _, .call (.primitive _ _ binary) (.cons _ (.cons _ (.cons _ _))), _, _, _ =>
    absurd binary (by simp [RawArgs.arity])
  | _, .call (.external declared) .nil, b, h, ob => call_old G env laws noPlus declared .nil b h ob
  | _, .call (.external declared) (.cons a .nil), b, h, ob =>
    call_old G env laws noPlus declared (.cons a .nil) b h ob
  | _, .call (.external declared) (.cons a (.cons a' .nil)), b, h, ob =>
    call_old G env laws noPlus declared (.cons a (.cons a' .nil)) b h ob
  | _, .call (.external declared) (.cons a (.cons a' (.cons a'' rest))), b, h, ob =>
    call_old G env laws noPlus declared (.cons a (.cons a' (.cons a'' rest))) b h ob

end BodyOldGuards

end Silmaril.Proofs.Logic.ACL2.Translated.RecursiveLowering
