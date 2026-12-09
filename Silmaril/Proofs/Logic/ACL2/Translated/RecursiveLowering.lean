module

public import Silmaril.Logic.ACL2.Translated.Recursive.Defs

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.Translated.RecursiveLowering

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Translated Silmaril.Logic.ACL2.Translated.Recursive
open Silmaril.Logic.ACL2.Standard

variable {S : Signature} (P : Profile) (I : Interpretation S)
  (interp : ∀ {n}, P.old.Symbol n → (Fin n → Object) → Object)

theorem nil_decoded {value : Object}
    (decoded : (Literal.symbol Symbol.nil.toName).value? = some value) : value = Object.nil := by
  have : (Literal.symbol Symbol.nil.toName).value? = some Object.nil := by decide
  rw [this] at decoded
  exact (Option.some.inj decoded).symm

theorem integer_decoded {v : Int} {value : Object}
    (decoded : (Literal.integer v).value? = some value) : value = Object.integer v :=
  (Option.some.inj decoded).symm

/-- A projected call to an old symbol evaluates, in the object model of the profile, to the source's
call, by the profile's old-call law. -/
theorem oldCallWith_sound (laws : Laws P I interp) {name : Name} {k n : Nat}
    (declared : S.arity name = some k) (args : Fin k → Term P.old n) (env : Fin n → Object)
    (values : Fin k → Object) (hargs : ∀ i, (args i).eval (objectModel P.old interp) env = values i)
    (t : Term P.old n) (h : oldCallWith P (.external declared) args = some t) :
    t.eval (objectModel P.old interp) env = I ⟨name, declared⟩ values := by
  change (if P.calls ∧ name ∉ reservedNames then (P.old.resolve name k).map (fun f => Term.app f args)
    else none) = some t at h
  split at h
  · rename_i allowed
    have calls := allowed.1
    cases hr : P.old.resolve name k with
    | none => rw [hr] at h; cases h
    | some f =>
      rw [hr] at h
      cases h
      unfold Signature.resolve at hr
      split at hr
      · rename_i hm
        cases hr
        change interp ⟨name, hm⟩ (fun j => (args j).eval (objectModel P.old interp) env) = _
        rw [funext hargs]
        exact (laws.old calls ⟨name, hm⟩ declared values).symm
      · cases hr
  · cases h

/-- Old terms: a successful projection evaluates, in the object model of the profile, to the
checked source's value. -/
theorem oldTermWith_sound (laws : Laws P I interp) {scope : List Name}
    (env : Fin scope.length → Object) :
    ∀ {raw : Raw} (c : Checked S scope raw) (t : Term P.old scope.length),
      oldTermWith P c = some t → t.eval (objectModel P.old interp) env = c.eval I env
  | _, .var slot _, t, h => by
    change some (.var slot) = some t at h
    cases h; rfl
  | _, .quote (literal := .symbol name) value decoded, t, h => by
    change (if name = Symbol.nil.toName then some .nil else none) = some t at h
    split at h
    · rename_i same
      subst same
      cases h
      exact (nil_decoded decoded).symm
    · cases h
  | _, .quote (literal := .integer v) value decoded, t, h => by
    change (if P.integers then some (.int v) else none) = some t at h
    split at h
    · cases h
      exact (integer_decoded decoded).symm
    · cases h
  | _, .quote (literal := .cons _ _) _ _, t, h => by cases h
  | _, .ite test yes no, t, h => by
    change (do return .ite (← oldTermWith P test) (← oldTermWith P yes) (← oldTermWith P no)) =
      some t at h
    cases ht : oldTermWith P test <;> cases hy : oldTermWith P yes <;>
      cases hn : oldTermWith P no <;> simp only [ht, hy, hn, Option.bind_eq_bind, Option.bind_none,
        Option.bind_some, Option.pure_def, reduceCtorEq] at h
    rename_i tt ty tn
    cases h
    simp only [Term.eval]
    rw [oldTermWith_sound laws env test tt ht, oldTermWith_sound laws env yes ty hy,
      oldTermWith_sound laws env no tn hn]
    rfl
  | _, .lambda _ _ _ _, t, h => by cases h
  | _, .call (.primitive .binaryAdd named binary) (.cons lhs (.cons rhs .nil)), t, h => by
    change (match P.plus with
      | some plus => do
          let left ← oldTermWith P lhs
          let right ← oldTermWith P rhs
          return .app plus (Fin.cases left (Fin.cases right Fin.elim0))
      | none => none) = some t at h
    cases hp : P.plus with
    | none => rw [hp] at h; cases h
    | some plus =>
      rw [hp] at h
      cases hl : oldTermWith P lhs <;> cases hr : oldTermWith P rhs <;>
        simp only [hl, hr, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
          reduceCtorEq] at h
      rename_i tl tr
      cases h
      refine (laws.plus plus hp _).trans ?_
      change (tl.eval (objectModel P.old interp) env).binaryAdd (tr.eval (objectModel P.old interp) env) = _
      rw [oldTermWith_sound laws env lhs tl hl, oldTermWith_sound laws env rhs tr hr]
      rfl
  | _, .call (.primitive .cons named binary) (.cons lhs (.cons rhs .nil)), t, h => by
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
  | _, .call (.primitive .equal named binary) (.cons lhs (.cons rhs .nil)), t, h => by
    subst named
    change (if Primitive.equal.name = eqName ∨ Primitive.equal.name = Primitive.equal.name then
      (do return .equal (← oldTermWith P lhs) (← oldTermWith P rhs)) else none) = some t at h
    simp only [or_true, ite_true] at h
    cases hl : oldTermWith P lhs <;> cases hr : oldTermWith P rhs <;>
      simp only [hl, hr, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
        reduceCtorEq] at h
    rename_i tl tr
    cases h
    simp only [Term.eval]
    rw [oldTermWith_sound laws env lhs tl hl, oldTermWith_sound laws env rhs tr hr]
    rfl
  | _, .call (.primitive _ _ binary) .nil, _, _ => absurd binary (by decide)
  | _, .call (.primitive _ _ binary) (.cons _ .nil), _, _ => absurd binary (by simp [RawArgs.arity])
  | _, .call (.primitive _ _ binary) (.cons _ (.cons _ (.cons _ _))), _, _ =>
    absurd binary (by simp [RawArgs.arity])
  | _, .call (.external _) .nil, t, h => by cases h
  | _, .call (name := name) (.external declared) (.cons arg .nil), t, h => by
    change (do
      let t ← oldTermWith P arg
      if name = conspName then some (.consp t)
      else if name = cdrName then some (.cdr t)
      else if name = carName then some (.car t)
      else oldCallWith P (.external declared) (Fin.cases t Fin.elim0)) = some t at h
    cases ha : oldTermWith P arg with
    | none => rw [ha] at h; cases h
    | some ta =>
      rw [ha] at h
      have sound := oldTermWith_sound laws env arg ta ha
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i same; subst same; cases h
        show Object.ofBool (ta.eval (objectModel P.old interp) env).consp = _
        rw [sound]
        exact (laws.consp declared ((CheckedArgs.cons arg .nil).eval I env)).symm
      · split at h
        · rename_i _ same; subst same; cases h
          show (ta.eval (objectModel P.old interp) env).cdr = _
          rw [sound]
          exact (laws.cdr declared ((CheckedArgs.cons arg .nil).eval I env)).symm
        · split at h
          · rename_i _ _ same; subst same; cases h
            show (ta.eval (objectModel P.old interp) env).car = _
            rw [sound]
            exact (laws.car declared ((CheckedArgs.cons arg .nil).eval I env)).symm
          · exact oldCallWith_sound P I interp laws declared _ env _
              (fun i => Fin.cases sound (fun j => j.elim0) i) t h
  | _, .call (name := name) (.external declared) (.cons lhs (.cons rhs .nil)), t, h => by
    change (if name = eqName ∨ name = Primitive.equal.name then
      (do return .equal (← oldTermWith P lhs) (← oldTermWith P rhs)) else do
        let left ← oldTermWith P lhs
        let right ← oldTermWith P rhs
        oldCallWith P (.external declared) (Fin.cases left (Fin.cases right Fin.elim0))) = some t at h
    split at h
    · rename_i which
      cases hl : oldTermWith P lhs <;> cases hr : oldTermWith P rhs <;>
        simp only [hl, hr, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
          reduceCtorEq] at h
      rename_i tl tr
      cases h
      show Object.equal (tl.eval (objectModel P.old interp) env) (tr.eval (objectModel P.old interp) env) = _
      rw [oldTermWith_sound laws env lhs tl hl, oldTermWith_sound laws env rhs tr hr]
      rcases which with same | same <;> subst same
      · exact (laws.eq declared ((CheckedArgs.cons lhs (.cons rhs .nil)).eval I env)).symm
      · exact (laws.equal declared ((CheckedArgs.cons lhs (.cons rhs .nil)).eval I env)).symm
    · cases hl : oldTermWith P lhs <;> cases hr : oldTermWith P rhs <;>
        simp only [hl, hr, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq] at h
      rename_i tl tr
      have sl := oldTermWith_sound laws env lhs tl hl
      have sr := oldTermWith_sound laws env rhs tr hr
      exact oldCallWith_sound P I interp laws declared _ env _
        (fun i => Fin.cases sl (fun j => Fin.cases sr (fun l => l.elim0) j) i) t h
  | _, .call (.external _) (.cons _ (.cons _ (.cons _ _))), t, h => by cases h

theorem oldArgsWith_sound (laws : Laws P I interp) {scope : List Name}
    (env : Fin scope.length → Object) :
    ∀ {raw : RawArgs} (c : CheckedArgs S scope raw) (ts : Fin raw.arity → Term P.old scope.length),
      oldArgsWith P c = some ts → ∀ i, (ts i).eval (objectModel P.old interp) env = c.eval I env i
  | _, .nil, _, _, i => i.elim0
  | _, .cons head tail, ts, h, i => by
    change (do return Fin.cases (← oldTermWith P head) (← oldArgsWith P tail)) = some ts at h
    cases hh : oldTermWith P head <;> cases ht : oldArgsWith P tail <;>
      simp only [hh, ht, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
        reduceCtorEq] at h
    rename_i th tt
    cases h
    refine Fin.cases ?_ (fun j => ?_) i
    · exact oldTermWith_sound P I interp laws env head th hh
    · exact oldArgsWith_sound laws env tail tt ht j

/-! Bodies. Member calls are evaluated by a supplied semantics `recur`; no termination is assumed. -/

variable {members : Signature} (recur : Recursive.Call members Object → Object)


/-- `evalWith` does not depend on which predicate the calls are checked against. -/
theorem evalWith_irrel {M : Model P.old} {n : Nat} (env : Fin n → M.primitives.Value)
    (g : Recursive.Call members M.primitives.Value → M.primitives.Value)
    {p q : Recursive.Call members M.primitives.Value → Prop} (b : Recursive.Body P.old members n)
    (hp : b.CallsSatisfy M env p) (hq : b.CallsSatisfy M env q) :
    b.evalWith M env (fun state (_ : p state) => g state) hp =
      b.evalWith M env (fun state (_ : q state) => g state) hq := by
  induction b with
  | base => rfl
  | call => rfl
  | apply context args ih =>
    simp only [Recursive.Body.evalWith]
    exact congrArg (fun values => context.eval M values) (funext fun i => ih i (hp i) (hq i))
  | ite test yes no ihy ihn =>
    simp only [Recursive.Body.evalWith]
    split
    · exact ihn _ _
    · exact ihy _ _

theorem option_map_some {α β : Type} {f : α → β} {x : Option α} {y : β} (h : f <$> x = some y) :
    ∃ a, x = some a ∧ f a = y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

section
variable {P I interp recur}
variable (laws : Laws P I interp) {scope : List Name} (env : Fin scope.length → Object)
include laws

theorem base_case {raw : Raw} (c : Checked S scope raw) (b : Recursive.Body P.old members scope.length)
    (reduce : lowerBodyWith P members c = Recursive.Body.base <$> oldTermWith P c)
    (h : lowerBodyWith P members c = some b) : run P interp recur env b = c.eval I env := by
  rw [reduce] at h
  obtain ⟨t, ht, rfl⟩ := option_map_some h
  exact oldTermWith_sound P I interp laws env c t ht

theorem ite_case {test yes no : Raw} (ct : Checked S scope test) (cy : Checked S scope yes)
    (cn : Checked S scope no) (b : Recursive.Body P.old members scope.length)
    (ihy : ∀ b, lowerBodyWith P members cy = some b → run P interp recur env b = cy.eval I env)
    (ihn : ∀ b, lowerBodyWith P members cn = some b → run P interp recur env b = cn.eval I env)
    (h : (do return .ite (← oldTermWith P ct) (← lowerBodyWith P members cy)
                      (← lowerBodyWith P members cn)) = some b) :
    run P interp recur env b = (Checked.ite ct cy cn).eval I env := by
  cases ht : oldTermWith P ct <;> cases hy : lowerBodyWith P members cy <;>
    cases hn : lowerBodyWith P members cn <;> simp only [ht, hy, hn, Option.bind_eq_bind,
      Option.bind_none, Option.bind_some, Option.pure_def, reduceCtorEq] at h
  rename_i tt byes bn
  cases h
  have test := oldTermWith_sound P I interp laws env ct tt ht
  simp only [run, Recursive.Body.evalWith, Checked.eval]
  by_cases hc : ct.eval I env = Object.nil
  · have hz : tt.eval (objectModel P.old interp) env = (objectModel P.old interp).primitives.nil :=
      test.trans hc
    simp only [hz, dite_true]
    simp only [hc, ite_true]
    exact ihn bn hn
  · have hz : ¬ tt.eval (objectModel P.old interp) env = (objectModel P.old interp).primitives.nil :=
      fun e => hc (test.symm.trans e)
    simp only [hz, dite_false]
    simp only [hc, ite_false]
    exact ihy byes hy

theorem endp_case {arg yes no : Raw} (declared : S.arity endpName = some (RawArgs.cons arg .nil).arity)
    (ca : Checked S scope arg) (cy : Checked S scope yes) (cn : Checked S scope no)
    (b : Recursive.Body P.old members scope.length)
    (ihy : ∀ b, lowerBodyWith P members cy = some b → run P interp recur env b = cy.eval I env)
    (ihn : ∀ b, lowerBodyWith P members cn = some b → run P interp recur env b = cn.eval I env)
    (h : (do return .ite (.consp (← oldTermWith P ca)) (← lowerBodyWith P members cn)
                      (← lowerBodyWith P members cy)) = some b) :
    run P interp recur env b =
      (Checked.ite (.call (.external declared) (.cons ca .nil)) cy cn).eval I env := by
  cases ht : oldTermWith P ca <;> cases hn : lowerBodyWith P members cn <;>
    cases hy : lowerBodyWith P members cy <;> simp only [ht, hy, hn, Option.bind_eq_bind,
      Option.bind_none, Option.bind_some, Option.pure_def, reduceCtorEq] at h
  rename_i ta bn byes
  cases h
  have sound := oldTermWith_sound P I interp laws env ca ta ht
  have test : (Term.consp ta).eval (objectModel P.old interp) env = Object.ofBool (ca.eval I env).consp := by
    show Object.ofBool (ta.eval (objectModel P.old interp) env).consp = _
    rw [sound]
  have endp : (Checked.call (.external declared) (.cons ca .nil)).eval I env =
      Object.ofBool (!(ca.eval I env).consp) :=
    laws.endp declared ((CheckedArgs.cons ca .nil).eval I env)
  simp only [run, Recursive.Body.evalWith]
  show _ = (if (Checked.call (.external declared) (.cons ca .nil)).eval I env = Object.nil then
    cn.eval I env else cy.eval I env)
  rw [endp]
  cases hc : (ca.eval I env).consp
  · have hz : (Term.consp ta).eval (objectModel P.old interp) env =
        (objectModel P.old interp).primitives.nil := by rw [test, hc]; rfl
    simp only [hz, dite_true]
    split
    · rename_i bad; exact absurd bad (by decide)
    · exact ihy byes hy
  · have hz : ¬ (Term.consp ta).eval (objectModel P.old interp) env =
        (objectModel P.old interp).primitives.nil := by
      rw [test, hc]; exact (by decide : Object.ofBool true ≠ Object.nil)
    simp only [hz, dite_false]
    split
    · exact ihn bn hn
    · rename_i bad; exact absurd rfl bad

omit laws in
theorem cons_case {name : Name} {hd tl : Raw} (named : Primitive.cons.name = name)
    (binary : (RawArgs.cons hd (.cons tl .nil)).arity = 2)
    (chd : Checked S scope hd) (ctl : Checked S scope tl) (b : Recursive.Body P.old members scope.length)
    (ih1 : ∀ b, lowerBodyWith P members chd = some b → run P interp recur env b = chd.eval I env)
    (ih2 : ∀ b, lowerBodyWith P members ctl = some b → run P interp recur env b = ctl.eval I env)
    (h : (do
      let left ← lowerBodyWith P members chd
      let right ← lowerBodyWith P members ctl
      return .apply (.cons (.var (0 : Fin 2)) (.var 1)) (Fin.cases left (Fin.cases right Fin.elim0))) =
        some b) :
    run P interp recur env b =
      (Checked.call (.primitive .cons named binary) (.cons chd (.cons ctl .nil))).eval I env := by
  cases h1 : lowerBodyWith P members chd <;> cases h2 : lowerBodyWith P members ctl <;>
    simp only [h1, h2, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
      reduceCtorEq] at h
  rename_i l r
  cases h
  show Object.cons (run P interp recur env l) (run P interp recur env r) = Object.cons (chd.eval I env) (ctl.eval I env)
  rw [ih1 l h1, ih2 r h2]

theorem plus_case {hd tl : Raw} (plus : P.old.Symbol 2) (hp : P.plus = some plus)
    {name : Name} (named : Primitive.binaryAdd.name = name)
    (binary : (RawArgs.cons hd (.cons tl .nil)).arity = 2)
    (chd : Checked S scope hd) (ctl : Checked S scope tl) (b : Recursive.Body P.old members scope.length)
    (ih1 : ∀ b, lowerBodyWith P members chd = some b → run P interp recur env b = chd.eval I env)
    (ih2 : ∀ b, lowerBodyWith P members ctl = some b → run P interp recur env b = ctl.eval I env)
    (h : (do
      let left ← lowerBodyWith P members chd
      let right ← lowerBodyWith P members ctl
      return .apply (.app plus (Fin.cases (.var (0 : Fin 2)) (Fin.cases (.var 1) Fin.elim0)))
        (Fin.cases left (Fin.cases right Fin.elim0))) = some b) :
    run P interp recur env b =
      (Checked.call (.primitive .binaryAdd named binary) (.cons chd (.cons ctl .nil))).eval I env := by
  cases h1 : lowerBodyWith P members chd <;> cases h2 : lowerBodyWith P members ctl <;>
    simp only [h1, h2, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
      reduceCtorEq] at h
  rename_i l r
  cases h
  refine (laws.plus plus hp _).trans ?_
  show (run P interp recur env l).binaryAdd (run P interp recur env r) =
    (chd.eval I env).binaryAdd (ctl.eval I env)
  rw [ih1 l h1, ih2 r h2]

theorem call_case (memberLaw : MemberLaw I recur) {name : Name} {actuals : RawArgs}
    (declared : S.arity name = some actuals.arity) (args : CheckedArgs S scope actuals)
    (b : Recursive.Body P.old members scope.length)
    (h : (match members.resolve name actuals.arity with
      | some f => Recursive.Body.call f <$> oldArgsWith P args
      | none => Recursive.Body.base <$> oldTermWith P (.call (.external declared) args)) = some b) :
    run P interp recur env b = (Checked.call (.external declared) args).eval I env := by
  cases hr : members.resolve name actuals.arity with
  | none =>
    rw [hr] at h
    obtain ⟨t, ht, rfl⟩ := option_map_some h
    exact oldTermWith_sound P I interp laws env _ t ht
  | some f =>
    rw [hr] at h
    obtain ⟨ts, hts, rfl⟩ := option_map_some h
    unfold Signature.resolve at hr
    split at hr
    · rename_i hm
      cases hr
      refine Eq.trans ?_ (memberLaw ⟨name, hm⟩ declared (args.eval I env)).symm
      show recur ⟨actuals.arity, ⟨name, hm⟩, fun i => (ts i).eval (objectModel P.old interp) env⟩ = _
      congr 2
      exact funext (oldArgsWith_sound P I interp laws env args ts hts)
    · cases hr

/-- Bodies: a successful lowering, run with the member semantics `recur`, evaluates to the checked
source's value, given the profile laws and the member-call law. -/
theorem lowerBodyWith_sound (memberLaw : MemberLaw I recur) :
    ∀ {raw : Raw} (c : Checked S scope raw) (b : Recursive.Body P.old members scope.length),
      lowerBodyWith P members c = some b → run P interp recur env b = c.eval I env
  | _, .var slot bound, b, h => base_case laws env (.var slot bound) b rfl h
  | _, .quote value decoded, b, h => base_case laws env (.quote value decoded) b rfl h
  | _, .lambda distinct arity body args, b, h =>
    base_case laws env (.lambda distinct arity body args) b rfl h
  | _, .ite (.call (name := name) callee (.cons arg .nil)) yes no, b, h => by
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
        exact endp_case laws env declared arg yes no b
          (lowerBodyWith_sound memberLaw yes) (lowerBodyWith_sound memberLaw no) h
      · exact ite_case laws env _ yes no b
          (lowerBodyWith_sound memberLaw yes) (lowerBodyWith_sound memberLaw no) h
  | _, .ite (.var s bd) yes no, b, h => ite_case laws env (.var s bd) yes no b
      (lowerBodyWith_sound memberLaw yes) (lowerBodyWith_sound memberLaw no) h
  | _, .ite (.quote v d) yes no, b, h => ite_case laws env (.quote v d) yes no b
      (lowerBodyWith_sound memberLaw yes) (lowerBodyWith_sound memberLaw no) h
  | _, .ite (.ite t1 t2 t3) yes no, b, h => ite_case laws env (.ite t1 t2 t3) yes no b
      (lowerBodyWith_sound memberLaw yes) (lowerBodyWith_sound memberLaw no) h
  | _, .ite (.lambda d a bo ar) yes no, b, h => ite_case laws env (.lambda d a bo ar) yes no b
      (lowerBodyWith_sound memberLaw yes) (lowerBodyWith_sound memberLaw no) h
  | _, .ite (.call callee .nil) yes no, b, h => ite_case laws env (.call callee .nil) yes no b
      (lowerBodyWith_sound memberLaw yes) (lowerBodyWith_sound memberLaw no) h
  | _, .ite (.call callee (.cons a1 (.cons a2 rest))) yes no, b, h =>
    ite_case laws env (.call callee (.cons a1 (.cons a2 rest))) yes no b
      (lowerBodyWith_sound memberLaw yes) (lowerBodyWith_sound memberLaw no) h
  | _, .call (.primitive .cons named binary) (.cons hd (.cons tl .nil)), b, h =>
    cons_case env named binary hd tl b (lowerBodyWith_sound memberLaw hd)
      (lowerBodyWith_sound memberLaw tl) h
  | _, .call (.primitive .equal named binary) (.cons l (.cons r .nil)), b, h =>
    base_case laws env (.call (.primitive .equal named binary) (.cons l (.cons r .nil))) b rfl h
  | _, .call (.primitive .binaryAdd named binary) (.cons hd (.cons tl .nil)), b, h => by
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
      obtain ⟨t, ht, rfl⟩ := option_map_some h
      exact oldTermWith_sound P I interp laws env _ t ht
    | some plus =>
      rw [hp] at h
      exact plus_case laws env plus hp named binary hd tl b (lowerBodyWith_sound memberLaw hd)
        (lowerBodyWith_sound memberLaw tl) h
  | _, .call (.primitive _ _ binary) .nil, _, _ => absurd binary (by decide)
  | _, .call (.primitive _ _ binary) (.cons _ .nil), _, _ => absurd binary (by simp [RawArgs.arity])
  | _, .call (.primitive _ _ binary) (.cons _ (.cons _ (.cons _ _))), _, _ =>
    absurd binary (by simp [RawArgs.arity])
  | _, .call (.external declared) .nil, b, h => call_case laws env memberLaw declared .nil b h
  | _, .call (.external declared) (.cons a .nil), b, h =>
    call_case laws env memberLaw declared (.cons a .nil) b h
  | _, .call (.external declared) (.cons a (.cons a' .nil)), b, h =>
    call_case laws env memberLaw declared (.cons a (.cons a' .nil)) b h
  | _, .call (.external declared) (.cons a (.cons a' (.cons a'' rest))), b, h =>
    call_case laws env memberLaw declared (.cons a (.cons a' (.cons a'' rest))) b h

end

end Silmaril.Proofs.Logic.ACL2.Translated.RecursiveLowering
