module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.Smt.Integer
open Resolution DataElab DataElab.Tagged
open Data.Tagged (Value)

universe u

variable {policy : Policy.{u}} {ctx : Context} {v : Valuation Value.{u}}

/-! ## The model side -/

theorem eval_intConst (i : Nat) :
    (model ctx v).eval (intConst i) = (((ctx[i]?).bind fun p => (v.rigid p.1).asInt).getD 0) :=
  rfl

theorem eval_boolConst (i : Nat) :
    (model ctx v).eval (boolConst i) =
      (((ctx[i]?).bind fun p => (v.rigid p.1).asBool).getD false) :=
  rfl

theorem getElem?_of_idxOf? {x : BindingId × Kind} {i : Nat} (h : ctx.idxOf? x = some i) :
    ctx[i]? = some x := by
  obtain ⟨hi, hx, -⟩ := List.idxOf?_eq_some_iff.mp h
  simp [hi, hx]

theorem mem_of_idxOf? {x : BindingId × Kind} {i : Nat} (h : ctx.idxOf? x = some i) : x ∈ ctx :=
  List.mem_of_getElem? (getElem?_of_idxOf? h)

theorem intConst_value (typed : Typed ctx v) {id : BindingId} {i : Nat}
    (h : ctx.idxOf? (id, .int) = some i) :
    v.rigid id = Value.integer ((model ctx v).eval (intConst i)) := by
  obtain ⟨a, ha⟩ := typed _ (mem_of_idxOf? h)
  rw [eval_intConst, getElem?_of_idxOf? h]
  simp only [Option.bind_some]
  rw [show v.rigid id = Value.integer a from ha, Value.asInt_integer]
  rfl

theorem boolConst_value (typed : Typed ctx v) {id : BindingId} {i : Nat}
    (h : ctx.idxOf? (id, .bool) = some i) :
    v.rigid id = Value.boolean ((model ctx v).eval (boolConst i)) := by
  obtain ⟨b, hb⟩ := typed _ (mem_of_idxOf? h)
  rw [eval_boolConst, getElem?_of_idxOf? h]
  simp only [Option.bind_some]
  rw [show v.rigid id = Value.boolean b from hb, Value.asBool_boolean]
  rfl

/-! ## Tagged values -/

theorem ofProp_eq_boolean {p : Prop} {b : Bool} (h : p ↔ b = true) :
    Value.ofProp.{u} p = Value.boolean b := by
  classical
  cases b <;> simp_all [Value.ofProp]

theorem booleans_ofProp {p : Prop} {b : Bool} (h : p ↔ b = true) :
    policy.booleans.ofProp p = Value.boolean b := by
  rw [Policy.ofProp_eq]
  exact ofProp_eq_boolean h

theorem isBoolean_boolean (b : Bool) : policy.booleans.IsBoolean (Value.boolean b) := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem holds_boolean (b : Bool) : policy.booleans.holds (Value.boolean.{u} b) ↔ b = true :=
  Value.isTrue_boolean b

theorem eval_mkNot (p : Formula) : (model ctx v).eval (mkNot p) = !(model ctx v).eval p := rfl
theorem eval_mkAnd (p q : Formula) :
    (model ctx v).eval (mkAnd p q) = ((model ctx v).eval p && (model ctx v).eval q) := rfl
theorem eval_mkOr (p q : Formula) :
    (model ctx v).eval (mkOr p q) = ((model ctx v).eval p || (model ctx v).eval q) := rfl
theorem eval_mkIff (p q : Formula) :
    (model ctx v).eval (mkIff p q) = true ↔ (model ctx v).eval p = (model ctx v).eval q := by
  classical exact decide_eq_true_iff
theorem eval_mkEq (a b : IntTerm) :
    (model ctx v).eval (mkEq a b) = true ↔ (model ctx v).eval a = (model ctx v).eval b := by
  classical exact decide_eq_true_iff
theorem eval_mkLt (a b : IntTerm) :
    (model ctx v).eval (mkLt a b) = true ↔ (model ctx v).eval a < (model ctx v).eval b :=
  @decide_eq_true_iff _ (Int.decLt _ _)
theorem eval_mkLe (a b : IntTerm) :
    (model ctx v).eval (mkLe a b) = true ↔ (model ctx v).eval a ≤ (model ctx v).eval b :=
  @decide_eq_true_iff _ (Int.decLe _ _)

theorem logic_eval_boolean (op : Logic) (a b : Bool) :
    op.eval policy.booleans (Value.boolean a) (Value.boolean b) = Value.boolean (match op with
      | .and => a && b
      | .or => a || b
      | .implies => !a || b
      | .equiv => decide (a = b)) := by
  classical
  cases op <;> cases a <;> cases b <;>
    simp [Logic.eval, Booleans.IsBoolean, Policy.booleans, Booleans.ofProp, Logic.holds,
      Value.boolean_injective.eq_iff, Value.isTrue_boolean]

theorem eval_external {id : BindingId} {op : NumericPrimitive}
    (found : IntegerSource.operatorAt id = some op) (admitted : IntegerSource.signature id = some 2)
    (a b : Term) :
    eval policy v (.external id 2 admitted [a, b]) =
      (policy.primitive op).apply [eval policy v a, eval policy v b] := by
  change (policy.external IntegerSource.operatorAt id 2 admitted).apply _ = _
  rw [Policy.external_apply policy IntegerSource.operatorAt found admitted]
  rfl

/-! ## Transport of admitted terms -/

theorem eval_int (typed : Typed ctx v) (t : Term) :
    ∀ e, reifyInt ctx t = some e → eval policy v t = Value.integer ((model ctx v).eval e) := by
  fun_induction reifyInt ctx t with
  | case1 id =>
    intro e h
    obtain ⟨i, hi, rfl⟩ : ∃ i, ctx.idxOf? (id, .int) = some i ∧ intConst i = e := by
      simpa using h
    exact intConst_value typed hi
  | case2 n =>
    intro e h
    cases h
    rfl
  | case3 id admitted a b a' b' hb ha found iha ihb =>
    intro e h
    cases h
    rw [eval_external found, iha _ ha, ihb _ hb, Policy.add_apply, Value.add_integer]
    rfl
  | case4 id admitted a b a' b' hb ha found iha ihb =>
    intro e h
    cases h
    rw [eval_external found, iha _ ha, ihb _ hb, Policy.sub_apply, Value.sub_integer]
    rfl
  | case5 => intro e h; cases h
  | case6 => intro e h; cases h

theorem eval_bool (typed : Typed ctx v) (t : Term) :
    ∀ φ, reifyBool ctx t = some φ →
      eval policy v t = Value.boolean ((model ctx v).eval φ) := by
  fun_induction reifyBool ctx t with
  | case1 b =>
    intro φ h
    cases h
    cases b <;> rfl
  | case2 id =>
    intro φ h
    obtain ⟨i, hi, rfl⟩ : ∃ i, ctx.idxOf? (id, .bool) = some i ∧ boolConst i = φ := by
      simpa using h
    exact boolConst_value typed hi
  | case3 t ih =>
    intro φ h
    obtain ⟨ψ, hψ, rfl⟩ : ∃ ψ, reifyBool ctx t = some ψ ∧ mkNot ψ = φ := by
      simpa using h
    classical
    change (if policy.booleans.IsBoolean (eval policy v t) then
      policy.booleans.ofProp (¬policy.booleans.holds (eval policy v t)) else _) = _
    have hb := isBoolean_boolean (policy := policy) ((model ctx v).eval ψ)
    rw [ih _ hψ]
    simp only [hb, ite_true]
    rw [eval_mkNot]
    exact booleans_ofProp (by rw [holds_boolean]; cases (model ctx v).eval ψ <;> simp)
  | case4 op l r l' r' hr hl ihl ihr =>
    intro φ h
    cases h
    change Logic.eval op policy.booleans (eval policy v l) (eval policy v r) = _
    rw [ihl _ hl, ihr _ hr, logic_eval_boolean]
    cases op
    · rw [eval_mkAnd]
    · rw [eval_mkOr]
    · rw [eval_mkOr, eval_mkNot]
    · exact congrArg Value.boolean (Bool.eq_iff_iff.mpr (by simp [(eval_mkIff _ _).symm]))
  | case5 => intro φ h; cases h
  | case6 negated l r l' r' hr hl =>
    intro φ h
    cases h
    change policy.booleans.ofProp (if negated = true then ¬(eval policy v l = eval policy v r)
      else eval policy v l = eval policy v r) = _
    rw [eval_int typed l _ hl, eval_int typed r _ hr]
    apply booleans_ofProp
    cases negated
    · simpa [Value.integer_injective.eq_iff] using (eval_mkEq l' r').symm
    · simp only [ite_true, eval_mkNot, Bool.not_eq_true', Value.integer_injective.eq_iff]
      rw [← Bool.not_eq_true, eval_mkEq]
  | case7 => intro φ h; cases h
  | case8 id admitted a b a' b' hb ha found =>
    intro φ h
    cases h
    rw [eval_external found, eval_int typed a _ ha, eval_int typed b _ hb, Policy.lt_apply]
    exact ofProp_eq_boolean ((Value.isTrue_ofProp _).symm.trans
      ((Value.lt_integer _ _ _).trans (eval_mkLt a' b').symm))
  | case9 id admitted a b a' b' hb ha found =>
    intro φ h
    cases h
    rw [eval_external found, eval_int typed a _ ha, eval_int typed b _ hb, Policy.le_apply,
      Value.le_integer]
    exact ofProp_eq_boolean (eval_mkLe a' b').symm
  | case10 id admitted a b a' b' hb ha found =>
    intro φ h
    cases h
    rw [eval_external found, eval_int typed a _ ha, eval_int typed b _ hb, Policy.gt_apply]
    exact ofProp_eq_boolean ((Value.isTrue_ofProp _).symm.trans
      ((Value.lt_integer _ _ _).trans (eval_mkLt b' a').symm))
  | case11 id admitted a b a' b' hb ha found =>
    intro φ h
    cases h
    rw [eval_external found, eval_int typed a _ ha, eval_int typed b _ hb]
    change Value.le policy.numeric (Value.integer _) (Value.integer _) = _
    rw [Value.le_integer]
    exact ofProp_eq_boolean (eval_mkLe b' a').symm
  | case12 => intro φ h; cases h
  | case13 => intro φ h; cases h

theorem holds_iff (typed : Typed ctx v) {t : Term} {φ : Formula} (h : reifyBool ctx t = some φ) :
    Holds policy v t ↔ (model ctx v).Holds φ := by
  unfold Holds Silmaril.Logic.Smt.Uflia.Model.Holds
  rw [eval_bool typed t φ h]
  exact Value.boolean_injective.eq_iff

/-! ## Domain evidence -/

theorem has_of_domain {t : Term} {p : BindingId × Kind} (h : domain? t = some p)
    (holds : Holds policy v t) : p.2.Has (v.rigid p.1) := by
  unfold domain? at h
  split at h
  · rename_i id set admitted
    split at h
    · rename_i found
      cases h
      have : policy.operations.mem (v.rigid id)
          ((IntegerSource.external policy set 0 admitted).apply []) := by
        have holds : policy.booleans.ofProp _ = Value.boolean true := holds
        rw [Policy.ofProp_eq] at holds
        exact (Value.isTrue_ofProp _).mp holds
      change policy.operations.mem _
        ((policy.external IntegerSource.operatorAt set 0 admitted).apply []) at this
      rw [Policy.external_apply policy IntegerSource.operatorAt found admitted,
        Policy.mem_integers] at this
      obtain ⟨n, hn⟩ := this
      exact ⟨n, hn.symm⟩
    · cases h
  · rename_i id
    cases h
    have : policy.operations.mem (v.rigid id)
        (policy.operations.enum [policy.booleans.trueValue, policy.booleans.falseValue]) := by
      have holds : policy.booleans.ofProp _ = Value.boolean true := holds
      rw [Policy.ofProp_eq] at holds
      exact (Value.isTrue_ofProp _).mp holds
    rw [Policy.mem_enum] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · cases h

theorem typed_of_holds {hs : List Term} (holds : ∀ t ∈ hs, Holds policy v t) :
    Typed (context hs) v := by
  intro p hp
  obtain ⟨t, ht, hd⟩ := List.mem_filterMap.mp hp
  exact has_of_domain hd (holds t ht)

theorem holds_encodeHypotheses (typed : Typed ctx v) :
    ∀ (hs : List Term) (i : Nat) (Γ : List Formula), encodeHypotheses ctx hs i = .ok Γ →
      (∀ t ∈ hs, Holds policy v t) → ∀ φ ∈ Γ, (model ctx v).Holds φ
  | [], _, Γ, h, _ => by cases h; simp
  | t :: hs, i, Γ, h, holds => by
    unfold encodeHypotheses at h
    split at h
    · exact holds_encodeHypotheses typed hs (i + 1) Γ h fun t ht => holds t (.tail _ ht)
    · split at h
      · rename_i φ hφ
        cases hrest : encodeHypotheses ctx hs (i + 1) with
        | error e => rw [hrest] at h; cases h
        | ok Δ =>
          rw [hrest] at h
          cases h
          intro ψ hψ
          rcases List.mem_cons.mp hψ with rfl | hψ
          · exact (holds_iff typed hφ).mp (holds t List.mem_cons_self)
          · exact holds_encodeHypotheses typed hs (i + 1) Δ hrest
              (fun t ht => holds t (.tail _ ht)) ψ hψ
      · cases h

theorem encode_ok {o : Obligation} {p : Problem} (h : encode o = .ok p) :
    ∃ premises goal, encodeHypotheses (context o.hypotheses) o.hypotheses 0 = .ok premises ∧
      reifyBool (context o.hypotheses) o.goal = some goal ∧
      p = ⟨context o.hypotheses, premises ++ [mkNot goal]⟩ := by
  cases hh : encodeHypotheses (context o.hypotheses) o.hypotheses 0 with
  | error e => simp [encode, hh, bind, Except.bind] at h
  | ok premises =>
    cases hg : reifyBool (context o.hypotheses) o.goal with
    | none => simp [encode, hh, hg, bind, Except.bind] at h
    | some goal =>
      simp [encode, hh, hg, bind, Except.bind, pure, Except.pure] at h
      subst h
      exact ⟨premises, goal, rfl, rfl, rfl⟩

theorem valid_of_unsat {o : Obligation} {p : Problem} (encoded : encode o = .ok p)
    (refutes : p.assertions.Unsat) (policy : Policy.{u}) : o.Valid policy := by
  intro v holds
  obtain ⟨premises, goal, hp, hg, rfl⟩ := encode_ok encoded
  have typed := typed_of_holds holds
  by_contra hgoal
  apply refutes
  refine ⟨model (context o.hypotheses) v, fun φ hφ => ?_⟩
  rcases List.mem_append.mp hφ with hφ | hφ
  · exact holds_encodeHypotheses typed _ _ _ hp holds φ hφ
  · rw [List.mem_singleton.mp hφ]
    have hfalse : (model (context o.hypotheses) v).eval goal = false := by
      have := (holds_iff typed hg).not.mp hgoal
      simpa [Silmaril.Logic.Smt.Uflia.Model.Holds] using this
    change (!(model (context o.hypotheses) v).eval goal) = true
    rw [hfalse]
    rfl

/-! ## Countervaluations -/

/-- The converse of `has_of_domain`: a constant with a value of the declared sort satisfies its
domain hypothesis. -/
theorem holds_of_domain {t : Term} {p : BindingId × Kind} (h : domain? t = some p)
    (has : p.2.Has (v.rigid p.1)) : Holds policy v t := by
  unfold domain? at h
  split at h
  · rename_i id set admitted
    split at h
    · rename_i found
      cases h
      obtain ⟨n, hn⟩ := has
      have mem : policy.operations.mem (v.rigid id)
          ((policy.external IntegerSource.operatorAt set 0 admitted).apply []) := by
        rw [Policy.external_apply policy IntegerSource.operatorAt found admitted,
          Policy.mem_integers]
        exact ⟨n, hn.symm⟩
      change policy.booleans.ofProp _ = Value.boolean true
      rw [Policy.ofProp_eq]
      exact (Value.isTrue_ofProp _).mpr mem
    · cases h
  · rename_i id
    cases h
    obtain ⟨b, hb⟩ := has
    have mem : policy.operations.mem (v.rigid id)
        (policy.operations.enum [policy.booleans.trueValue, policy.booleans.falseValue]) := by
      rw [Policy.mem_enum, hb]
      cases b <;> simp [Policy.booleans]
    change policy.booleans.ofProp _ = Value.boolean true
    rw [Policy.ofProp_eq]
    exact (Value.isTrue_ofProp _).mpr mem
  · cases h

/-- The converse of `holds_encodeHypotheses` for the encoded hypotheses: where the model
satisfies their encodings, each hypothesis that is not a domain hypothesis holds. -/
theorem holds_of_encodeHypotheses (typed : Typed ctx v) :
    ∀ (hs : List Term) (i : Nat) (Γ : List Formula), encodeHypotheses ctx hs i = .ok Γ →
      (∀ φ ∈ Γ, (model ctx v).Holds φ) → ∀ t ∈ hs, domain? t = none → Holds policy v t
  | [], _, _, _, _ => by simp
  | t :: hs, i, Γ, h, sat => by
    intro t' member undeclared
    unfold encodeHypotheses at h
    split at h
    · rename_i declared
      rcases List.mem_cons.mp member with rfl | member
      · rw [declared] at undeclared
        cases undeclared
      · exact holds_of_encodeHypotheses typed hs (i + 1) Γ h sat t' member undeclared
    · split at h
      · rename_i φ hφ
        cases hrest : encodeHypotheses ctx hs (i + 1) with
        | error e => rw [hrest] at h; cases h
        | ok Δ =>
          rw [hrest] at h
          cases h
          rcases List.mem_cons.mp member with rfl | member
          · exact (holds_iff typed hφ).mpr (sat φ List.mem_cons_self)
          · exact holds_of_encodeHypotheses typed hs (i + 1) Δ hrest
              (fun ψ hψ => sat ψ (.tail _ hψ)) t' member undeclared
      · cases h

/-- A countervaluation: a valuation that gives each declared constant a value of its sort and
whose model satisfies every assertion of the encoded problem (the encoded hypotheses and the
negated goal) refutes the source obligation, in every policy. -/
theorem not_valid_of_model {o : Obligation} {p : Problem} (encoded : encode o = .ok p)
    (typed : Typed p.context v) (sat : ∀ φ ∈ p.assertions, (model p.context v).Holds φ) :
    ¬ o.Valid policy := by
  obtain ⟨premises, goal, hp, hg, rfl⟩ := encode_ok encoded
  intro valid
  have holds : ∀ t ∈ o.hypotheses, Holds policy v t := by
    intro t member
    cases declared : domain? t with
    | some q => exact holds_of_domain declared (typed q (List.mem_filterMap.mpr ⟨t, member, declared⟩))
    | none =>
      exact holds_of_encodeHypotheses typed _ _ _ hp
        (fun φ hφ => sat φ (List.mem_append_left _ hφ)) t member declared
  have goalHolds := (holds_iff typed hg).mp (valid v holds)
  have negated := sat (mkNot goal) (List.mem_append_right _ (List.mem_singleton_self _))
  unfold Silmaril.Logic.Smt.Uflia.Model.Holds at goalHolds
  change (!(model (context o.hypotheses) v).eval goal) = true at negated
  rw [goalHolds] at negated
  cases negated

/-- Where no constant is declared at both sorts, the valuation of an assignment is typed. -/
theorem typed_assignmentValuation {ints : BindingId → Int} {bools : BindingId → Bool}
    (sorted : ∀ q ∈ ctx, q.2 = .bool → (q.1, Kind.int) ∉ ctx) :
    Typed ctx (assignmentValuation.{u} ctx ints bools) := by
  intro q member
  obtain ⟨id, kind⟩ := q
  cases kind with
  | int => exact ⟨ints id, by simp [assignmentValuation, member]⟩
  | bool => exact ⟨bools id, by simp [assignmentValuation, sorted _ member rfl]⟩

/-- There, its model is the assignment's model. -/
theorem model_assignmentValuation {ints : BindingId → Int} {bools : BindingId → Bool}
    (sorted : ∀ q ∈ ctx, q.2 = .bool → (q.1, Kind.int) ∉ ctx) :
    model ctx (assignmentValuation.{u} ctx ints bools) = assignmentModel ctx ints bools := by
  unfold model assignmentModel
  congr
  funext n inputs output symbol args
  change Symbol n inputs output at symbol
  cases symbol with
  | int i =>
    cases h : ctx[i]? with
    | none => simp [h]
    | some q =>
      obtain ⟨id, kind⟩ := q
      have member := List.mem_of_getElem? h
      cases kind with
      | int => simp [h, assignmentValuation, member]
      | bool => simp [h, assignmentValuation, sorted _ member rfl]
  | bool i =>
    cases h : ctx[i]? with
    | none => simp [h]
    | some q =>
      obtain ⟨id, kind⟩ := q
      have member := List.mem_of_getElem? h
      cases kind with
      | int =>
        have none : (Value.integer.{u} (ints id)).asBool = none :=
          Option.eq_none_iff_forall_ne_some.mpr fun b hb =>
            Value.integer_ne_boolean _ _ (Value.asBool_eq_some.mp hb).symm
        simp [h, assignmentValuation, member, none]
      | bool => simp [h, assignmentValuation, sorted _ member rfl]

/-- A countervaluation given as an assignment whose model satisfies every encoded assertion. -/
theorem not_valid_of_assignment {o : Obligation} {p : Problem} (encoded : encode o = .ok p)
    {ints : BindingId → Int} {bools : BindingId → Bool}
    (sorted : ∀ q ∈ p.context, q.2 = .bool → (q.1, Kind.int) ∉ p.context)
    (sat : ∀ φ ∈ p.assertions, (assignmentModel p.context ints bools).Holds φ) :
    ¬ o.Valid policy :=
  not_valid_of_model (v := assignmentValuation.{u} p.context ints bools) encoded
    (typed_assignmentValuation sorted)
    (model_assignmentValuation.{u} sorted ▸ sat)

/-! ## Symbols and leaves -/

theorem key_eq {s : Silmaril.Logic.Smt.Uflia.SortCode Empty}
    (p : Silmaril.Logic.Smt.Uflia.Term signature s)
    {j : Nat} (h : key p = some j) :
    ∃ symbol : Symbol 0 Fin.elim0 s, p = .app (.uf symbol) (fun i => i.elim0) ∧
      key (.app (.uf (A := signature) symbol) (fun i => i.elim0)) = some j := by
  cases p with
  | var i => exact i.elim0
  | app op args =>
    change Silmaril.Logic.Smt.Uflia.Operation signature _ _ _ at op
    cases op with
    | uf symbol =>
      change Symbol _ _ _ at symbol
      cases symbol <;> exact ⟨_, congrArg _ (funext fun i => i.elim0), h⟩
    | boolean | integer | add | sub | scale | le | lt | eq | not | and | or | ite =>
      simp [key] at h

theorem key_injective {s : Silmaril.Logic.Smt.Uflia.SortCode Empty}
    {p q : Silmaril.Logic.Smt.Uflia.Term signature s} {j : Nat}
    (hp : key p = some j) (hq : key q = some j) : p = q := by
  obtain ⟨sp, rfl, cp⟩ := key_eq p hp
  obtain ⟨sq, rfl, cq⟩ := key_eq q hq
  cases sp <;> cases sq <;> simp only [key, Option.some.injEq, reduceCtorEq] at cp cq
  subst cp; subst cq; rfl

theorem symbol_same_sound {n inputs output n' inputs' output'}
    {f : Symbol n inputs output} {g : Symbol n' inputs' output'}
    (h : (f.code == g.code) = true) :
    n = n' ∧ inputs ≍ inputs' ∧ output = output' ∧ f ≍ g := by
  cases f <;> cases g <;> simp [Symbol.code] at h ⊢ <;> exact h

end Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer
