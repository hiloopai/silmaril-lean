module

public import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.PassReference.FairApply

/-! # Every unary call certificate is a certificate of the n-ary path

`FairCall`'s unary readers, checker and meaning, compared with `FairApply`'s on
the same resolved registry: a unary clause is read as the one-argument clause
`toApply`, a unary callee is a callee of arity one, the unary check implies
the n-ary check of the same compiled form, and the reference meanings agree. -/

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.PassReference.FairApply.Unary

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.PassReference
open Resolution DataElab

universe u

theorem isActual_isState {shape : Shape} (h : shape.isActual = true) : shape.isState = true := by
  cases shape <;> simp_all [Shape.isActual, Shape.isState]

/-! ## Calls and clauses -/

section Agree

variable {input : FairCallsInput} {apply : FairApplyInput}

theorem callee_some (agree : input.AgreesApply apply) {callee : BindingId} {body : Input}
    (h : input.callee callee = some body) : apply.callee callee = some (body, 1) :=
  agree.2.2.2.2 callee body h

theorem lowerCall_apply {signature : ExternalSignature} (agree : input.AgreesApply apply)
    {callee : BindingId} {argument : Site} {actual : Shape} {term : Term signature}
    (h : input.lowerCall callee argument actual = some term) :
    apply.lowerCall callee [(argument, actual)] = some term := by
  unfold FairCallsInput.lowerCall at h
  split at h
  · rename_i hact
    cases hc : input.callee callee with
    | none => simp [hc] at h
    | some body =>
      simp only [hc] at h
      have hc' := callee_some agree hc
      simp only [FairApplyInput.callee, FairApplyInput.calls, agree.1] at hc'
      simp only [FairApplyInput.lowerCall, FairApplyInput.calls, CallScope.lowerCall]
      simp only [List.all_cons, List.all_nil, isActual_isState hact, Bool.and_true, ite_true, hc',
        List.length_cons, List.length_nil, Nat.zero_add, Input.lowerArguments, List.mapM_cons,
        List.mapM_nil, agree.1]
      cases ha : input.spec.lower (signature := signature) [] argument actual with
      | none => simp [ha] at h
      | some lowered =>
        cases hs : Shape.ofSurface body.body with
        | none => simp [ha, hs] at h
        | some shape =>
          simp only [ha, hs] at h
          simpa [bindParameters, parameterId, callParameter] using h
  · cases h

theorem denoteCall_apply {V : Type u} {ops : DataOperations V} {B : Booleans V} {rigid : BindingId → V}
    (agree : input.AgreesApply apply) {callee : BindingId} {argument : Site} {actual : Shape}
    {meaning : Meaning V} (h : input.denoteCall ops B rigid callee argument actual = some meaning) :
    apply.denoteCall ops B rigid callee [(argument, actual)] = some meaning := by
  unfold FairCallsInput.denoteCall at h
  split at h
  · rename_i hact
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨value, hv, hcall⟩ := h
    unfold FairCallsInput.denoteCallWith at hcall
    cases hc : input.callee callee with
    | none => simp [hc] at hcall
    | some body =>
      simp only [hc] at hcall
      have hc' := callee_some agree hc
      simp only [FairApplyInput.callee, FairApplyInput.calls, agree.1] at hc'
      simp only [FairApplyInput.denoteCall, FairApplyInput.calls, CallScope.denoteCall]
      simp only [List.all_cons, List.all_nil, isActual_isState hact, Bool.and_true, ite_true,
        Input.denoteArguments, List.mapM_cons, List.mapM_nil, agree.1, hv]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, CallScope.denoteCallWith, hc',
        List.length_cons, List.length_nil, Nat.zero_add, ite_true]
      cases hs : Shape.ofSurface body.body with
      | none => simp [hs] at hcall
      | some shape =>
        simp only [hs] at hcall
        simpa [bindParameters, parameterId, callParameter] using hcall
  · cases h

theorem actions_eq (agree : input.AgreesApply apply) : apply.actions = input.actions := by
  simp [FairApplyInput.actions, FairCallsInput.actions, agree.1, agree.2.2.1]

theorem checkAction_apply {signature : ExternalSignature} (agree : input.AgreesApply apply)
    (action : FairAction) {p : DataElab.Temporal.Predicate signature}
    (h : input.checkAction action p = true) : apply.checkAction action.toApply p = true := by
  cases action with
  | named id =>
    simpa [FairAction.toApply, FairApplyInput.checkAction, FairCallsInput.checkAction, actions_eq agree] using h
  | call callee argument actual =>
    cases p with
    | data e =>
      simp only [FairCallsInput.checkAction] at h
      split at h
      · rename_i lowered hl
        have hl' : apply.calls.lowerCall callee [(argument, actual)] = some lowered := lowerCall_apply agree hl
        simp [FairAction.toApply, FairApplyInput.checkAction, CallScope.checkCall, hl', h]
      · cases h
    | _ => simp [FairCallsInput.checkAction] at h

theorem certifiesClause_apply {signature : ExternalSignature} (agree : input.AgreesApply apply)
    {clause : FairActionClause} {kind : Surface.Fairness} {p : DataElab.Temporal.Predicate signature}
    {obs : DataElab.Temporal.Observation signature} (h : input.certifiesClause clause kind p obs = true) :
    apply.certifiesClause clause.toApply kind p obs = true := by
  unfold FairCallsInput.certifiesClause at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hk, ha⟩, ho⟩ := h
  simp [FairApplyInput.certifiesClause, FairActionClause.toApply, hk, checkAction_apply agree _ ha, agree.1, ho]

theorem unary_certifiesRev_cons {signature : ExternalSignature} {clause : FairActionClause}
    {rest : List FairActionClause} {form : DataElab.Temporal.Form signature}
    (h : input.certifiesRev (clause :: rest) form = true) :
    ∃ left kind p obs, form = .binary .and left (.fairness kind p obs) ∧
      input.certifiesClause clause kind p obs = true ∧ input.certifiesRev rest left = true := by
  cases form <;> try (simp [FairCallsInput.certifiesRev] at h; done)
  case binary op l r =>
    cases op <;> cases r <;> simp [FairCallsInput.certifiesRev] at h ⊢
    exact ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, h⟩

theorem certifiesRev_apply {signature : ExternalSignature} (agree : input.AgreesApply apply) :
    ∀ (rev : List FairActionClause) (form : DataElab.Temporal.Form signature),
      input.certifiesRev rev form = true → apply.certifiesRev (rev.map FairActionClause.toApply) form = true
  | [], form, h => by
    simpa [FairCallsInput.certifiesRev, FairApplyInput.certifiesRev, agree.2.1, agree.2.2.1] using h
  | clause :: rest, form, h => by
    obtain ⟨left, kind, p, obs, rfl, hclause, hrest⟩ := unary_certifiesRev_cons h
    simp only [List.map_cons, FairApplyInput.certifiesRev, certifiesClause_apply agree hclause,
      certifiesRev_apply agree rest left hrest, Bool.and_self]

theorem certifies_apply {signature : ExternalSignature} (agree : input.AgreesApply apply)
    {form : DataElab.Temporal.Form signature} (h : input.certifies form = true) : apply.certifies form = true := by
  unfold FairApplyInput.certifies
  rw [agree.2.2.2.1, ← List.map_reverse]
  exact certifiesRev_apply agree _ form h

theorem certifiesItems_apply {signature : ExternalSignature} (agree : input.AgreesApply apply) :
    ∀ (clauses : List FairActionClause) (items : List (DataElab.Temporal.Form signature)),
      input.certifiesItems clauses items = true →
      apply.certifiesItems (clauses.map FairActionClause.toApply) items = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [FairCallsInput.certifiesItems] at h
  | _ :: _, [], h => by simp [FairCallsInput.certifiesItems] at h
  | clause :: clauses, item :: items, h => by
    cases item <;> try (simp [FairCallsInput.certifiesItems] at h; done)
    case fairness kind p obs =>
      simp only [FairCallsInput.certifiesItems, Bool.and_eq_true] at h
      simp only [List.map_cons, FairApplyInput.certifiesItems, certifiesClause_apply agree h.1,
        certifiesItems_apply agree clauses items h.2, Bool.and_self]

theorem certifiesBullets_apply {signature : ExternalSignature} (agree : input.AgreesApply apply)
    {form : DataElab.Temporal.Form signature} (h : input.certifiesBullets form = true) :
    apply.certifiesBullets form = true := by
  cases form <;> try (simp [FairCallsInput.certifiesBullets] at h; done)
  case junction kind items =>
    cases kind <;> cases items <;> try (simp [FairCallsInput.certifiesBullets] at h; done)
    case conjunction.cons safe items =>
      simp only [FairCallsInput.certifiesBullets, Bool.and_eq_true] at h
      obtain ⟨⟨hsafe, hsafety⟩, hitems⟩ := h
      simp only [FairApplyInput.certifiesBullets, agree.2.1, agree.2.2.1, hsafe, hsafety, agree.2.2.2.1,
        certifiesItems_apply agree _ items hitems, Bool.and_self]

variable {V : Type u} {ops : DataOperations V} {B : Booleans V} {rigid : BindingId → V}

theorem denoteAction_apply (agree : input.AgreesApply apply) (action : FairAction) {meaning : Meaning V}
    (h : input.denoteAction ops B rigid action = some meaning) :
    apply.denoteAction ops B rigid action.toApply = some meaning := by
  cases action with
  | named id =>
    simpa [FairAction.toApply, FairApplyInput.denoteAction, FairCallsInput.denoteAction, actions_eq agree] using h
  | call callee argument actual => exact denoteCall_apply agree h

theorem mapM_map_of {α β γ : Type _} {f : α → Option γ} {g : β → Option γ} {h : α → β}
    (pointwise : ∀ x value, f x = some value → g (h x) = some value) :
    ∀ {xs : List α} {ys : List γ}, xs.mapM f = some ys → (xs.map h).mapM g = some ys
  | [], ys, hxs => by simpa using hxs
  | x :: xs, ys, hxs => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hxs
    obtain ⟨y, hy, rest, hrest, rfl⟩ := hxs
    simp [List.mapM_cons, pointwise x y hy, mapM_map_of pointwise hrest]

theorem denoteClauses_apply (agree : input.AgreesApply apply) (clauses : List FairActionClause)
    {meanings : List (FairMeaning V)} (h : input.denoteClauses ops B rigid clauses = some meanings) :
    apply.denoteClauses ops B rigid (clauses.map FairActionClause.toApply) = some meanings := by
  refine mapM_map_of ?_ h
  intro clause meaning hclause
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hclause
  obtain ⟨action, ha, observation, ho, rfl⟩ := hclause
  simp [FairActionClause.toApply, denoteAction_apply agree _ ha, agree.1, ho]

theorem denoteParts_apply (agree : input.AgreesApply apply)
    {parts : Meaning V × Meaning V × List (Meaning V) × List (FairMeaning V)}
    (h : input.denoteParts ops B rigid = some parts) : apply.denoteParts ops B rigid = some parts := by
  simp only [FairCallsInput.denoteParts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨⟨init, next, observation⟩, hsafety, clauses, hclauses, rfl⟩ := h
  have := denoteClauses_apply agree _ hclauses
  rw [← agree.2.2.2.1] at this
  simp [FairApplyInput.denoteParts, agree.2.2.1, hsafety, this]

end Agree

/-! ## Reading the registry -/

theorem actionAt_apply {spec : Input} {site : Site} {expr : Surface.Expr} {action : FairAction}
    (h : FairCallsInput.actionAt spec site expr = some action) :
    FairApplyInput.actionAt spec site expr = some action.toApply := by
  unfold FairCallsInput.actionAt at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨id, hid, rfl⟩ := h
    simp [FairApplyInput.actionAt, hid, FairAction.toApply]
  · rename_i actual
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨callee, hcallee, shape, hshape, h⟩ := h
    split at h
    · rename_i hact
      cases h
      simp [FairApplyInput.actionAt, FairApplyInput.argumentsAt, hcallee, hshape, isActual_isState hact,
        FairAction.toApply]
    · cases h
  · cases h

theorem clauseAt_apply {spec : Input} {site : Site} {expr : Surface.Expr} {clause : FairActionClause}
    (h : FairCallsInput.clauseAt spec site expr = some clause) :
    FairApplyInput.clauseAt spec site expr = some clause.toApply := by
  unfold FairCallsInput.clauseAt at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨action, ha, subscript, hs, rfl⟩ := h
    simp [FairApplyInput.clauseAt, actionAt_apply ha, hs, FairActionClause.toApply]
  · cases h

theorem chain_apply {spec : Input} :
    ∀ {site : Site} {expr : Surface.Expr} {safe : BindingId} {clauses : List FairActionClause},
      FairCallsInput.chain spec site expr = some (safe, clauses) →
      FairApplyInput.chain spec site expr = some (safe, clauses.map FairActionClause.toApply) := by
  intro site expr
  fun_induction FairCallsInput.chain spec site expr with
  | case1 site name =>
    intro safe clauses h
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨id, hid, rfl, rfl⟩ := h
    simp [FairApplyInput.chain, hid]
  | case2 site op left right jp hop ih =>
    intro safe clauses h
    simp +zetaDelta only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨clause, hclause, ⟨safe', rest⟩, hrest, h⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [FairApplyInput.chain, hop, clauseAt_apply hclause, ih hrest]
  | case3 => intro safe clauses h; simp at h
  | case4 => intro safe clauses h; cases h

theorem bulletClauses_apply {spec : Input} {site : Site} :
    ∀ {index : Nat} {items : List Surface.Expr} {clauses : List FairActionClause},
      FairCallsInput.bulletClauses spec site index items = some clauses →
      FairApplyInput.bulletClauses spec site index items = some (clauses.map FairActionClause.toApply)
  | _, [], clauses, h => by
    simp only [FairCallsInput.bulletClauses, Option.some.injEq] at h
    subst h
    rfl
  | index, item :: items, clauses, h => by
    simp only [FairCallsInput.bulletClauses, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨clause, hclause, rest, hrest, rfl⟩ := h
    simp [FairApplyInput.bulletClauses, clauseAt_apply hclause, bulletClauses_apply hrest]

theorem parts_apply {spec : Input} {safe : BindingId} {clauses : List FairActionClause}
    (h : FairCallsInput.parts spec = some (safe, clauses)) :
    FairApplyInput.parts spec = some (safe, clauses.map FairActionClause.toApply) := by
  simp only [FairCallsInput.parts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨safe', clauses'⟩, hchain, h⟩ := h
  split at h
  · cases h
  · rename_i hne
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [FairApplyInput.parts, chain_apply hchain, List.isEmpty_iff] at hne ⊢
    exact hne

theorem bulletParts_apply {spec : Input} {safe : BindingId} {clauses : List FairActionClause}
    (h : FairCallsInput.bulletParts spec = some (safe, clauses)) :
    FairApplyInput.bulletParts spec = some (safe, clauses.map FairActionClause.toApply) := by
  unfold FairCallsInput.bulletParts at h
  split at h
  · rename_i items hbody
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨safe', hsafe, clauses', hclauses, h⟩ := h
    split at h
    · cases h
    · rename_i hne
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold FairApplyInput.bulletParts
      simp [hbody, hsafe, bulletClauses_apply hclauses, List.isEmpty_iff] at hne ⊢
      exact hne
  · cases h

/-- A unary definition is a first-order definition of arity one. -/
theorem calleeOf_apply {registry : CheckedRegistry} {id : BindingId} {home : Site} {body : Surface.Expr}
    (h : FairCallsInput.calleeOf registry id = some (home, body)) :
    FairApplyInput.calleeOf registry id = some (home, 1, body) := by
  cases id with
  | builtin _ => cases h
  | declared site =>
    simp only [FairCallsInput.calleeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨mod, hmod, binding, hbinding, h⟩ := h
    split at h
    · rename_i hguard
      obtain ⟨hkind, hslots⟩ := hguard
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨source, hsource, h⟩ := h
      split at h
      · rename_i index hpath
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨unit, hunit, h⟩ := h
        split at h
        · cases h
          simp [FairApplyInput.calleeOf, hmod, hbinding, hkind, hslots, hsource, hpath, hunit]
        · cases h
      · cases h
    · simp at h

theorem lookup_filterMap {β : Type} (xs : List Nat) (key : Nat → BindingId) (read : BindingId → Option β)
    (id : BindingId) :
    (xs.filterMap fun index => (read (key index)).map fun entry => (key index, entry)).lookup id =
      if xs.any (fun index => key index == id) then read id else none := by
  induction xs with
  | nil => rfl
  | cons index xs ih =>
    by_cases hkey : key index = id
    · subst hkey
      cases hread : read (key index) with
      | none =>
        simp only [List.filterMap_cons, hread, Option.map_none, ih]
        split <;> simp
      | some entry =>
        simp only [List.filterMap_cons, hread, Option.map_some, List.lookup, beq_self_eq_true, List.any_cons,
          Bool.true_or, ite_true]
    · have hne : (id == key index) = false := by simpa using Ne.symm hkey
      have hne' : (key index == id) = false := by simpa using hkey
      cases hread : read (key index) with
      | none => simp only [List.filterMap_cons, hread, Option.map_none, ih, List.any_cons, hne', Bool.false_or]
      | some entry =>
        simp only [List.filterMap_cons, hread, Option.map_some, List.lookup, hne, ih, List.any_cons, hne',
          Bool.false_or]

theorem moduleCallees_lookup {registry : CheckedRegistry} {moduleId : ModuleId} {id : BindingId}
    {home : Site} {body : Surface.Expr}
    (h : (FairCallsInput.moduleCallees registry moduleId).lookup id = some (home, body)) :
    (FairApplyInput.moduleCallees registry moduleId).lookup id = some (home, 1, body) := by
  unfold FairCallsInput.moduleCallees at h
  unfold FairApplyInput.moduleCallees
  split at h
  · cases h
  · rename_i source hsource
    simp only [hsource]
    have old := lookup_filterMap (List.range source.units.length)
      (fun index => .declared ⟨moduleId, [.unit index]⟩) (FairCallsInput.calleeOf registry) id
    have new := lookup_filterMap (List.range source.units.length)
      (fun index => .declared ⟨moduleId, [.unit index]⟩) (FairApplyInput.calleeOf registry) id
    have hmap : ∀ index : Nat,
        ((FairCallsInput.calleeOf registry (.declared ⟨moduleId, [.unit index]⟩)).map
          fun (x : Site × Surface.Expr) => match x with
            | (home, body) => ((.declared ⟨moduleId, [.unit index]⟩ : BindingId), home, body)) =
        (FairCallsInput.calleeOf registry (.declared ⟨moduleId, [.unit index]⟩)).map
          fun entry => ((.declared ⟨moduleId, [.unit index]⟩ : BindingId), entry) := by
      intro index
      congr
    simp only [hmap] at h
    rw [old] at h
    rw [new]
    split at h
    · rename_i hany
      simp only [hany, ite_true]
      exact calleeOf_apply h
    · cases h

theorem callee_apply {input : FairCallsInput} {apply : FairApplyInput} (hspec : apply.spec = input.spec)
    (hlookup : ∀ id home body, input.callees.lookup id = some (home, body) →
      apply.callees.lookup id = some (home, 1, body))
    (callee : BindingId) (body : Input) (h : input.callee callee = some body) :
    apply.callee callee = some (body, 1) := by
  unfold FairCallsInput.callee at h
  split at h
  · cases h
  · rename_i home body' hlook
    split at h
    · rename_i hhome
      cases h
      simp only [FairApplyInput.callee, FairApplyInput.calls, CallScope.callee, hlookup _ _ _ hlook, hspec]
      simp only [hhome, and_self, ite_true]
    · cases h

theorem ofParts_apply {registry : CheckedRegistry} {spec : Input} {safe : BindingId}
    {clauses : List FairActionClause} {input : FairCallsInput}
    (h : FairCallsInput.ofParts registry spec (some (safe, clauses)) = some input) :
    ∃ apply, FairApplyInput.ofParts registry spec (some (safe, clauses.map FairActionClause.toApply)) =
      some apply ∧ input.AgreesApply apply := by
  simp only [FairCallsInput.ofParts] at h
  split at h
  · rename_i home
    simp only [Option.bind_eq_bind] at h
    split at h
    · rename_i hmodule
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨safety, hsafety, rfl⟩ := h
      refine ⟨⟨spec, .declared home, safety, clauses.map FairActionClause.toApply,
        FairApplyInput.moduleCallees registry spec.home.moduleId⟩, ?_, ?_⟩
      · simp [FairApplyInput.ofParts, hmodule, hsafety]
      · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        exact callee_apply rfl (fun _ _ _ h => moduleCallees_lookup h)
    · simp at h
  · cases h

/-- Every unary infix input is read, from the same registry and definition, as
an input of the n-ary path that agrees with it. -/
theorem ofRegistry_apply {registry : CheckedRegistry} {id : BindingId} {input : FairCallsInput}
    (h : FairCallsInput.ofRegistry registry id = some input) :
    ∃ apply, FairApplyInput.ofRegistry registry id = some apply ∧ input.AgreesApply apply := by
  simp only [FairCallsInput.ofRegistry, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨spec, hspec, h⟩ := h
  cases hparts : FairCallsInput.parts spec with
  | none => simp [hparts, FairCallsInput.ofParts] at h
  | some parts =>
    obtain ⟨safe, clauses⟩ := parts
    rw [hparts] at h
    obtain ⟨apply, happly, agree⟩ := ofParts_apply h
    refine ⟨apply, ?_, agree⟩
    simp [FairApplyInput.ofRegistry, hspec, parts_apply hparts, happly]

/-- The bulleted counterpart of `ofRegistry_apply`. -/
theorem ofRegistryBullets_apply {registry : CheckedRegistry} {id : BindingId} {input : FairCallsInput}
    (h : FairCallsInput.ofRegistryBullets registry id = some input) :
    ∃ apply, FairApplyInput.ofRegistryBullets registry id = some apply ∧ input.AgreesApply apply := by
  simp only [FairCallsInput.ofRegistryBullets, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨spec, hspec, h⟩ := h
  cases hparts : FairCallsInput.bulletParts spec with
  | none => simp [hparts, FairCallsInput.ofParts] at h
  | some parts =>
    obtain ⟨safe, clauses⟩ := parts
    rw [hparts] at h
    obtain ⟨apply, happly, agree⟩ := ofParts_apply h
    refine ⟨apply, ?_, agree⟩
    simp [FairApplyInput.ofRegistryBullets, hspec, bulletParts_apply hparts, happly]

end Silmaril.Proofs.Logic.Temporal.TLA.PassReference.FairApply.Unary
