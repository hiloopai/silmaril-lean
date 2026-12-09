module

public import Silmaril.Logic.Temporal.TLA.AlphaRenaming.Defs

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.AlphaRenaming

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.AlphaRenaming
open Resolution
open Surface (Ident)

/-! ## Scopes before and after the rename -/

/-- `renamed` is `scope` with the innermost binding of `old` respelled `new`,
below bindings of other names. Neither name is bound further out. -/
inductive ScopeRel (old new : Ident) : Scope → Scope → Prop where
  | base (binding : Binding) (scope : Scope) (spelled : binding.name = .ident old)
      (distinct : old ≠ new) (freshOld : lookup scope old = none) (freshNew : lookup scope new = none) :
      ScopeRel old new (binding :: scope) ({ binding with name := .ident new } :: scope)
  | cons (binding : Binding) {scope renamed : Scope} (rel : ScopeRel old new scope renamed)
      (notOld : binding.name ≠ .ident old) (notNew : binding.name ≠ .ident new) :
      ScopeRel old new (binding :: scope) (binding :: renamed)

theorem lookup_cons (binding : Binding) (scope : Scope) (spelling : Ident) :
    lookup (binding :: scope) spelling =
      if binding.name = .ident spelling then some binding else lookup scope spelling := by
  by_cases h : binding.name = .ident spelling <;> simp [lookup, h]

theorem ScopeRel.lookup_new {old new : Ident} {scope renamed : Scope}
    (rel : ScopeRel old new scope renamed) : lookup scope new = none := by
  induction rel with
  | base binding scope spelled distinct _ freshNew =>
    rw [lookup_cons, ite_eq_right (by rw [spelled]; simpa using distinct)]
    exact freshNew
  | cons binding _ _ notNew ih => rw [lookup_cons, ite_eq_right notNew]; exact ih

theorem ScopeRel.lookup_old {old new : Ident} {scope renamed : Scope}
    (rel : ScopeRel old new scope renamed) :
    ∃ binding binding', lookup scope old = some binding ∧ lookup renamed new = some binding' ∧
      binding'.id = binding.id := by
  induction rel with
  | base binding scope spelled _ _ _ =>
    exact ⟨binding, { binding with name := .ident new }, by rw [lookup_cons, ite_eq_left spelled],
      by rw [lookup_cons, ite_eq_left rfl], rfl⟩
  | cons binding _ notOld notNew ih =>
    obtain ⟨b, b', h, h', hid⟩ := ih
    exact ⟨b, b', by rw [lookup_cons, ite_eq_right notOld, h], by rw [lookup_cons, ite_eq_right notNew, h'], hid⟩

theorem ScopeRel.lookup_other {old new : Ident} {scope renamed : Scope}
    (rel : ScopeRel old new scope renamed) {spelling : Ident} (notOld : spelling ≠ old)
    (notNew : spelling ≠ new) : lookup renamed spelling = lookup scope spelling := by
  induction rel with
  | base binding scope spelled _ freshOld _ =>
    rw [lookup_cons, lookup_cons, ite_eq_right (by simpa using notNew.symm),
      ite_eq_right (by rw [spelled]; simpa using notOld.symm)]
  | cons binding _ _ _ ih => rw [lookup_cons, lookup_cons, ih]

/-! ## Inversion of the resolver -/

theorem binary_ok {path : Path} {op : BindingId} {left right : Except Diagnostic Output}
    {output : Output} (h : binary path op left right = .ok output) :
    ∃ leftUses leftBindings rightUses rightBindings,
      left = .ok (leftUses, leftBindings) ∧ right = .ok (rightUses, rightBindings) ∧
      output = (use path op :: leftUses ++ rightUses, leftBindings ++ rightBindings) := by
  unfold binary at h
  cases hl : left with
  | error e => rw [hl] at h; cases h
  | ok l =>
    cases hr : right with
    | error e => rw [hl, hr] at h; cases h
    | ok r =>
      rw [hl, hr] at h
      obtain ⟨lu, lb⟩ := l
      obtain ⟨ru, rb⟩ := r
      exact ⟨lu, lb, ru, rb, rfl, rfl, (Except.ok.inj h).symm⟩

theorem binary_of_ok {path : Path} {op : BindingId} {lu ru : List (Path × Reference)}
    {lb rb : List Binding} :
    binary path op (.ok (lu, lb)) (.ok (ru, rb)) = .ok (use path op :: lu ++ ru, lb ++ rb) := rfl

theorem resolve_prime_ok {moduleId : ModuleId} {scope : Scope} {path : Path} {operand : Expr}
    {output : Output} (h : (Expr.prime operand).resolve moduleId scope path = .ok output) :
    ∃ uses bindings, operand.resolve moduleId scope (path ++ [.operand 0]) = .ok (uses, bindings) ∧
      output = (use path primeId :: uses, bindings) := by
  simp only [Expr.resolve] at h
  cases ho : operand.resolve moduleId scope (path ++ [.operand 0]) with
  | error e => rw [ho] at h; cases h
  | ok o =>
    rw [ho] at h
    obtain ⟨u, b⟩ := o
    exact ⟨u, b, rfl, (Except.ok.inj h).symm⟩

theorem resolve_letIn_ok {moduleId : ModuleId} {scope : Scope} {path : Path} {binder : Ident}
    {definition body : Expr} {output : Output}
    (h : (Expr.letIn binder definition body).resolve moduleId scope path = .ok output) :
    lookup scope binder = none ∧ ∃ du db bu bb,
      definition.resolve moduleId scope (path ++ [.letDecl 0] ++ [.body]) = .ok (du, db) ∧
      body.resolve moduleId (letBinding moduleId (path ++ [.letDecl 0]) binder :: scope)
        (path ++ [.body]) = .ok (bu, bb) ∧
      output = (du ++ bu, letBinding moduleId (path ++ [.letDecl 0]) binder :: db ++ bb) := by
  simp only [Expr.resolve] at h
  cases hl : lookup scope binder with
  | some previous => rw [hl] at h; cases h
  | none =>
    rw [hl] at h
    refine ⟨rfl, ?_⟩
    cases hd : definition.resolve moduleId scope (path ++ [.letDecl 0] ++ [.body]) with
    | error e => rw [hd] at h; cases h
    | ok d =>
      rw [hd] at h
      cases hb : body.resolve moduleId (letBinding moduleId (path ++ [.letDecl 0]) binder :: scope)
          (path ++ [.body]) with
      | error e => rw [hb] at h; cases h
      | ok b =>
        rw [hb] at h
        obtain ⟨du, db⟩ := d
        obtain ⟨bu, bb⟩ := b
        exact ⟨du, db, bu, bb, rfl, rfl, (Except.ok.inj h).symm⟩

theorem resolve_letIn_of_ok {moduleId : ModuleId} {scope : Scope} {path : Path} {binder : Ident}
    {definition body : Expr} {du bu : List (Path × Reference)} {db bb : List Binding}
    (fresh : lookup scope binder = none)
    (hd : definition.resolve moduleId scope (path ++ [.letDecl 0] ++ [.body]) = .ok (du, db))
    (hb : body.resolve moduleId (letBinding moduleId (path ++ [.letDecl 0]) binder :: scope)
      (path ++ [.body]) = .ok (bu, bb)) :
    (Expr.letIn binder definition body).resolve moduleId scope path =
      .ok (du ++ bu, letBinding moduleId (path ++ [.letDecl 0]) binder :: db ++ bb) := by
  simp only [Expr.resolve, fresh, hd, hb]
  rfl

/-! ## Renaming free uses in a related scope -/

/-- Substituting `new` for the free uses of `old` and resolving in the respelled
scope gives the same uses and bindings. -/
theorem resolve_subst {moduleId : ModuleId} {old new : Ident} :
    ∀ (expr : Expr) {scope renamed : Scope} {path : Path} {output : Output},
      ScopeRel old new scope renamed → expr.declares new = false →
      expr.resolve moduleId scope path = .ok output →
      (expr.subst old new).resolve moduleId renamed path = .ok output
  | .name spelling, scope, renamed, path, output, rel, _, h => by
    simp only [Expr.resolve] at h
    by_cases hold : spelling = old
    · subst hold
      obtain ⟨b, b', hb, hb', hid⟩ := rel.lookup_old
      rw [hb] at h
      simp only [Expr.subst, ↓reduceIte, Expr.resolve, hb']
      simpa [hid] using h
    · by_cases hnew : spelling = new
      · subst hnew
        rw [rel.lookup_new] at h
        cases h
      · simp only [Expr.subst, ite_eq_right hold, Expr.resolve, rel.lookup_other hold hnew]
        exact h
  | .prime operand, scope, renamed, path, output, rel, fresh, h => by
    obtain ⟨u, b, ho, rfl⟩ := resolve_prime_ok h
    simp only [Expr.subst, Expr.resolve,
      resolve_subst operand rel (by simpa [Expr.declares] using fresh) ho]
    rfl
  | .eq left right, scope, renamed, path, output, rel, fresh, h
  | .neq left right, scope, renamed, path, output, rel, fresh, h
  | .conj left right, scope, renamed, path, output, rel, fresh, h => by
    simp only [Expr.declares, Bool.or_eq_false_iff] at fresh
    simp only [Expr.resolve] at h
    obtain ⟨lu, lb, ru, rb, hl, hr, rfl⟩ := binary_ok h
    simp only [Expr.subst, Expr.resolve, resolve_subst left rel fresh.1 hl,
      resolve_subst right rel fresh.2 hr]
    rfl
  | .letIn binder definition body, scope, renamed, path, output, rel, fresh, h => by
    simp only [Expr.declares, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at fresh
    obtain ⟨⟨notNew, freshDef⟩, freshBody⟩ := fresh
    obtain ⟨free, du, db, bu, bb, hd, hb, rfl⟩ := resolve_letIn_ok h
    have notOld : binder ≠ old := by
      rintro rfl
      obtain ⟨b, _, hb, _⟩ := rel.lookup_old
      rw [hb] at free
      cases free
    have rel' := ScopeRel.cons (letBinding moduleId (path ++ [.letDecl 0]) binder) rel
      (by simpa [letBinding] using notOld) (by simpa [letBinding] using notNew)
    simp only [Expr.subst, ite_eq_right notOld]
    exact resolve_letIn_of_ok (by rw [rel.lookup_other notOld notNew]; exact free)
      (resolve_subst definition rel freshDef hd) (resolve_subst body rel' freshBody hb)

/-! ## Declaration identities -/

/-- Every binding declared while resolving at `path` has a site below `path`. -/
def Below (moduleId : ModuleId) (path : Path) (bindings : List Binding) : Prop :=
  ∀ binding ∈ bindings, ∃ suffix, binding.id = .declared ⟨moduleId, path ++ suffix⟩

theorem Below.append {moduleId : ModuleId} {path : Path} {left right : List Binding}
    (hl : Below moduleId path left) (hr : Below moduleId path right) :
    Below moduleId path (left ++ right) := by
  intro binding mem
  rcases List.mem_append.mp mem with h | h
  · exact hl binding h
  · exact hr binding h

theorem Below.extend {moduleId : ModuleId} {path : Path} (step : Path) {bindings : List Binding}
    (h : Below moduleId (path ++ step) bindings) : Below moduleId path bindings := by
  intro binding mem
  obtain ⟨suffix, hid⟩ := h binding mem
  exact ⟨step ++ suffix, by simpa using hid⟩

theorem resolve_below {moduleId : ModuleId} :
    ∀ (expr : Expr) {scope : Scope} {path : Path} {uses : List (Path × Reference)}
      {bindings : List Binding},
      expr.resolve moduleId scope path = .ok (uses, bindings) → Below moduleId path bindings
  | .name spelling, scope, path, uses, bindings, h => by
    simp only [Expr.resolve] at h
    split at h
    · cases h; intro _ mem; cases mem
    · cases h
  | .prime operand, scope, path, uses, bindings, h => by
    obtain ⟨u, b, ho, he⟩ := resolve_prime_ok h
    cases he
    exact (resolve_below operand ho).extend _
  | .eq left right, scope, path, uses, bindings, h
  | .neq left right, scope, path, uses, bindings, h
  | .conj left right, scope, path, uses, bindings, h => by
    simp only [Expr.resolve] at h
    obtain ⟨lu, lb, ru, rb, hl, hr, he⟩ := binary_ok h
    cases he
    exact ((resolve_below left hl).extend _).append ((resolve_below right hr).extend _)
  | .letIn binder definition body, scope, path, uses, bindings, h => by
    obtain ⟨_, du, db, bu, bb, hd, hb, he⟩ := resolve_letIn_ok h
    cases he
    intro binding mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨[.letDecl 0], rfl⟩
    · exact ((((resolve_below definition hd).extend _).extend _).append
        ((resolve_below body hb).extend _)) binding mem

theorem respell_append (id : BindingId) (new : Ident) (left right : List Binding) :
    respell id new (left ++ right) = respell id new left ++ respell id new right :=
  List.map_append ..

theorem respell_cons (id : BindingId) (new : Ident) (binding : Binding) (rest : List Binding) :
    respell id new (binding :: rest) =
      (if binding.id = id then { binding with name := .ident new } else binding) ::
        respell id new rest := rfl

theorem respell_of_not_below {moduleId : ModuleId} {path : Path} {id : BindingId} {new : Ident}
    {bindings : List Binding} (below : Below moduleId path bindings)
    (outside : ∀ suffix, id ≠ .declared ⟨moduleId, path ++ suffix⟩) :
    respell id new bindings = bindings := by
  unfold respell
  conv => rhs; rw [← List.map_id bindings]
  apply List.map_congr_left
  intro binding mem
  obtain ⟨suffix, hid⟩ := below binding mem
  rw [ite_eq_right (by rw [hid]; exact fun h => outside suffix h.symm)]
  rfl

/-- A name bound in the scope cannot be declared again below it. -/
theorem declares_of_resolve {moduleId : ModuleId} {spelling : Ident} :
    ∀ (expr : Expr) {scope : Scope} {path : Path} {output : Output},
      lookup scope spelling ≠ none → expr.resolve moduleId scope path = .ok output →
      expr.declares spelling = false
  | .name _, _, _, _, _, _ => rfl
  | .prime operand, scope, path, output, bound, h => by
    obtain ⟨u, b, ho, _⟩ := resolve_prime_ok h
    exact declares_of_resolve operand bound ho
  | .eq left right, scope, path, output, bound, h
  | .neq left right, scope, path, output, bound, h
  | .conj left right, scope, path, output, bound, h => by
    simp only [Expr.resolve] at h
    obtain ⟨lu, lb, ru, rb, hl, hr, _⟩ := binary_ok h
    simp [Expr.declares, declares_of_resolve left bound hl, declares_of_resolve right bound hr]
  | .letIn binder definition body, scope, path, output, bound, h => by
    obtain ⟨free, du, db, bu, bb, hd, hb, _⟩ := resolve_letIn_ok h
    have ne : binder ≠ spelling := by rintro rfl; exact bound free
    have bound' : lookup (letBinding moduleId (path ++ [.letDecl 0]) binder :: scope) spelling ≠ none := by
      rw [lookup_cons]; split <;> simp_all
    simp [Expr.declares, ne, declares_of_resolve definition bound hd,
      declares_of_resolve body bound' hb]

/-! ## Inversion of `Expr.rename` -/

theorem rename_prime {new : Ident} {site : Path} {operand renamed : Expr}
    (h : (Expr.prime operand).rename new site = some renamed) :
    ∃ tail operand', site = .operand 0 :: tail ∧ operand.rename new tail = some operand' ∧
      renamed = .prime operand' := by
  unfold Expr.rename at h
  split at h
  · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, o, rfl, ho, rfl⟩
  · cases h

/-- The two operand positions of a binary node. -/
theorem rename_binary {new : Ident} {site : Path} {left right renamed : Expr}
    {node : Expr → Expr → Expr}
    (h : (match site with
      | .operand 0 :: site => (left.rename new site).map (node · right)
      | .operand 1 :: site => (right.rename new site).map (node left)
      | _ => none) = some renamed) :
    (∃ tail left', site = .operand 0 :: tail ∧ left.rename new tail = some left' ∧
      renamed = node left' right) ∨
    (∃ tail right', site = .operand 1 :: tail ∧ right.rename new tail = some right' ∧
      renamed = node left right') := by
  split at h
  · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl ⟨_, l, rfl, hl, rfl⟩
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inr ⟨_, r, rfl, hr, rfl⟩
  · cases h

theorem rename_letIn {new : Ident} {site : Path} {binder : Ident} {definition body renamed : Expr}
    (h : (Expr.letIn binder definition body).rename new site = some renamed) :
    (site = [.letDecl 0] ∧ renamed = .letIn new definition (body.subst binder new)) ∨
    (∃ tail definition', site = .letDecl 0 :: .body :: tail ∧
      definition.rename new tail = some definition' ∧ renamed = .letIn binder definition' body) ∨
    (∃ tail body', site = .body :: tail ∧ body.rename new tail = some body' ∧
      renamed = .letIn binder definition body') := by
  unfold Expr.rename at h
  split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inr (.inl ⟨_, d, rfl, hd, rfl⟩)
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inr (.inr ⟨_, b, rfl, hb, rfl⟩)
  · cases h

/-! ## Renaming one binder -/

theorem not_below_body {moduleId : ModuleId} {path tail : Path} :
    ∀ suffix, BindingId.declared ⟨moduleId, path ++ .letDecl 0 :: tail⟩ ≠
      .declared ⟨moduleId, path ++ [.body] ++ suffix⟩ := by
  intro suffix h
  simp only [BindingId.declared.injEq, Site.mk.injEq, true_and, List.append_assoc,
    List.cons_append, List.nil_append, List.append_cancel_left_eq, List.cons.injEq,
    reduceCtorEq, false_and] at h

theorem not_below_operand {moduleId : ModuleId} {path tail : Path} {i j : Nat} (ne : i ≠ j) :
    ∀ suffix, BindingId.declared ⟨moduleId, path ++ .operand i :: tail⟩ ≠
      .declared ⟨moduleId, path ++ [.operand j] ++ suffix⟩ := by
  intro suffix h
  simp only [BindingId.declared.injEq, Site.mk.injEq, true_and, List.append_assoc,
    List.cons_append, List.nil_append, List.append_cancel_left_eq, List.cons.injEq,
    Step.operand.injEq] at h
  exact ne h.1

theorem not_below_letDecl_body {moduleId : ModuleId} {path tail : Path} :
    ∀ suffix, BindingId.declared ⟨moduleId, path ++ .body :: tail⟩ ≠
      .declared ⟨moduleId, path ++ [.letDecl 0] ++ [.body] ++ suffix⟩ := by
  intro suffix h
  simp only [BindingId.declared.injEq, Site.mk.injEq, true_and, List.append_assoc,
    List.cons_append, List.nil_append, List.append_cancel_left_eq, List.cons.injEq,
    reduceCtorEq, false_and] at h

/-- Renaming the LET binder at `site` to a name that is neither in scope nor
declared below keeps the uses and respells only that binding. -/
theorem resolve_rename {moduleId : ModuleId} {new : Ident} :
    ∀ (expr : Expr) {scope : Scope} {path site : Path} {uses : List (Path × Reference)}
      {bindings : List Binding} {renamed : Expr},
      lookup scope new = none → expr.declares new = false →
      expr.resolve moduleId scope path = .ok (uses, bindings) →
      expr.rename new site = some renamed →
      renamed.resolve moduleId scope path =
        .ok (uses, respell (.declared ⟨moduleId, path ++ site⟩) new bindings)
  | .name _, _, _, _, _, _, _, _, _, _, hr => by unfold Expr.rename at hr; cases hr
  | .prime operand, scope, path, site, uses, bindings, renamed, free, fresh, h, hr => by
    obtain ⟨u, b, ho, he⟩ := resolve_prime_ok h
    cases he
    obtain ⟨tail, operand', rfl, hsub, rfl⟩ := rename_prime hr
    have := resolve_rename operand free (by simpa [Expr.declares] using fresh) ho hsub
    simp only [List.append_assoc, List.singleton_append] at this
    simp only [Expr.resolve, this]
    rfl
  | .eq left right, scope, path, site, uses, bindings, renamed, free, fresh, h, hr
  | .neq left right, scope, path, site, uses, bindings, renamed, free, fresh, h, hr
  | .conj left right, scope, path, site, uses, bindings, renamed, free, fresh, h, hr => by
    simp only [Expr.declares, Bool.or_eq_false_iff] at fresh
    simp only [Expr.resolve] at h
    obtain ⟨lu, lb, ru, rb, hl, hr', he⟩ := binary_ok h
    cases he
    unfold Expr.rename at hr
    rcases rename_binary hr with ⟨tail, left', rfl, hsub, rfl⟩ | ⟨tail, right', rfl, hsub, rfl⟩
    · have := resolve_rename left free fresh.1 hl hsub
      simp only [List.append_assoc, List.singleton_append] at this
      simp only [Expr.resolve, this, hr', respell_append,
        respell_of_not_below (resolve_below right hr')
          (not_below_operand (i := 0) (j := 1) (by decide))]
      rfl
    · have := resolve_rename right free fresh.2 hr' hsub
      simp only [List.append_assoc, List.singleton_append] at this
      simp only [Expr.resolve, this, hl, respell_append,
        respell_of_not_below (resolve_below left hl)
          (not_below_operand (i := 1) (j := 0) (by decide))]
      rfl
  | .letIn binder definition body, scope, path, site, uses, bindings, renamed, free, fresh, h, hr => by
    have fresh' := fresh
    simp only [Expr.declares, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at fresh'
    obtain ⟨⟨notNew, freshDef⟩, freshBody⟩ := fresh'
    obtain ⟨unbound, du, db, bu, bb, hd, hb, he⟩ := resolve_letIn_ok h
    cases he
    rcases rename_letIn hr with ⟨rfl, rfl⟩ | ⟨tail, definition', rfl, hsub, rfl⟩ |
      ⟨tail, body', rfl, hsub, rfl⟩
    · have bound : lookup (letBinding moduleId (path ++ [.letDecl 0]) binder :: scope) binder ≠ none := by
        simp [lookup_cons, letBinding]
      have rel := ScopeRel.base (letBinding moduleId (path ++ [.letDecl 0]) binder) scope rfl
        notNew unbound free
      have hb' := resolve_subst body rel freshBody hb
      rw [resolve_letIn_of_ok free hd hb']
      simp only [respell, List.map_cons, List.map_append, ↓reduceIte, letBinding]
      rw [show db.map _ = db from respell_of_not_below (resolve_below definition hd)
          (fun suffix h => by simp at h),
        show bb.map _ = bb from respell_of_not_below (resolve_below body hb)
          (not_below_body (tail := []))]
    · have := resolve_rename definition free freshDef hd hsub
      have e : path ++ [.letDecl 0] ++ [.body] ++ tail = path ++ .letDecl 0 :: .body :: tail := by
        simp
      rw [e] at this
      rw [resolve_letIn_of_ok unbound this hb]
      simp only [respell_cons, respell_append,
        respell_of_not_below (resolve_below body hb) (not_below_body (tail := .body :: tail))]
      simp [respell, letBinding]
    · have free' : lookup (letBinding moduleId (path ++ [.letDecl 0]) binder :: scope) new = none := by
        rw [lookup_cons, ite_eq_right (by simpa [letBinding] using notNew)]; exact free
      have := resolve_rename body free' freshBody hb hsub
      have e : path ++ [.body] ++ tail = path ++ .body :: tail := by simp
      rw [e] at this
      rw [resolve_letIn_of_ok unbound hd this]
      simp only [respell_cons, respell_append,
        respell_of_not_below (resolve_below definition hd) not_below_letDecl_body]
      simp [respell, letBinding]

/-- A name already in scope at the LET declaration makes the renamed LET a
`conflictingName` error at that declaration. -/
theorem resolve_capture {moduleId : ModuleId} {scope : Scope} {path : Path} {binder new : Ident}
    {definition body : Expr} {previous : Binding} (bound : lookup scope new = some previous) :
    (Expr.letIn new definition (body.subst binder new)).resolve moduleId scope path =
      .error ⟨⟨moduleId, path ++ [.letDecl 0]⟩, .conflictingName (.ident new) previous.id⟩ := by
  simp only [Expr.resolve, bound]
  rfl

/-! ## Whole modules -/

theorem declareVariables_lookup {moduleId : ModuleId} {spelling : Ident} :
    ∀ (variables : List Ident) {scope : Scope} {declared : List Binding} {index : Nat}
      {final : Scope} {bindings : List Binding},
      declareVariables moduleId scope declared index variables = .ok (final, bindings) →
      lookup scope spelling = none → spelling ∉ variables → lookup final spelling = none
  | [], scope, declared, index, final, bindings, h, free, _ => by
    simp only [declareVariables] at h
    cases h
    exact free
  | head :: rest, scope, declared, index, final, bindings, h, free, notMem => by
    simp only [declareVariables] at h
    split at h
    · cases h
    · rw [List.mem_cons, not_or] at notMem
      refine declareVariables_lookup rest h ?_ notMem.2
      rw [lookup_cons, ite_eq_right (by simpa using Ne.symm notMem.1)]
      exact free

/-- The VARIABLES unit declares only at `[.unit 0, .member k]`. -/
def VariableSites (moduleId : ModuleId) (bindings : List Binding) : Prop :=
  ∀ binding ∈ bindings, ∃ index, binding.id = .declared ⟨moduleId, [.unit 0, .member index]⟩

theorem declareVariables_sites {moduleId : ModuleId} :
    ∀ (variables : List Ident) {scope : Scope} {declared : List Binding} {index : Nat}
      {final : Scope} {bindings : List Binding},
      declareVariables moduleId scope declared index variables = .ok (final, bindings) →
      VariableSites moduleId declared → VariableSites moduleId bindings
  | [], scope, declared, index, final, bindings, h, sites => by
    simp only [declareVariables] at h
    cases h
    exact sites
  | head :: rest, scope, declared, index, final, bindings, h, sites => by
    simp only [declareVariables] at h
    split at h
    · cases h
    · refine declareVariables_sites rest h ?_
      intro binding mem
      rcases List.mem_append.mp mem with mem | mem
      · exact sites binding mem
      · rw [List.mem_singleton] at mem
        exact ⟨index, by rw [mem]⟩

/-- Renaming a LET binder of a resolved module to a fresh identifier keeps the
reference table and respells only the renamed binding. -/
theorem Spec.resolve_rename {moduleId : ModuleId} {spec renamed : Spec} {new : Ident} {site : Path}
    {resolved : Resolved} (fresh : spec.Fresh new) (h : spec.resolve moduleId = .ok resolved)
    (hr : spec.rename new site = some renamed) :
    renamed.resolve moduleId =
      .ok (resolved.respell (.declared ⟨moduleId, [.unit 1, .body] ++ site⟩) new) := by
  obtain ⟨body', hbody, rfl⟩ := Option.map_eq_some_iff.mp hr
  unfold Spec.resolve at h ⊢
  simp only [Spec.variableScope] at h ⊢
  cases hv : declareVariables moduleId reserved [] 0 spec.variables with
  | error e => rw [hv] at h; cases h
  | ok v =>
    obtain ⟨scope, variables⟩ := v
    rw [hv] at h
    simp only [bind, Except.bind] at h ⊢
    split at h
    · cases h
    · rename_i hdef
      cases hb : spec.body.resolve moduleId scope ([.unit 1] ++ [.body]) with
      | error e => rw [hb] at h; cases h
      | ok o =>
        obtain ⟨uses, bindings⟩ := o
        rw [hb] at h
        cases h
        have free := declareVariables_lookup spec.variables hv fresh.not_reserved fresh.not_variable
        rw [AlphaRenaming.resolve_rename spec.body free fresh.not_declared hb hbody]
        simp only [pure, Except.pure, Resolved.respell, respell_append, respell_cons]
        have sites := declareVariables_sites spec.variables hv (by intro _ mem; cases mem)
        have keep : respell (.declared ⟨moduleId, .unit 1 :: .body :: site⟩) new variables =
            variables := by
          unfold respell
          conv => rhs; rw [← List.map_id variables]
          apply List.map_congr_left
          intro binding mem
          obtain ⟨index, hid⟩ := sites binding mem
          rw [ite_eq_right (by rw [hid]; simp)]
          rfl
        simp [keep]

/-! ## Lowering -/

section Lowering

variable {signature : DataElab.ExternalSignature}

abbrev Env (signature : DataElab.ExternalSignature) := List (Ident × DataElab.Term signature)

/-- The lowering environment before and after the rename: the innermost meaning
of `old` is filed under `new`. -/
inductive EnvRel (old new : Ident) : Env signature → Env signature → Prop where
  | base (meaning : DataElab.Term signature) (env : Env signature) (distinct : old ≠ new)
      (freshNew : env.lookup new = none) :
      EnvRel old new ((old, meaning) :: env) ((new, meaning) :: env)
  | cons (spelling : Ident) (meaning : DataElab.Term signature) {env renamed : Env signature}
      (rel : EnvRel old new env renamed) (notOld : spelling ≠ old) (notNew : spelling ≠ new) :
      EnvRel old new ((spelling, meaning) :: env) ((spelling, meaning) :: renamed)

theorem lookup_env_cons (spelling key : Ident) (meaning : DataElab.Term signature)
    (env : Env signature) :
    ((spelling, meaning) :: env).lookup key = if key = spelling then some meaning else env.lookup key := by
  by_cases h : key = spelling
  · simp [List.lookup, h]
  · have hb : (key == spelling) = false := by simpa using h
    simp [List.lookup, hb, h]

theorem EnvRel.lookup_new {old new : Ident} {env renamed : Env signature}
    (rel : EnvRel old new env renamed) : env.lookup new = none := by
  induction rel with
  | base meaning env distinct freshNew =>
    rw [lookup_env_cons, ite_eq_right (Ne.symm distinct)]; exact freshNew
  | cons spelling meaning _ _ notNew ih =>
    rw [lookup_env_cons, ite_eq_right (Ne.symm notNew)]; exact ih

theorem EnvRel.lookup_old {old new : Ident} {env renamed : Env signature}
    (rel : EnvRel old new env renamed) : renamed.lookup new = env.lookup old := by
  induction rel with
  | base meaning env => rw [lookup_env_cons, lookup_env_cons, ite_eq_left rfl, ite_eq_left rfl]
  | cons spelling meaning _ notOld notNew ih =>
    rw [lookup_env_cons, lookup_env_cons, ite_eq_right (Ne.symm notNew),
      ite_eq_right (Ne.symm notOld), ih]

theorem EnvRel.lookup_other {old new : Ident} {env renamed : Env signature}
    (rel : EnvRel old new env renamed) {spelling : Ident} (notOld : spelling ≠ old)
    (notNew : spelling ≠ new) : renamed.lookup spelling = env.lookup spelling := by
  induction rel with
  | base meaning env =>
    rw [lookup_env_cons, lookup_env_cons, ite_eq_right notNew, ite_eq_right notOld]
  | cons spelling' meaning _ _ _ ih => rw [lookup_env_cons, lookup_env_cons, ih]

theorem lower_prime_some {moduleId : ModuleId} {env : Env signature} {path : Path} {operand : Expr}
    {term : DataElab.Term signature} (h : (Expr.prime operand).lower moduleId env path = some term) :
    ∃ inner, operand.lower moduleId env (path ++ [.operand 0]) = some inner ∧
      term = .prime ⟨moduleId, path⟩ inner := by
  simp only [Expr.lower] at h
  obtain ⟨inner, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨inner, hi, rfl⟩

theorem lower_binary_some {moduleId : ModuleId} {env : Env signature} {path : Path}
    {left right : Expr} {term : DataElab.Term signature}
    {node : DataElab.Term signature → DataElab.Term signature → DataElab.Term signature}
    (h : (left.lower moduleId env (path ++ [.operand 0]) >>= fun l =>
      right.lower moduleId env (path ++ [.operand 1]) >>= fun r => pure (node l r)) = some term) :
    ∃ l r, left.lower moduleId env (path ++ [.operand 0]) = some l ∧
      right.lower moduleId env (path ++ [.operand 1]) = some r ∧ term = node l r := by
  cases hl : left.lower moduleId env (path ++ [.operand 0]) with
  | none => rw [hl] at h; cases h
  | some l =>
    cases hr : right.lower moduleId env (path ++ [.operand 1]) with
    | none => rw [hl, hr] at h; cases h
    | some r =>
      rw [hl, hr] at h
      exact ⟨l, r, rfl, rfl, (Option.some.inj h).symm⟩

theorem lower_letIn_some {moduleId : ModuleId} {env : Env signature} {path : Path}
    {binder : Ident} {definition body : Expr} {term : DataElab.Term signature}
    (h : (Expr.letIn binder definition body).lower moduleId env path = some term) :
    ∃ meaning, definition.lower moduleId env (path ++ [.letDecl 0, .body]) = some meaning ∧
      body.lower moduleId ((binder, meaning) :: env) (path ++ [.body]) = some term := by
  simp only [Expr.lower] at h
  cases hd : definition.lower moduleId env (path ++ [.letDecl 0, .body]) with
  | none => rw [hd] at h; cases h
  | some meaning => rw [hd] at h; exact ⟨meaning, rfl, h⟩

theorem lower_letIn_of_some {moduleId : ModuleId} {env : Env signature} {path : Path}
    {binder : Ident} {definition body : Expr} {meaning term : DataElab.Term signature}
    (hd : definition.lower moduleId env (path ++ [.letDecl 0, .body]) = some meaning)
    (hb : body.lower moduleId ((binder, meaning) :: env) (path ++ [.body]) = some term) :
    (Expr.letIn binder definition body).lower moduleId env path = some term := by
  simp only [Expr.lower, hd]
  exact hb

/-- Substituting `new` for the free uses of `old` and lowering in the related
environment gives the same term. -/
theorem lower_subst {moduleId : ModuleId} {old new : Ident} :
    ∀ (expr : Expr) {env renamed : Env signature} {path : Path} {term : DataElab.Term signature},
      EnvRel old new env renamed → expr.declares new = false → expr.declares old = false →
      expr.lower moduleId env path = some term →
      (expr.subst old new).lower moduleId renamed path = some term
  | .name spelling, env, renamed, path, term, rel, _, _, h => by
    simp only [Expr.lower] at h
    by_cases hold : spelling = old
    · subst hold
      simp only [Expr.subst, ↓reduceIte, Expr.lower, rel.lookup_old]
      exact h
    · by_cases hnew : spelling = new
      · subst hnew; rw [rel.lookup_new] at h; cases h
      · simp only [Expr.subst, ite_eq_right hold, Expr.lower, rel.lookup_other hold hnew]
        exact h
  | .prime operand, env, renamed, path, term, rel, freshNew, freshOld, h => by
    obtain ⟨inner, hi, rfl⟩ := lower_prime_some h
    simp only [Expr.subst, Expr.lower, lower_subst operand rel (by simpa [Expr.declares] using freshNew)
      (by simpa [Expr.declares] using freshOld) hi]
    rfl
  | .eq left right, env, renamed, path, term, rel, freshNew, freshOld, h
  | .neq left right, env, renamed, path, term, rel, freshNew, freshOld, h
  | .conj left right, env, renamed, path, term, rel, freshNew, freshOld, h => by
    simp only [Expr.declares, Bool.or_eq_false_iff] at freshNew freshOld
    simp only [Expr.lower] at h
    obtain ⟨l, r, hl, hr, rfl⟩ := lower_binary_some h
    simp only [Expr.subst, Expr.lower, lower_subst left rel freshNew.1 freshOld.1 hl,
      lower_subst right rel freshNew.2 freshOld.2 hr]
    rfl
  | .letIn binder definition body, env, renamed, path, term, rel, freshNew, freshOld, h => by
    simp only [Expr.declares, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at freshNew freshOld
    obtain ⟨⟨notNew, newDef⟩, newBody⟩ := freshNew
    obtain ⟨⟨notOld, oldDef⟩, oldBody⟩ := freshOld
    obtain ⟨meaning, hd, hb⟩ := lower_letIn_some h
    simp only [Expr.subst, ite_eq_right notOld]
    exact lower_letIn_of_some (lower_subst definition rel newDef oldDef hd)
      (lower_subst body (.cons binder meaning rel notOld notNew) newBody oldBody hb)

/-- Lowering a resolved expression after a rename to a name that is unbound in
the lowering environment and declared nowhere below gives the same term. -/
theorem lower_rename {moduleId : ModuleId} {new : Ident} :
    ∀ (expr : Expr) {scope : Scope} {env : Env signature} {resolvedPath path site : Path}
      {output : Output} {term : DataElab.Term signature} {renamed : Expr},
      env.lookup new = none → expr.declares new = false →
      expr.resolve moduleId scope resolvedPath = .ok output →
      expr.lower moduleId env path = some term → expr.rename new site = some renamed →
      renamed.lower moduleId env path = some term
  | .name _, _, _, _, _, _, _, _, _, _, _, _, _, hr => by unfold Expr.rename at hr; cases hr
  | .prime operand, scope, env, rp, path, site, output, term, renamed, free, fresh, h, hl, hr => by
    obtain ⟨u, b, ho, _⟩ := resolve_prime_ok h
    obtain ⟨inner, hi, rfl⟩ := lower_prime_some hl
    obtain ⟨tail, operand', rfl, hsub, rfl⟩ := rename_prime hr
    simp only [Expr.lower,
      lower_rename operand free (by simpa [Expr.declares] using fresh) ho hi hsub]
    rfl
  | .eq left right, scope, env, rp, path, site, output, term, renamed, free, fresh, h, hl, hr
  | .neq left right, scope, env, rp, path, site, output, term, renamed, free, fresh, h, hl, hr
  | .conj left right, scope, env, rp, path, site, output, term, renamed, free, fresh, h, hl, hr => by
    simp only [Expr.declares, Bool.or_eq_false_iff] at fresh
    simp only [Expr.resolve] at h
    obtain ⟨lu, lb, ru, rb, rl, rr, _⟩ := binary_ok h
    simp only [Expr.lower] at hl
    obtain ⟨l, r, ll, lr, rfl⟩ := lower_binary_some hl
    unfold Expr.rename at hr
    rcases rename_binary hr with ⟨tail, left', rfl, hsub, rfl⟩ | ⟨tail, right', rfl, hsub, rfl⟩
    · simp only [Expr.lower, lower_rename left free fresh.1 rl ll hsub, lr]
      rfl
    · simp only [Expr.lower, lower_rename right free fresh.2 rr lr hsub, ll]
      rfl
  | .letIn binder definition body, scope, env, rp, path, site, output, term, renamed, free, fresh,
      h, hl, hr => by
    simp only [Expr.declares, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at fresh
    obtain ⟨⟨notNew, freshDef⟩, freshBody⟩ := fresh
    obtain ⟨_, du, db, bu, bb, rd, rb, _⟩ := resolve_letIn_ok h
    obtain ⟨meaning, hd, hb⟩ := lower_letIn_some hl
    rcases rename_letIn hr with ⟨rfl, rfl⟩ | ⟨tail, definition', rfl, hsub, rfl⟩ |
      ⟨tail, body', rfl, hsub, rfl⟩
    · have bound : lookup (letBinding moduleId (rp ++ [.letDecl 0]) binder :: scope) binder ≠ none := by
        simp [lookup_cons, letBinding]
      exact lower_letIn_of_some hd (lower_subst body (.base meaning env notNew free) freshBody
        (declares_of_resolve body bound rb) hb)
    · exact lower_letIn_of_some (lower_rename definition free freshDef rd hd hsub) hb
    · have free' : ((binder, meaning) :: env).lookup new = none := by
        rw [lookup_env_cons, ite_eq_right (Ne.symm notNew)]; exact free
      exact lower_letIn_of_some hd (lower_rename body free' freshBody rb hb hsub)

theorem lookup_variables {moduleId : ModuleId} {spelling : Ident} :
    ∀ (variables : List Ident) (start : Nat), spelling ∉ variables →
      ((variables.zipIdx start).map fun (name, index) =>
        (name, (DataElab.Term.flexible (.declared ⟨moduleId, [.unit 0, .member index]⟩) :
          DataElab.Term signature))).lookup spelling = none
  | [], _, _ => rfl
  | head :: rest, start, notMem => by
    rw [List.mem_cons, not_or] at notMem
    simp only [List.zipIdx_cons, List.map_cons]
    rw [lookup_env_cons, ite_eq_right notMem.1]
    exact lookup_variables rest (start + 1) notMem.2

/-- Renaming a LET binder of a resolved module to a fresh identifier keeps its
lowered term. -/
theorem Spec.lower_rename {moduleId : ModuleId} {spec renamed : Spec} {new : Ident} {site : Path}
    {resolved : Resolved} {term : DataElab.Term signature} (fresh : spec.Fresh new)
    (h : spec.resolve moduleId = .ok resolved) (hl : spec.lower moduleId = some term)
    (hr : spec.rename new site = some renamed) : renamed.lower moduleId = some term := by
  obtain ⟨body', hbody, rfl⟩ := Option.map_eq_some_iff.mp hr
  unfold Spec.resolve at h
  simp only [Spec.variableScope] at h
  cases hv : declareVariables moduleId reserved [] 0 spec.variables with
  | error e => rw [hv] at h; cases h
  | ok v =>
    obtain ⟨scope, variables⟩ := v
    rw [hv] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · cases hb : spec.body.resolve moduleId scope ([.unit 1] ++ [.body]) with
      | error e => rw [hb] at h; cases h
      | ok o =>
        exact AlphaRenaming.lower_rename spec.body (lookup_variables spec.variables 0 fresh.not_variable)
          fresh.not_declared hb hl hbody

end Lowering

end Silmaril.Proofs.Logic.Temporal.TLA.AlphaRenaming
