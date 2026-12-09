module

public import Silmaril.Proofs.Cerberus.Bmc.CatSmt.Eval

public section
namespace Silmaril.Cerberus.Bmc.CatSmt.Proofs

open Cat Silmaril.Logic.Smt

private inductive Matched {α β : Type} (R : α → β → Prop) : Except Error α → Except Error β → Prop
  | ok {a b} : R a b → Matched R (.ok a) (.ok b)
  | error (e : Error) : Matched R (.error e) (.error e)

private theorem Matched.bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {x : Except Error α} {y : Except Error β} {f : α → Except Error γ} {g : β → Except Error δ}
    (h : Matched R x y) (hf : ∀ a b, R a b → Matched S (f a) (g b)) :
    Matched S (x >>= f) (y >>= g) := by
  cases h with
  | ok h => exact hf _ _ h
  | error e => exact .error e

private inductive Shape {α β : Type} (R : α → β → Prop) : SimpleExpr α → SimpleExpr β → Prop
  | prim (r) : Shape R (.prim r) (.prim r)
  | ref {a b} : R a b → Shape R (.ref a) (.ref b)
  | inv {a b} : Shape R a b → Shape R (.inv a) (.inv b)
  | union {a b c d} : Shape R a b → Shape R c d → Shape R (.union a c) (.union b d)
  | inter {a b c d} : Shape R a b → Shape R c d → Shape R (.inter a c) (.inter b d)
  | seq {a b c d} : Shape R a b → Shape R c d → Shape R (.seq a c) (.seq b d)
  | diff {a b c d} : Shape R a b → Shape R c d → Shape R (.diff a c) (.diff b d)
  | identity (s) : Shape R (.identity s) (.identity s)
  | prod (s t) : Shape R (.prod s t) (.prod s t)
  | optional {a b} : Shape R a b → Shape R (.optional a) (.optional b)

private inductive Entries {α β : Type} (R : α → β → Prop) : BindingsOf α → BindingsOf β → Prop
  | nil : Entries R [] []
  | cons {name a b xs ys} : R a b → Entries R xs ys → Entries R ((name,a)::xs) ((name,b)::ys)

private theorem lookup_match {α β : Type} {R : α → β → Prop} {xs ys} (h : @Entries α β R xs ys)
    (name : Name) : Matched R (BindingsOf.require xs name) (BindingsOf.require ys name) := by
  induction h with
  | nil => exact .error _
  | @cons k _ _ _ _ hr _ ih =>
    unfold BindingsOf.require
    simp only [List.lookup_cons]
    cases name == k
    · exact ih
    · exact .ok hr

private theorem lookup_some {α β : Type} {R : α → β → Prop} {xs ys} (h : @Entries α β R xs ys)
    (name : Name) : (List.lookup name xs).isSome = (List.lookup name ys).isSome := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.lookup_cons]; split <;> first | rfl | exact ih

private theorem resolve_match {α β : Type} {R : α → β → Prop} {xs ys} (h : @Entries α β R xs ys)
    (e : SimpleExpr Name) : Matched (Shape R) (e.resolve xs) (e.resolve ys) := by
  induction e <;> simp only [SimpleExpr.resolve]
  case prim r => exact .ok (.prim r)
  case ref x => exact (lookup_match h x).bind fun _ _ hr => .ok (.ref hr)
  case inv _ ih => exact ih.bind fun _ _ hr => .ok (.inv hr)
  case union _ _ hl hr => exact hl.bind fun _ _ h₁ => hr.bind fun _ _ h₂ => .ok (.union h₁ h₂)
  case inter _ _ hl hr => exact hl.bind fun _ _ h₁ => hr.bind fun _ _ h₂ => .ok (.inter h₁ h₂)
  case seq _ _ hl hr => exact hl.bind fun _ _ h₁ => hr.bind fun _ _ h₂ => .ok (.seq h₁ h₂)
  case diff _ _ hl hr => exact hl.bind fun _ _ h₁ => hr.bind fun _ _ h₂ => .ok (.diff h₁ h₂)
  case identity s => exact .ok (.identity s)
  case prod s t => exact .ok (.prod s t)
  case optional _ ih => exact ih.bind fun _ _ hr => .ok (.optional hr)

-- A common syntax tree with paired leaves lets the evaluation lemmas use the
-- reference-cell hypotheses, including after CAT prepares a binding.
private def project {α β : Type} (f : α → β) : SimpleExpr α → SimpleExpr β
  | .prim r => .prim r
  | .ref a => .ref (f a)
  | .inv e => .inv (project f e)
  | .union l r => .union (project f l) (project f r)
  | .inter l r => .inter (project f l) (project f r)
  | .seq l r => .seq (project f l) (project f r)
  | .diff l r => .diff (project f l) (project f r)
  | .identity s => .identity s
  | .prod l r => .prod l r
  | .optional e => .optional (project f e)

private theorem paired {α β : Type} {R : α → β → Prop} {x y} (h : @Shape α β R x y) :
    ∃ e : SimpleExpr {p : α × β // R p.1 p.2}, project (fun p => p.val.1) e = x ∧
      project (fun p => p.val.2) e = y := by
  induction h with
  | ref h => exact ⟨.ref ⟨(_, _), h⟩, rfl, rfl⟩
  | prim r => exact ⟨.prim r, rfl, rfl⟩
  | identity s => exact ⟨.identity s, rfl, rfl⟩
  | prod s t => exact ⟨.prod s t, rfl, rfl⟩
  | inv _ ih => obtain ⟨e, rfl, rfl⟩ := ih; exact ⟨.inv e, rfl, rfl⟩
  | optional _ ih => obtain ⟨e, rfl, rfl⟩ := ih; exact ⟨.optional e, rfl, rfl⟩
  | union _ _ hl hr => obtain ⟨l, rfl, rfl⟩ := hl; obtain ⟨r, rfl, rfl⟩ := hr; exact ⟨.union l r, rfl, rfl⟩
  | inter _ _ hl hr => obtain ⟨l, rfl, rfl⟩ := hl; obtain ⟨r, rfl, rfl⟩ := hr; exact ⟨.inter l r, rfl, rfl⟩
  | seq _ _ hl hr => obtain ⟨l, rfl, rfl⟩ := hl; obtain ⟨r, rfl, rfl⟩ := hr; exact ⟨.seq l r, rfl, rfl⟩
  | diff _ _ hl hr => obtain ⟨l, rfl, rfl⟩ := hl; obtain ⟨r, rfl, rfl⟩ := hr; exact ⟨.diff l r, rfl, rfl⟩

private theorem project_bounds {α β : Type} (f : α → β) (e : SimpleExpr α) :
    (project f e).bounds = e.bounds := by
  induction e <;> simp [project, SimpleExpr.bounds, *]

private theorem project_head {α β : Type} (f : α → β) (e : SimpleExpr α) :
    (project f e).stripHead = project f e.stripHead := by
  induction e with
  | seq l r ih _ => cases l <;> simp_all [project, SimpleExpr.stripHead]
  | _ => rfl

private theorem project_tail {α β : Type} (f : α → β) (e : SimpleExpr α) :
    (project f e).stripTail = project f e.stripTail := by
  induction e with
  | seq l r _ ih => cases r <;> simp_all [project, SimpleExpr.stripTail]
  | _ => rfl

private theorem project_simple {n : Nat} {α β : Type} (ι : Inputs n)
    (f : α → β) (g : β → FiniteGuarded.TermMatrix n) (e : SimpleExpr α) :
    simpleTerms ι g (project f e) = simpleTerms ι (g ∘ f) e := by
  induction e <;> simp [project, simpleTerms, *]

private theorem project_eval {n : Nat} {α β : Type} (η : Env n)
    (f : α → β) (g : β → Matrix n) (e : SimpleExpr α) :
    (project f e).eval η g = e.eval η (g ∘ f) := by
  induction e <;> simp [project, SimpleExpr.eval, *]

private def projectExpr {α β : Type} (f : α → β) : Expr α → Expr β
  | .simple e => .simple (project f e)
  | .plus e => .plus (project f e)
  | .star e => .star (project f e)

private theorem project_binding {n : Nat} {α β : Type} (ι : Inputs n)
    (f : α → β) (g : β → FiniteGuarded.TermMatrix n) (e : Expr α) :
    bindingTerms ι g (projectExpr f e) = bindingTerms ι (g ∘ f) e := by
  cases e <;> simp [projectExpr, bindingTerms, Expr.prepare, project_bounds, project_head,
    project_tail, exprTerms, project_simple]

private theorem project_evalBinding {n : Nat} {α β : Type} (η : Env n)
    (f : α → β) (g : β → Matrix n) (e : Expr α) :
    (projectExpr f e).evalBinding η g = e.evalBinding η (g ∘ f) := by
  cases e <;> simp [projectExpr, Expr.evalBinding, Expr.prepare, project_bounds, project_head,
    project_tail, Expr.eval, project_eval]

private theorem resolved_expr {α β : Type} {R : α → β → Prop} {xs ys} (h : @Entries α β R xs ys)
    (e : Expr Name) : Matched (fun x y => ∃ t : Expr {p : α × β // R p.1 p.2},
      projectExpr (fun p => p.val.1) t = x ∧ projectExpr (fun p => p.val.2) t = y)
      (e.resolve xs) (e.resolve ys) := by
  cases e <;> simp only [Expr.resolve]
  case simple e => exact (resolve_match h e).bind fun _ _ hr =>
    let ⟨t, hl, hr⟩ := paired hr; .ok ⟨.simple t, congrArg Expr.simple hl, congrArg Expr.simple hr⟩
  case plus e => exact (resolve_match h e).bind fun _ _ hr =>
    let ⟨t, hl, hr⟩ := paired hr; .ok ⟨.plus t, congrArg Expr.plus hl, congrArg Expr.plus hr⟩
  case star e => exact (resolve_match h e).bind fun _ _ hr =>
    let ⟨t, hl, hr⟩ := paired hr; .ok ⟨.star t, congrArg Expr.star hl, congrArg Expr.star hr⟩

private theorem extend_match {n : Nat} {Γ ρ ι η} (h : @Interprets n Γ ρ ι η)
    {xs ys} (hxy : Entries (CellEval Γ ρ) xs ys) (b : Binding) :
    Matched (Entries (CellEval Γ ρ)) (b.extend (bindingTerms ι id) xs)
      (b.extend (fun e => e.evalBinding η id) ys) := by
  simp only [Binding.extend, ← lookup_some hxy b.name]
  split
  · exact .error _
  split
  · exact .error _
  apply (resolved_expr hxy b.body).bind
  rintro _ _ ⟨t, rfl, rfl⟩
  apply Matched.ok
  apply Entries.cons _ hxy
  rw [project_binding, project_evalBinding]
  exact evalBinding h (fun p => p.property) t

private theorem fold_match {α β : Type} {R : α → β → Prop}
    {f : α → Binding → Except Error α} {g : β → Binding → Except Error β}
    (h : ∀ a b, R a b → ∀ k, Matched R (f a k) (g b k))
    (bs : List Binding) {x y} (hxy : R x y) : Matched R (bs.foldlM f x) (bs.foldlM g y) := by
  induction bs generalizing x y with
  | nil => exact .ok hxy
  | cons b bs ih => exact (h x y hxy b).bind fun _ _ hr => ih hr

private theorem map_match {α β γ δ : Type} {u : α → δ} {v : β → δ}
    {f : γ → Except Error α} {g : γ → Except Error β}
    (h : ∀ c, Matched (fun a b => u a = v b) (f c) (g c)) (cs : List γ) :
    Matched (fun xs ys => xs.map u = ys.map v) (cs.mapM f) (cs.mapM g) := by
  induction cs with
  | nil => exact .ok rfl
  | cons c cs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact (h c).bind fun _ _ hr => ih.bind fun _ _ hs => .ok (by simp [hr, hs])

private theorem bind_match {n : Nat} {Γ ρ ι η} (h : @Interprets n Γ ρ ι η) (p : Program) :
    Matched (Entries (CellEval Γ ρ)) (p.bindWith (bindingTerms ι id)) (p.evalBindings η) := by
  simp only [Program.evalBindings, Program.bindWith]
  apply (fold_match (fun _ _ => extend_match h) p.bindings Entries.nil).bind
  intro xs ys hr
  have heq : (List.lookup .hb xs).isNone = (List.lookup .hb ys).isNone := by
    simp only [← Option.not_isSome, lookup_some hr .hb]
  rw [← heq]
  split
  · exact .error _
  · exact .ok hr

theorem evalNamed {n : Nat} {Γ ρ ι η} (h : @Interprets n Γ ρ ι η)
    (p : Program) (k : Name) (a b : Fin n) :
    (compileNamed p ι k).map (fun ts => (ts a b).eval Γ ρ) =
      (p.evalBindings η >>= fun bs => bs.require k).map (fun r => some (.bool (r a b))) := by
  have go {x y} (m : Matched (CellEval Γ ρ) x y) :
      x.map (fun ts => (ts a b).eval Γ ρ) = y.map (fun r => some (.bool (r a b))) := by
    cases m with
    | ok hr => exact congrArg Except.ok (hr a b)
    | error => rfl
  exact go ((bind_match h p).bind (fun _ _ hr => lookup_match hr k))

private theorem checks_match {n : Nat} {Γ ρ ι η} (h : @Interprets n Γ ρ ι η) (p : Program) :
    Matched (fun ts bs => ts.map (Term.eval Γ ρ) = bs.map (some ∘ Val.bool))
      (compileChecks p ι) (p.evalChecks η) := by
  simp only [compileChecks, Program.evalChecks, Program.checkWith]
  apply (bind_match h p).bind
  intro xs ys hr
  apply map_match
  intro c
  simp only [Constraint.checkWith]
  apply (resolve_match hr c.body).bind
  rintro _ _ hs
  obtain ⟨e, rfl, rfl⟩ := paired hs
  apply Matched.ok
  simp only [Env.evalCheck, project_simple, project_eval]
  exact evalCheck (evalGuard h (evalSimple h (fun t => t.property) e)) c.kind

theorem evalChecks {n : Nat} {Γ ρ ι η} (h : @Interprets n Γ ρ ι η) (p : Program) :
    (compileChecks p ι).map (List.map (Term.eval Γ ρ)) =
      (p.evalChecks η).map (List.map (some ∘ Val.bool)) := by
  have go {α β γ : Type} {f : α → γ} {g : β → γ} {x y}
      (hm : @Matched α β (fun a b => f a = g b) x y) : x.map f = y.map g := by
    cases hm with
    | error _ => rfl
    | ok heq => exact congrArg Except.ok heq
  exact go (checks_match h p)

private theorem project_resolved {α : Type} (bs : BindingsOf α) (fallback : α) (e : SimpleExpr Name)
    {r : SimpleExpr α} (h : e.resolve bs = .ok r) : project (fun k => (bs.lookup k).getD fallback) e = r := by
  induction e generalizing r with
  | prim r => cases h; rfl
  | identity s => cases h; rfl
  | prod s t => cases h; rfl
  | ref k =>
    cases he : bs.lookup k <;> simp [SimpleExpr.resolve, BindingsOf.require, he, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at h
    subst r
    simp [project, he]
  | inv e ih | optional e ih =>
    cases he : e.resolve bs <;> simp [SimpleExpr.resolve, he, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    subst r
    simp [project, ih he]
  | union l q il ir | inter l q il ir | seq l q il ir | diff l q il ir =>
    cases hl : l.resolve bs <;> cases hr : q.resolve bs <;>
      simp [SimpleExpr.resolve, hl, hr, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    subst_vars
    simp [project, il hl, ir hr]

private theorem project_expr_resolved {α : Type} (bs : BindingsOf α) (fallback : α) (e : Expr Name)
    {r : Expr α} (h : e.resolve bs = .ok r) : projectExpr (fun k => (bs.lookup k).getD fallback) e = r := by
  cases e <;> rename_i x <;> cases he : x.resolve bs <;>
    simp [Expr.resolve, he, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  all_goals subst r; simp [projectExpr, project_resolved bs fallback x he]

private abbrev getRef {n : Nat} (bs : Bindings n) (k : Name) : Matrix n :=
  (bs.lookup k).getD (fun _ _ => false)

private def directBind {n : Nat} (η : Env n) (bs : Bindings n) (b : Binding) : Bindings n :=
  (b.name, b.body.evalBinding η (getRef bs)) :: bs

private def directCheck {n : Nat} (η : Env n) (bs : Bindings n) (c : Constraint) : Bool :=
  c.kind.test ((c.body.eval η (getRef bs)).guard η.active)

private theorem bind_direct {n : Nat} (η : Env n) (bs : Bindings n) (b : Binding) {out : Bindings n}
    (h : Binding.extend (fun e => e.evalBinding η id) bs b = .ok out) : directBind η bs b = out := by
  by_cases hr : (b.name == .ordinary "__bmc_hb") = true
  · simp only [Binding.extend, hr] at h
    contradiction
  by_cases hd : (bs.lookup b.name).isSome = true
  · simp only [Binding.extend, hr, hd] at h
    contradiction
  cases he : b.body.resolve bs <;>
    simp [Binding.extend, hr, hd, he, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  subst out
  simp only [directBind, ← project_expr_resolved bs (fun _ _ => false) b.body he, project_evalBinding]
  rfl

private theorem check_direct {n : Nat} (η : Env n) (bs : Bindings n) (c : Constraint) {out : Bool}
    (h : c.checkWith bs η.evalCheck = .ok out) : directCheck η bs c = out := by
  cases he : c.body.resolve bs <;>
    simp [Constraint.checkWith, he, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  subst out
  simp only [directCheck, Env.evalCheck, ← project_resolved bs (fun _ _ => false) c.body he, project_eval]
  rfl

private theorem binds_direct {n : Nat} (η : Env n) (xs : List Binding) (bs out : Bindings n)
    (h : xs.foldlM (Binding.extend (fun e => e.evalBinding η id)) bs = .ok out) :
    xs.foldl (directBind η) bs = out := by
  induction xs generalizing bs with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases he : Binding.extend (fun e => e.evalBinding η id) bs x <;>
      simp [List.foldlM_cons, he, Bind.bind, Except.bind] at h
    rw [List.foldl_cons, bind_direct η bs x he]
    exact ih _ h

private theorem checks_direct {n : Nat} (η : Env n) (cs : List Constraint) (bs : Bindings n) (out : List Bool)
    (h : cs.mapM (fun c => c.checkWith bs η.evalCheck) = .ok out) : cs.map (directCheck η bs) = out := by
  induction cs generalizing out with
  | nil => cases h; rfl
  | cons c cs ih =>
    cases he : c.checkWith bs η.evalCheck <;> cases ht : cs.mapM (fun c => c.checkWith bs η.evalCheck) <;>
      simp [List.mapM_cons, he, ht, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    subst out
    simp [check_direct η bs c he, ih _ ht]

private theorem preflight_match {n : Nat} (p : Program) (η : Env n) :
    Matched (fun (_ : List Bool) (_ : List Unit) => True) (p.evalChecks η)
      (p.checkWith (fun _ => ()) (fun _ _ => ())) := by
  let R : Matrix n → Unit → Prop := fun _ _ => True
  have hstep : ∀ (xs : Bindings n) (ys : BindingsOf Unit), Entries R xs ys → ∀ b,
      Matched (Entries R) (Binding.extend (fun e => e.evalBinding η id) xs b) (Binding.extend (fun _ => ()) ys b) := by
    intro xs ys hr b
    simp only [Binding.extend, ← lookup_some hr b.name]
    split
    · exact .error _
    split
    · exact .error _
    exact (resolved_expr hr b.body).bind (fun _ _ _ => .ok (.cons trivial hr))
  have hb : Matched (Entries R) (p.bindWith (fun e => e.evalBinding η id)) (p.bindWith (fun _ => ())) := by
    unfold Program.bindWith
    apply (fold_match hstep p.bindings Entries.nil).bind
    intro xs ys hr
    have heq : (List.lookup .hb xs).isNone = (List.lookup .hb ys).isNone := by
      simp only [← Option.not_isSome, lookup_some hr .hb]
    rw [← heq]
    split
    · exact .error _
    · exact .ok hr
  unfold Program.evalChecks Program.checkWith
  apply hb.bind
  intro xs ys hr
  have hm := map_match (u := fun _ : Bool => ()) (v := id)
    (f := fun c : Constraint => c.checkWith xs η.evalCheck) (g := fun c => c.checkWith ys (fun _ _ => ()))
    (fun c => (resolve_match hr c.body).bind (fun _ _ _ => .ok rfl)) p.constraints
  have weak {x : Except Error (List Bool)} {y : Except Error (List Unit)}
      (h : Matched (fun xs ys => xs.map (fun _ => ()) = ys.map id) x y) : Matched (fun _ _ => True) x y := by
    cases h with
    | ok _ => exact .ok trivial
    | error e => exact .error e
  exact weak hm

theorem evalChecks_preflight {n : Nat} (p : Program) (η : Env n) :
    p.evalChecks η = ((p.checkWith (fun _ => ()) (fun _ _ => ())).map fun _ =>
      let bs := p.bindings.foldl (fun bs b =>
        (b.name, b.body.evalBinding η (fun k => (bs.lookup k).getD (fun _ _ => false))) :: bs) []
      p.constraints.map (fun c => c.kind.test ((c.body.eval η (fun k =>
        (bs.lookup k).getD (fun _ _ => false))).guard η.active))) := by
  change _ = ((p.checkWith (fun _ => ()) (fun _ _ => ())).map fun _ =>
      p.constraints.map (directCheck η (p.bindings.foldl (directBind η) [])))
  have aux {x : Except Error (List Bool)} {y : Except Error (List Unit)}
      (h : Matched (fun _ _ => True) x y) : x.map (fun _ => ()) = y.map (fun _ => ()) := by cases h <;> rfl
  have hm := aux (preflight_match p η)
  cases h : p.evalChecks η <;> cases he : p.checkWith (fun _ => ()) (fun _ _ => ()) <;>
    simp [h, he, Except.map] at hm ⊢ <;> try exact hm
  unfold Program.evalChecks Program.checkWith at h
  cases hb : p.bindWith (fun e => e.evalBinding η id) with
  | error e => simp [hb, Bind.bind, Except.bind] at h
  | ok bs =>
    have hc := h
    simp only [hb, Bind.bind, Except.bind] at hc
    unfold Program.bindWith at hb
    cases hd : p.bindings.foldlM (Binding.extend (fun e => e.evalBinding η id)) [] with
    | error e => simp [hd, Bind.bind, Except.bind] at hb
    | ok bs' =>
      cases hh : (bs'.lookup .hb).isNone <;>
        simp [hd, hh, Bind.bind, Except.bind, Pure.pure, Except.pure] at hb
      subst bs'
      rw [binds_direct η _ _ _ hd]
      exact (checks_direct η _ _ _ hc).symm

end Silmaril.Cerberus.Bmc.CatSmt.Proofs
