module

import all Silmaril.Logic.Lem.Standard.Denotation.Source.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
meta import Silmaril.Logic.Lem.Standard.Denotation.Source.Thms
meta import Lean.Util.CollectAxioms

/-! # Independent meaning of a mixed pattern calling a qualified definition -/

namespace Silmaril.Logic.Lem.Standard.Denotation.Source.Tests
open Core Elaboration CrossTarget.Scheduled Reconstruction.Expression Indreln.Binders
open scoped Shallow
set_option maxRecDepth 60000

/-- Two source forms. A wildcard binds nothing. A qualified reference
consumes a lexical dictionary in the single-constraint example. -/
private inductive Op (w : World) (ns : Namespace) (ps : List String) : Forms ps where
  | wildcard {ls Γ a b} (s : Surface.Span) (rhs : Surface.Expr) :
      Op w ns ps ⟨ls, Γ, .lambda [⟨s, .wild⟩] rhs, .arr a b⟩ (fun _ : Fin 1 => ⟨ls, Γ, rhs.val, b⟩)
  | given {ls Γ k} (p : Surface.Path) (q : Classes.Qualified) (σ : Fin q.plain.arity → Ty ps.length)
      (c : w.frag.Const q.lower) (locals : Ren (q.domains σ) Γ) :
      ns.Resolves (components p) k → w.lookup k = some ⟨q.lower, c⟩ →
      Op w ns ps ⟨ls, Γ, .ident p, q.plain.body.subst σ⟩ Fin.elim0

variable {w : World} {ns : Namespace} {ps : List String}

private def meaning : Meaning w (Op w ns ps) := fun M δ =>
  letI := M.types
  fun op cs => match op with
  | .wildcard .. => fun ρ _ => cs 0 ρ
  | .given _ q σ c locals .. => fun ρ => q.invoke M.terms δ c σ (locals.pull ρ)

private def lift {n l} (Γ : Ctx n l) (a : Ty n) : Ren Γ (Γ.push a) := fun i => ⟨i.succ, rfl⟩

private def code : Handler (Op w ns ps) (Reconstruction.Expression.Site.Code w.frag)
  | _, _, _, .wildcard (Γ := Γ) (a := a) (b := b) .., cs =>
    let t := rename (lift Γ a) (cs 0)
    let body := Term.app (.app (.app ((Data.cond b).map w.data) (.bool true)) t) t
    .letIn (.lam body) (.var 0)
  | _, _, _, .given _ q σ c locals .., _ => q.apply c σ (fun i => locals.var i)

private theorem realizes (M : Interpretation w.frag) (h : HasData w M) (δ : TyEnv ps.length) :
    letI := M.types
    Realizes (X := Op w ns ps) M.terms δ code (fun _ _ => True) (meaning M δ) := by
  let _ := M.types
  rintro root n qs op cs _
  cases op with
  | @wildcard ls Γ a b s rhs =>
    funext ρ x
    let v := (rename (lift Γ a) (cs 0)).eval M.terms δ (ρ.push x)
    change ((Data.cond b).map w.data).eval M.terms δ (ρ.push x) true v v = (cs 0).eval M.terms δ ρ
    rw [Term.eval_map, show M.terms.reduct w.data = Data.model from h, Data.eval_cond, ite_eq_left rfl]
    exact eval_rename M.terms δ _ _ _
  | given p q σ c locals _ _ =>
    funext ρ
    change (q.apply c σ (fun i => locals.var i)).eval M.terms δ ρ = q.invoke M.terms δ c σ (locals.pull ρ)
    rw [Classes.Qualified.eval_invoke]
    congr 1
    funext i
    exact eval_rename M.terms δ (.var i) locals ρ

private def files := lem_files% [
  "item.lem" => "class (Label 'a) val label : 'a -> bool end
val answer : forall 'a. Label 'a => 'a -> bool
let answer x = label x
val via : forall 'a. Label 'a => bool -> 'a -> bool
let via _ = answer"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def d (isa : Bool) := CrossTarget.Spine.standard (files.standard (target isa) (by cases isa <;> decide +kernel))

attribute [local irreducible] d

private def via (isa : Bool) := (origin? (d isa) ["Item", "via"]).get (by cases isa <;> lem_rfl)
private def original (isa : Bool) := (via isa).check.toOption.get (by cases isa <;> lem_rfl)
private theorem mixed (isa : Bool) : (original isa).body.mixed = true := by cases isa <;> lem_rfl

private def ref? (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (q : Classes.Qualified) (p : Surface.Path) (b : Ty ps.length) :
    Option (Op w ns ps ⟨ls, Γ, .ident p, b⟩ Fin.elim0) := do
  let .ok ⟨k, resolve⟩ := ns.resolve p.root.span (components p) | none
  let some ⟨c, hc⟩ := Classes.Link.qualified? w k q | none
  if hn : q.plain.arity = ps.length then
    let σ := fun i => Ty.param (Fin.cast hn i)
    if h : q.plain.body.subst σ = b then
      let args : Option (Ren (q.domains σ) Γ) := Classes.collect fun i => do
        let j ← ls.finIdxOf? (Classes.Adapter.dictionaryName (q.needs.get i))
        if h : Γ j = q.domains σ i then some ⟨j, h⟩ else none
      let some slots := args | none
      return h ▸ .given p q σ c slots resolve hc
    else none
  else none

private def step (q : Classes.Qualified) : Read.Step w ns (X := Op w ns ps) code (fun _ _ => True)
  | _, ls, Γ, .lambda [⟨s, .wild⟩] ⟨sp, .ident p⟩, .arr a b, t => do
    let tag ← ref? w ns ps ls Γ q p b
    let u : Tree w.lookup ns ps (Op w ns ps) ls Γ (.lambda [⟨s, .wild⟩] ⟨sp, .ident p⟩) (.arr a b) :=
      .form (.wildcard (a := a) s ⟨sp, .ident p⟩) (fun _ => .form tag (fun i => i.elim0))
    let some eq := Read.same? w (u.emit code) t | none
    return ⟨u, eq.down, trivial, fun _ => ⟨trivial, fun i => i.elim0⟩⟩
  | _, _, _, _, _, _ => none

private def witness? (isa : Bool) := do
  let a := via isa
  let some q := a.site.prior.context.qualified.lookup ["Item", "answer"] | none
  readMixed? (original isa) code (fun _ _ => True) (step q)

-- Declining the extension leaves this syntax unverified.
private theorem missing (isa : Bool) :
    (readMixed? (original isa) (X := ordinary _) noForms (fun _ _ => True)
      (fun _ => Read.decline _ _ _ _)).isSome = false := by cases isa <;> lem_rfl

private def witness (isa : Bool) := (witness? isa).get (by cases isa <;> lem_rfl)
private abbrev tree (isa : Bool) := (witness isa).val

private def label (isa : Bool) := (projection? (d isa) ["Item", "label"]).get (by cases isa <;> lem_rfl)
private def answer (isa : Bool) := (origin? (d isa) ["Item", "answer"]).get (by cases isa <;> lem_rfl)
private def read (isa : Bool) := (answer isa).check.toOption.get (by cases isa <;> lem_rfl)
private theorem direct (isa : Bool) : (read isa).body.mixed = false := by cases isa <;> lem_rfl

private def clause (isa : Bool) : Clause (d isa) ["Item", "via"] :=
  .mixed (original isa).source (tree isa) code meaning (mixed_saved (original isa) (tree isa) (witness isa).2.2)

attribute [local irreducible] via original witness label read

private theorem conditions (isa : Bool) (N : Interpretation (d isa).world.frag) (data : HasData _ N)
    (lists : (N.reduct (d isa).world.lists).terms = @Lists.model N.types) :
    (clause isa).laws N := by
  let a := via isa
  let e := a.site.through
  have dat := (data_iff e N).mpr data
  have eq := (Development.inclusion Development.pinned e (Development.fixed _)).lists
  rw [Development.inclusion_hom] at eq
  rw [← eq] at lists
  exact ⟨dat, lists, fun δ => ⟨_, (witness isa).2.1, realizes _ dat δ⟩⟩

open Development.Target VerifiedTargets
universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
  (E : EquationCompiler c)

private theorem keys (isa : Bool) :
    (E.equations (d isa).development.files.extension).map Prod.fst =
      [["Item", "label"], ["Item", "answer"], ["Item", "via"]] := by
  cases isa <;> lem_rfl

-- All three keys are covered, so the right-hand side contains only
-- the primitive obligations and the three source equations.
private def Result (isa : Bool) : Prop :=
  let b := (d isa).development
  let e := b.files.extension
  ∃ src : RHS (read isa).source false, ∀ (P : Development.InstallPolicy) C (N : B.Mod (c.sig b.world.frag)),
    let M : Interpretation b.world.frag := c.mod _ N
    HasData b.world M → (M.reduct b.world.lists).terms = @Lists.model M.types →
      (M ∈ (Development.linked b P C).contract.admitted ↔
        permitted P e C (M.reduct (includeImports e)) ∧
        (Clause.method (label isa)).holds M ∧ src.Agrees M ∧ (clause isa).holds M)

include E in
private theorem result (isa : Bool) : Result (c := c) isa := by
  obtain ⟨r, src, law⟩ := direct_clause (read isa) (direct isa)
  refine ⟨src, ?_⟩
  intro P C N M data lists
  let rows : List (Σ k, Clause (d isa) k) := [⟨_, .method (label isa)⟩, ⟨_, r⟩, ⟨_, clause isa⟩]
  have cover : (E.equations (d isa).development.files.extension).map Prod.fst ⊆ rows.map Sigma.fst := by
    rw [keys]
    exact List.Subset.refl _
  have ok : ∀ row ∈ rows, row.2.laws M := by
    simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨data, (law M).1.mpr data, conditions isa M data lists⟩
  have h := complete_iff E (d isa) P C rows cover N ok
  simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  exact h.trans (and_congr_right fun _ => and_congr_right fun _ => and_congr (law M).2 Iff.rfl)

private theorem internal (isa : Bool) : Result (c := ToHOL.lower) isa := result hol isa

private theorem qualified (V : HOL4.FromLem.Family.Supply) : Result (c := HOL4.FromLem.Family.lower V) false :=
  result (hol4 V) false

private theorem pure : Result (c := ToIsabelle.comorphism) true := result isabelle true

-- A candidate can agree on the complete input vocabulary and the
-- earlier definitions, yet inspect an argument that the source ignores.
private abbrev answerTy : Ty 1 := .arr (.param 0) .bool
private abbrev viaTy : Scheme := ⟨1, .arr (.prod answerTy .bool) (.arr .bool answerTy)⟩

private def wrong {T : TypeModel} : @Model T (single viaTy)
  | _, .fresh, _ => fun dictionary bit x => if (show Bool from bit) then !(dictionary.1 x) else dictionary.1 x

private theorem shape (isa : Bool) :
    (d isa).world.frag = (via isa).site.before.frag.sum (single viaTy) := by cases isa <;> lem_rfl

private def bad (isa : Bool) : Interpretation (d isa).world.frag :=
  (shape isa).symm ▸ Development.join (Development.runtime (via isa).site.before) wrong

private theorem inputs (isa : Bool) :
    (bad isa).reduct (includeImports (d isa).development.files.extension) =
      (Development.runtime (d isa).world).reduct (includeImports (d isa).development.files.extension) := by
  cases isa <;> lem_rfl

private theorem earlier (isa : Bool) :
    (bad isa).reduct (via isa).site.through.hom = Development.runtime (via isa).site.before := by
  cases isa <;> lem_rfl

private theorem bad_laws (isa : Bool) : (clause isa).laws (bad isa) := by
  apply conditions
  · unfold HasData
    cases isa <;> lem_rfl
  · cases isa <;> lem_rfl

private theorem violates (isa : Bool) : ¬ (clause isa).holds (bad isa) := by
  intro h
  let _ := (bad isa).types
  let q := (via isa).q
  let δ : TyEnv q.plain.arity := fun _ => ⟨Bool, false⟩
  let ds : Env δ (q.domains Ty.param) := fun i => ((q.domains Ty.param i).denote δ).point
  have eq := h δ ds
  have ty : Val δ q.plain.body = (Bool → Bool → Bool) := by cases isa <;> lem_rfl
  have test := congrArg (fun y => cast ty y true false) eq
  have conflict {x y : Bool} (e : x = y) (h : x = true) (k : y = false) : False :=
    Bool.false_ne_true (k.symm.trans (e.symm.trans h))
  exact conflict test (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl)

private theorem rejects (isa : Bool) (P : Development.InstallPolicy) C :
    bad isa ∉ (Development.linked (d isa).development P C).contract.admitted :=
  fun h => violates isa ((clause isa).admitted P C ⟨_, h⟩ (bad_laws isa))

private abbrev initial (isa : Bool) := World.start (d isa).policy (d isa).types

private theorem onlyDefs (isa : Bool) : Development.installs (d isa).development.files.extension = false := by
  cases isa <;> lem_rfl

-- Every admitted input preserving the two basis fragments has a
-- unique admitted expansion which reads the wildcard as specified.
private theorem positive (isa : Bool) (P : Development.InstallPolicy) (C : Development.Contract (initial isa).frag)
    (M : (Development.Signature.mk (initial isa) C).Model)
    (data : HasData _ M.val) (lists : (M.val.reduct (initial isa).lists).terms = @Lists.model M.val.types) :
    ∃! N : (Development.linked (d isa).development P C).Model,
      N.val.reduct (d isa).development.files.extension.hom = M.val ∧ (clause isa).holds N.val := by
  let e := (d isa).development.files.extension
  let f := Development.inclusion P e C
  obtain ⟨inj, surj⟩ := Development.no_install_bijective P e C (onlyDefs isa)
  obtain ⟨N, eq⟩ := surj M
  have read (Y : (Development.linked (d isa).development P C).Model) :
      (f.reduct Y).val = Y.val.reduct e.hom :=
    congrArg (fun h => Y.val.reduct h) (Development.inclusion_hom P e C)
  have same : N.val.reduct e.hom = M.val := (read N).symm.trans (congrArg Subtype.val eq)
  have dlaw := (data_iff e N.val).mp (same.symm ▸ data)
  have incl := f.lists
  rw [show f.hom = e.hom from Development.inclusion_hom P e C] at incl
  have ll : (N.val.reduct (d isa).world.lists).terms = @Lists.model N.val.types := by
    rw [← incl]
    erw [← same] at lists
    exact lists
  refine ⟨N, ⟨same, (clause isa).admitted P C N (conditions isa _ dlaw ll)⟩, ?_⟩
  exact fun Y h => inj ((Subtype.ext ((read Y).trans h.1)).trans eq.symm)

private theorem inhabited (isa : Bool) : (clause isa).holds (Development.runtime (d isa).world) := by
  let b := (d isa).development
  let C := Development.fixed (initial isa)
  let N : (Development.linked b Development.pinned C).Model :=
    ⟨Development.runtime b.world, (Development.runtime_admitted b.files.extension C).mpr
      ⟨rfl, fun _ h => h.elim⟩⟩
  apply (clause isa).admitted Development.pinned C N
  apply conditions
  · unfold HasData
    cases isa <;> lem_rfl
  · cases isa <;> lem_rfl

run_elab do
  for name in [``ordinary_tree, ``direct_clause, ``mixed_tree, ``projection?, ``openArgs?_abstract, ``readMixed?, ``mixed_saved,
      ``Clause.admitted, ``mixed_apply, ``mixed_equation_iff, ``admitted_iff, ``complete_iff,
      ``source_expansion_iff, ``mixed, ``missing, ``direct, ``internal, ``qualified, ``pure, ``positive, ``inhabited,
      ``inputs, ``earlier, ``violates, ``rejects] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Standard.Denotation.Source.Tests
