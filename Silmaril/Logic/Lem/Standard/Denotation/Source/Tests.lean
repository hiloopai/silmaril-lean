module

import all Silmaril.Logic.Lem.Standard.Denotation.Source.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
meta import Silmaril.Logic.Lem.Standard.Denotation.Source.Thms
meta import Lean.Util.CollectAxioms

/-! # Linked class calls, catalogue wrappers and two countermodels -/

namespace Silmaril.Logic.Lem.Standard.Denotation.Source.Tests
open Core Elaboration CrossTarget.Scheduled Reconstruction.Expression Indreln.Binders
open scoped Shallow
set_option maxRecDepth 60000

/-- Wildcards bind nothing. Combine this reading with the shared
profile for selected dictionaries, including lexical leaves. -/
private inductive Wild (ps : List String) : Forms ps where
  | wildcard {ls Γ a b} (s : Surface.Span) (rhs : Surface.Expr) :
      Wild ps ⟨ls, Γ, .lambda [⟨s, .wild⟩] rhs, .arr a b⟩ (fun _ : Fin 1 => ⟨ls, Γ, rhs.val, b⟩)

variable {w : World} {ns : Namespace} {ps : List String}

private def meaning : Meaning w (Wild ps) := fun M _ =>
  letI := M.types
  fun op cs => match op with
  | .wildcard .. => fun ρ _ => cs 0 ρ

private def lift {n l} (Γ : Ctx n l) (a : Ty n) : Ren Γ (Γ.push a) := fun i => ⟨i.succ, rfl⟩

private def code : Handler (Wild ps) (Reconstruction.Expression.Site.Code w.frag)
  | _, _, _, .wildcard (Γ := Γ) (a := a) (b := b) .., cs =>
    let t := rename (lift Γ a) (cs 0)
    let body := Term.app (.app (.app ((Data.cond b).map w.data) (.bool true)) t) t
    .letIn (.lam body) (.var 0)

private theorem realizes (M : Interpretation w.frag) (h : HasData w M) (δ : TyEnv ps.length) :
    letI := M.types
    Realizes (X := Wild ps) M.terms δ code (fun _ _ => True) (meaning M δ) := by
  let _ := M.types
  rintro root n qs op cs _
  cases op with
  | @wildcard ls Γ a b s rhs =>
    funext ρ x
    let v := (rename (lift Γ a) (cs 0)).eval M.terms δ (ρ.push x)
    change ((Data.cond b).map w.data).eval M.terms δ (ρ.push x) true v v = (cs 0).eval M.terms δ ρ
    rw [Term.eval_map, show M.terms.reduct w.data = Data.model from h, Data.eval_cond, ite_eq_left rfl]
    exact eval_rename M.terms δ _ _ _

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

private def propose (go : Recur w ns ps) : Read.Proposer w code (X := Wild ps) (fun _ _ => True)
  | ⟨ls, Γ, .lambda [⟨s, .wild⟩] rhs, .arr a b⟩, t => do
    let .ok ⟨y, body⟩ := go ls Γ rhs (some b) | none
    if h : y = b then
      let child : Term w.frag Γ b := h ▸ body.term
      let tag := Wild.wildcard (ps := ps) (ls := ls) (Γ := Γ) (a := a) (b := b) s rhs
      let some eq := Read.same? w (code tag (fun _ => child)) t | none
      return ⟨1, _, tag, fun _ => child, eq.down, trivial⟩
    else none
  | _, _ => none

private def witness? (isa : Bool) :=
  let site := (via isa).site
  let ns := site.scope.visible
  let o := original isa
  let g := (d isa).hooks.runGroup site.before site.rules site.types
  let wildcard := propose (synthUsing site.before g ns o.source.params o.fuel)
  readMixed? o _ _ (wildcard.sum (Calls.proposer o.source)).step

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
  .mixed (original isa).source (tree isa) _
    (withCalls (original isa).source meaning)
    (mixed_saved (original isa) (tree isa) (witness isa).2.2)

attribute [local irreducible] via original witness label read

private theorem conditions (isa : Bool) (N : Interpretation (d isa).world.frag) (data : HasData _ N)
    (lists : (N.reduct (d isa).world.lists).terms = @Lists.model N.types) :
    (clause isa).laws N :=
  mixed_laws meaning (tree isa) (witness isa).2.1 N data lists
    (fun δ => realizes _ ((data_iff (via isa).site.through N).mpr data) δ)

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

private def numFiles := lem_files% ["num.lem" => "val natAdd : nat -> nat -> nat"]
private def num (isa : Bool) := numFiles.standard (target isa) (by cases isa <;> decide +kernel)
private abbrev numbers (isa : Bool) := CrossTarget.Spine.standard (num isa)
attribute [local irreducible] num

private abbrev key : Key := ["Num", "natAdd"]
private abbrev op : Library.Adapter.Symbol := .scalar (.arithmetic .nat .add)
private def site (isa : Bool) := (sites (numbers isa).development.files).attach.head (by cases isa <;> decide +kernel)
private def getSpec (isa : Bool) :=
  (Library.Adapter.checkSpec (site isa).1.scope.visible (site isa).1.scope.path 512 (site isa).1.decl).toOption.get
    (by cases isa <;> lem_rfl)
private def exportOp (isa : Bool) := (Classes.Link.qualified? (numbers isa).world key ⟨op.scheme, []⟩).get
  (by cases isa <;> lem_rfl)

-- Prove exact syntax directly. The executable comparator crosses a
-- carrier transport that does not reduce in the kernel.
private theorem storedAdd (isa : Bool) :
    Stored (numbers isa).world key (s := op.scheme)
      (op.body.map ((libraryImports (num isa).prepared).comp (numbers isa).development.files.extension.hom)) := by
  let a := ((numbers isa).world.bodyAt key).get (by cases isa <;> lem_rfl)
  exact ⟨a, (Option.some_get _).symm, by cases isa <;> lem_rfl⟩

private def add (isa : Bool) : Catalogue (numbers isa) key where
  site := (site isa).1
  job := (site isa).2
  published := by cases isa <;> decide +kernel
  op := op
  spec := by
    have h : (getSpec isa).val = op := by cases isa <;> lem_rfl
    exact h ▸ (getSpec isa).2
  key := rfl
  incoming := libraryImports (num isa).prepared
  sym := (exportOp isa).val
  found := (exportOp isa).2
  saved := storedAdd isa

private def found (isa : Bool) := (catalogue? (numbers isa) (libraryImports (num isa).prepared) key).isSome
#guard found true && found false

private theorem basis (isa : Bool) :
    (add isa).basis (Development.runtime (numbers isa).world) (num isa).prepared.types := by
  unfold Catalogue.basis
  erw [Development.runtime_reduct]
  exact library_basis _

-- No other incoming operation needs to be standard.
private theorem addition (isa : Bool) (P : Development.InstallPolicy) C
    (N : (Development.linked (numbers isa).development P C).Model) :
    HEq (N.val.terms _ (add isa).sym) (fun _ : TyEnv 0 => Nat.add) ↔
      HEq ((N.val.reduct (numbers isa).development.files.extension.hom).terms _
        (libraryImports (num isa).prepared _ (catalogueSlot op))) (fun _ : TyEnv 0 => Nat.add) :=
  (add isa).holds_iff P C N

private theorem actualAddition (isa : Bool) :
    HEq ((Development.runtime (numbers isa).world).terms _ (add isa).sym) (fun _ : TyEnv 0 => Nat.add) := by
  let b := (numbers isa).development
  let C := Development.fixed (World.start (numbers isa).policy (numbers isa).types)
  let N : (Development.linked b Development.pinned C).Model :=
    ⟨Development.runtime b.world, (Development.runtime_admitted b.files.extension C).mpr
      ⟨rfl, fun _ h => h.elim⟩⟩
  exact (addition isa Development.pinned C N).mpr ((add isa).basis_law _ (basis isa))

private abbrev startNum (isa : Bool) := World.start (numbers isa).policy (numbers isa).types

-- Change only the unnamed addition primitive. Keep every carrier.
private noncomputable def subtract (isa : Bool) : Interpretation (startNum isa).frag :=
  letI := (startNum isa).types
  letI := Classical.propDecidable
  let slot := libraryImports (num isa).prepared _ (catalogueSlot op)
  let sub : (δ : TyEnv op.scheme.arity) → Val δ op.scheme.body := fun _ => Nat.sub
  ⟨_, fun s c => if h : s = op.scheme ∧ HEq c slot then h.1.symm ▸ sub else (startNum isa).runtime s c⟩

private noncomputable def choices (isa : Bool) : Development.Contract (startNum isa).frag :=
  ⟨{Development.runtime (startNum isa), subtract isa}, ∅⟩

private theorem mismatch (isa : Bool) :
    ∃ N : (Development.linked (numbers isa).development Development.pinned (choices isa)).Model,
      ¬ (Clause.catalogue (add isa)).holds N.val := by
  let e := (numbers isa).development.files.extension
  have defs : Development.installs e = false := by cases isa <;> lem_rfl
  obtain ⟨N, eq⟩ := (Development.no_install_bijective Development.pinned e (choices isa) defs).2
    ⟨subtract isa, .inr rfl, fun _ h => h.elim⟩
  have same : N.val.reduct e.hom = subtract isa := by
    rw [← Development.inclusion_hom Development.pinned e (choices isa)]
    exact congrArg Subtype.val eq
  refine ⟨N, fun h => ?_⟩
  have bad := (addition isa Development.pinned (choices isa) N).mp h
  rw [same] at bad
  have atSlot : (subtract isa).terms _ (libraryImports (num isa).prepared _ (catalogueSlot op)) =
      (fun _ : TyEnv 0 => Nat.sub) := by
    unfold subtract
    dsimp only
    exact dite_eq_left ⟨rfl, HEq.rfl⟩
  rw [atSlot] at bad
  have impossible := congrArg (fun f : TyEnv 0 → Nat → Nat → Nat => f Fin.elim0 2 1) (eq_of_heq bad)
  cases impossible

private theorem targetMismatch (cover : c.ModelExpansive) (isa : Bool) :
    let e := (numbers isa).development.files.extension
    ∃ X : B.Mod (c.sig (numbers isa).world.frag),
      E.Solves e X ∧ permitted Development.pinned e (choices isa) ((c.mod _ X).reduct (includeImports e)) ∧
      ¬ (Clause.catalogue (add isa)).holds (c.mod _ X) := by
  let e := (numbers isa).development.files.extension
  obtain ⟨N, h⟩ := mismatch isa
  obtain ⟨X, hx⟩ := cover _ N.val
  change c.mod _ X = N.val at hx
  obtain ⟨equations, permit⟩ := (E.admitted_iff Development.pinned e (choices isa) X).mp (hx.symm ▸ N.property)
  exact ⟨X, equations, permit, hx.symm ▸ h⟩

run_elab do
  for name in [``ordinary_tree, ``direct_clause, ``mixed_tree, ``projection?, ``readMixed?, ``mixed_saved,
      ``Clause.admitted, ``mixed_apply, ``mixed_equation_iff, ``admitted_iff, ``complete_iff,
      ``mixed_laws, ``unique_expansion_iff, ``source_expansion_iff, ``mixed, ``missing, ``direct, ``internal, ``qualified, ``pure, ``positive, ``inhabited,
      ``inputs, ``earlier, ``violates, ``rejects, ``catalogue?, ``library_basis, ``Catalogue.basis_law,
      ``Catalogue.holds_iff, ``basis, ``addition, ``actualAddition, ``mismatch, ``targetMismatch] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Standard.Denotation.Source.Tests
