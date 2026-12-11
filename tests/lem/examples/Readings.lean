module

public import tests.lem.examples.Recovery
public import tests.lem.standard.Report
public import Silmaril.Logic.Lem.Library.Whole.Supplied
public import Silmaril.Logic.Lem.Library.Word.Installation.Bitwise
public import Silmaril.Logic.Lem.Directives.Cmm.Whole.Read
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Scoped
public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Thms
public import Silmaril.Logic.Lem.Pattern.Source.Completion.Listed
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Whole
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Read
public import Silmaril.Logic.Lem.Recursion.Nominal.Single.Read
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Nominal
public import Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Read
public import Silmaril.Logic.Lem.Indreln.Source.Separate.Standard
public import Silmaril.Logic.Lem.Indreln.Source.Chain.Nominal
public import Silmaril.Logic.Lem.Indreln.Source.Separate.Whole.Thms
public import Silmaril.Logic.Lem.Standard.Cmm.Parameters.Defs

/-! # Whole readings at the policies of the intact example closures -/

public section
namespace Silmaril.Logic.Lem.Tests.ExampleReadings
open Elaboration Reconstruction.Whole Supplement Recursion.Nominal Indreln.Source
open Lem.Standard.Denotation.Whole (PreservesDescription)
open Library.Whole (Supplied)
open Recursion.Unfold.Written (Governed)
open Recursion.Unfold.Written.Local (Selector)
open Lean (Json toJson)
variable {t : Surface.Target} {a r : Rules}

-- The HOL4 ordered symbol belongs to the supplement. Its inclusion
-- must traverse the outer example rules as well as any list supply.
section
attribute [local irreducible] Lem.Standard.Prepared.rules Library.Collections.Ordered.policy
private def addOrdered {q : Lem.Standard.Prepared t} :
    Supplied q a → Component a r q.types → Bundle (some r) q.types → Bundle (some r) q.types
  | .standard _, _, B | .unfoldr _, _, B => B
  | .ordered v arb, j, B => B.union (Library.Collections.Installation.ordered v arb j)
  | .overOrdered v arb, j, B =>
    let i := Component.right (a := Library.Lists.Unfoldr.rules .hol)
      (b := Library.Collections.Ordered.policy v arb) (D := v.types) (by rfl')
    B.union (Library.Collections.Installation.ordered v arb (i.trans j))
end

variable (p : Lem.Standard.Prepared t)

private def supplies (add : List String) :
    let c := Supplements.setup add Supplements.guarded t p
    Supplied c.prepared c.rules := by
  unfold Supplements.setup
  split
  · split <;> split
    · exact .overOrdered _ _
    · exact .ordered _ _
    · exact .unfoldr _
    · exact .standard _
  · split
    · exact .unfoldr _
    · exact .standard _

private theorem searchBack (P : Pattern.Linker.Profile) (eq : t = r.target) :
    PreservesHeaders r ((Recursion.Spine.Search.rules P t).union r eq) := by
  rintro _ _ ⟨_, d⟩ _ _ form ((no | direct) | ⟨cs, step | std⟩)
  · exact no.elim
  · exact .inl direct
  · cases step; cases form
  · exact .inr ⟨cs, std⟩

private theorem signaturesBack (path : Key) (eq : r.target = t) :
    PreservesAllocations r (r.union (Unavailable.Signatures.rules t path) eq) := by
  rintro _ _ ⟨_, d⟩ _ _ form ((direct | ⟨h, _⟩) | ⟨cs, std | no⟩)
  · exact .inl direct
  · cases h <;> simp [allocation, Numeric.Source.Whole.site, Unavailable.specPub, Unavailable.qualifiedPub] at form
  · exact .inr ⟨cs, std⟩
  · exact no.elim

private theorem signaturesDesc (path : Key) (eq : r.target = t) (h : PreservesDescription a r) :
    PreservesDescription a (r.union (Unavailable.Signatures.rules t path) eq) := by
  intro w s l x ty v atPath _ _ ok
  apply h w s l x ty v atPath
  rcases ok with (direct | ⟨_, _, _, _, bad, _⟩) | ⟨cs, std | no⟩
  · exact .inl direct
  · cases congrArg Publication.values bad
  · exact .inr ⟨cs, std⟩
  · exact no.elim

private theorem ppcBack (paths : List String) :
    let c := PPC.setup paths p
    PreservesAllocations c.prepared.rules (PPC.policies paths p) ∧
      PreservesDescription c.prepared.rules (PPC.policies paths p) := by
  let c := PPC.setup paths p
  have mode := supplies p (Supplements.extras t paths)
  have partials : PreservesHeaders c.rules (Pattern.Partial.rules c.prepared.patterns c.rules) :=
    fun _ _ _ _ _ _ => id
  have more := partials.trans (searchBack c.prepared.patterns (PPC.component paths p).rules.1)
  have desc := Library.Whole.preservesDescription mode.specs
  exact ⟨(mode.allocations.trans more.allocations).trans (signaturesBack _ rfl),
    signaturesDesc _ rfl (fun w s l x ty v path ok =>
      desc w s l x ty v path (more _ _ _ _ _ rfl ok))⟩

open Indreln.Source.Adapter (OwnsRelations) in
private theorem ppcRelations (paths : List String) : OwnsRelations (PPC.policies paths p) := by
  have guarded (t : Surface.Target) : OwnsRelations (Library.Lists.Unfoldr.rules t) := by
    dsimp only [OwnsRelations]; rintro _ _ _ _ _ _ _ _ (bad | ⟨_, no⟩)
    · cases bad.2.1
    · exact no.elim
  have ordered (q : Lem.Standard.Prepared .hol) :
      OwnsRelations (Library.Collections.Ordered.policy q Supplements.arb) := by
    refine OwnsRelations.union (l := Library.Collections.rules (Library.Collections.Ordered.supply q Supplements.arb) .hol) ?_ q.ownsRelations rfl
    dsimp only [OwnsRelations]; rintro _ _ _ _ _ _ _ _ (bad | ⟨_, no⟩)
    · cases bad with
      | op _ _ _ _ _ _ site _ _ => cases site
    · exact no.elim
  have original : OwnsRelations (PPC.setup paths p).rules := by
    unfold PPC.setup Supplements.setup
    split
    · split <;> split
      · exact (guarded _).union (ordered _) rfl
      · exact ordered _
      · exact (guarded _).union (Lem.Standard.Prepared.ownsRelations _) rfl
      · exact Lem.Standard.Prepared.ownsRelations _
    · split
      · exact (guarded _).union p.ownsRelations rfl
      · exact p.ownsRelations
  have partials : OwnsRelations (Pattern.Partial.rules (PPC.setup paths p).prepared.patterns (PPC.setup paths p).rules) :=
    original
  have search : OwnsRelations (Recursion.Spine.Search.rules (PPC.setup paths p).prepared.patterns t) := by
    dsimp only [OwnsRelations]; rintro _ _ _ _ _ _ _ _ (no | ⟨_, bad⟩)
    · exact no.elim
    · cases bad
  have types : OwnsRelations (Unavailable.Signatures.rules t ["MachineDefTypes"]) := by
    dsimp only [OwnsRelations]; rintro _ _ _ _ _ _ _ _ (bad | ⟨_, no⟩)
    · cases bad.1
    · exact no.elim
  exact (search.union partials (PPC.component paths p).rules.1).union types rfl

-- The extra search rule needs a constructor in the first cons row.
-- Other recursive installations can still use the list reader.
private def searchRows (b : Recursion.Source.Binding) : Bool :=
  match b.body.val with
  | .cases (some _) [(p, _), _] => (Recursion.Spine.Search.fields p).isSome
  | _ => false

private def searchSelector (P : Pattern.Linker.Profile) : Selector (Recursion.Spine.Search.rules P t) :=
  fun _ _ _ _ bs _ _ =>
    if h : bs.any searchRows then none else some ⟨by
      refine ⟨False.elim, ?_⟩
      intro cs step
      cases step with
      | search o _ =>
        obtain ⟨_, _, _, _, _, _, _, rows, _, fields, _⟩ := o.layout.rows
        simp [searchRows, rows, fields] at h⟩

private def ordinaryPPC (paths : List String) : Selector (PPC.policies paths p) :=
  let c := PPC.setup paths p
  have g : Governed (Pattern.Partial.rules c.prepared.patterns c.rules) :=
    (supplies p (Supplements.extras t paths)).governs
  let v : Selector (Unavailable.Signatures.rules t ["MachineDefTypes"]) :=
    fun _ _ _ _ _ _ _ => some ⟨⟨(fun h => by cases h.1), fun _ h => h.elim⟩⟩
  ((searchSelector c.prepared.patterns).union (.global g) (PPC.component paths p).rules.1).union v rfl

private theorem traversal (eq : t = r.target) :
    PreservesHeaders r ((Traversal.rules p.groups t).union r eq) := by
  rintro _ _ ⟨_, d⟩ _ _ form ((⟨⟨_, _, site, _⟩, _⟩ | direct) | ⟨cs, no | std⟩)
  · cases site; cases form
  · exact .inl direct
  · exact no.elim
  · exact .inr ⟨cs, std⟩

private theorem printers (q : Lem.Standard.Prepared .hol) :
    PreservesHeaders q.rules (Lem.Standard.Cmm.printers q) := by
  rintro _ _ ⟨_, d⟩ _ _ form ((⟨_, site, _⟩ | ⟨_, _, site, _⟩ | direct) | ⟨cs, no | no | std⟩)
  · cases site; cases form
  · cases site; cases form
  · exact .inl direct
  · exact no.elim
  · exact no.elim
  · exact .inr ⟨cs, std⟩

private theorem collectors (eq : t = r.target) :
    PreservesHeaders r ((Predicate.rules p.groups t).union ((Collect.rules p.groups t).union r eq) rfl) := by
  rintro _ _ ⟨_, d⟩ _ _ form ((⟨⟨_, _, site, _⟩, _⟩ | ⟨⟨_, _, site, _⟩, _⟩ | direct) | ⟨cs, no | no | std⟩)
  · cases site; cases form
  · cases site; cases form
  · exact .inl direct
  · exact no.elim
  · exact no.elim
  · exact .inr ⟨cs, std⟩

private theorem separate (q : Separate.Prepared t) (eq : t = r.target) :
    PreservesHeaders r ((Separate.policy t q.codec).union r eq) := by
  rintro _ _ d _ _ form ((⟨_, _, _, _, _, _, _, bad, _⟩ | direct) | ⟨cs, no | std⟩)
  · simp [bad, header] at form
  · exact .inl direct
  · exact no.elim
  · exact .inr ⟨cs, std⟩

private theorem owns (q : Separate.Prepared t) :
    Mutual.Written.Owns q.standard.groups (Separate.policy t q.codec) := by
  intro _ _ _ _ _ _ _ _
  refine ⟨?_, fun _ e => e.elim⟩
  rintro ⟨_, _, _, _, _, _, _, bad, _⟩; cases bad

private def separateSelector (q : Separate.Prepared t) : Selector (Separate.policy t q.codec) :=
  fun _ _ _ _ _ _ _ => some ⟨by
    refine ⟨?_, fun _ e => e.elim⟩
    rintro ⟨_, _, _, _, _, _, _, bad, _⟩; cases bad⟩

private def kind : Job → String
  | .definition .. => "definition"
  | .claim .. => "claim"
  | .install .. => "installation"

private def rootRow (f : Surface.File) (x : JobResult) : Json :=
  let span := x.span
  let decl := f.decls.zipIdx.find? fun (d, _) =>
    d.span.start.offset ≤ span.start.offset && span.stop.offset ≤ d.span.stop.offset
  let (keys, operands) := match x.job with
    | .definition k .. | .claim k .. => ([k], 1)
    | .install s d pub => (pub.values.map s.key, (Reconstruction.Whole.operands d.val).length)
  .mkObj [("job", toJson x.jobIndex), ("kind", toJson (kind x.job)),
    ("decl", toJson (decl.map Prod.snd)), ("line", toJson (decl.map (·.1.span.start.line))),
    ("start", toJson span.start.offset), ("stop", toJson span.stop.offset),
    ("keys", toJson keys), ("operands", toJson operands), ("matched", toJson x.accepted)]

-- Both observations use the same alignment, preceding worlds and checked build.
private def history {P : Reconstruction.Whole.Profile} {A : Alignment P} {D fs}
    (root : Surface.File) (b : DevelopmentWith r D fs) (R : ReaderAt A (some r) D) : Json :=
  let rows := R.report b rfl rfl
  let (localRows, imported) := rows.partition (·.filename == root.filename)
  let imports := imported.map fun x => Json.arr #[toJson x.fileIndex, toJson x.jobIndex,
    toJson (kind x.job), toJson x.span.start.offset, toJson x.span.stop.offset, toJson x.accepted]
  .mkObj [("phase", .str "ok"), ("order", toJson (b.order.map (·.filename))),
    ("jobs", toJson b.files.jobs.length), ("root", toJson (localRows.map (rootRow root))),
    ("imports", toJson imports), ("allMatched", toJson (rows.all (·.accepted))),
    ("certificate", toJson (R.readBuild? b rfl rfl).isSome)]

-- A dictionary-abstracted value is an installation. Consult its scoped
-- reader only at the issuing declaration. It checks the file again at
-- each expression that uses the grant.
private def classValues (i : Component p.rules r p.types) (hooks : Hooks (some r) p.types)
    (grant : Pattern.Source.Completion.Permit p.patterns r) (file : String) : Bundle (some r) p.types :=
  let localGrant := fun e => if Pattern.Source.Completion.Listed.Located e file then grant e else none
  let B := Bundle.ofInstall (Classes.Reconstruction.Whole.Scoped.install p i file hooks localGrant)
  { B with install := fun {_ _ d _} hr hd job =>
      if (d.val matches .value (.plain ..)) && d.span.start.file == file && d.span.stop.file == file then
        B.install hr hd job
      else none }

private inductive Permissions (grant : Type) where
  | ordinary
  | root (allow : grant)
  | closure (allow : grant)

private def check (root : Surface.File) (ss : Sources) (i : Component p.rules r p.types)
    (hooks : Hooks (some r) p.types) (B : Bundle (some r) p.types)
    (mode : Permissions (Pattern.Source.Completion.Permit p.patterns r) := .ordinary) : Json :=
  match linkSourcesWith r p.types hooks ss with
  | .error e => Report.failure "link" e
  | .ok s =>
    let b := s.development
    match mode with
    | .ordinary => history root b (B.readerWith p i 256 hooks)
    | .root grant =>
      let opts := B.union (classValues p i hooks grant root.filename)
      history root b (Sugar.Source.Meaning.Signed.reader p i b.files.jobs root.filename opts.install hooks grant none)
    | .closure grant =>
      let files := s.inputs.map Surface.File.filename
      let opts := B.union (classValues p i hooks grant root.filename)
      history root b (Pattern.Source.Completion.Listed.reader p i files opts.install hooks grant none)

private def headerBundle (i : Component p.rules r p.types) (hooks : Hooks (some r) p.types)
    (back : PreservesHeaders p.rules r) : Bundle (some r) p.types :=
  Library.Whole.bundleWith p i hooks back.allocations back.description

private theorem parameters (P : Pattern.Linker.Profile) (q : Rules) :
    PreservesHeaders q (Pattern.Partial.Parameter.rules P q) :=
  fun _ _ _ _ _ _ => id

-- Ordinary list definitions may precede the labeled nominal traversal.
private def traversalRows : Surface.DeclNode → Bool
  | .value (.recursive _ [⟨.function _ [_, _], none,
      ⟨_, .cases (some _) [(⟨_, .app _ [_]⟩, _), (⟨_, .app _ [_]⟩, _)]⟩⟩]) => true
  | _ => false

private theorem traversalShape {s a name d} (site : Traversal.Site t s a name d) : traversalRows d := by
  cases site; rfl

private def traversalSelector : Selector (Traversal.rules p.groups t) :=
  fun _ _ _ ts bs _ _ =>
    if h : traversalRows (.value (.recursive ts bs)) then none
    else some ⟨⟨fun ⟨x, _⟩ => (h (traversalShape x.site)).elim, fun _ bad => bad.elim⟩⟩

private theorem cmmBase (q : Lem.Standard.Prepared .hol) : Governed (Lem.Standard.Cmm.printers q) := by
  constructor
  · rintro w s l ts bs pub v (⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | std)
    · cases bad
    · cases bad
    · exact (Governed.standard q).1 w s l ts bs pub v std
  · rintro w s l ts bs pub v cs (no | no | std)
    · exact no.elim
    · exact no.elim
    · exact (Governed.standard q).2 w s l ts bs pub v cs std

private def parameterSelector (P : Pattern.Linker.Profile) (sel : Selector r) :
    Selector (Pattern.Partial.Parameter.rules P r) := sel

private def cmm (root : Surface.File) (ss : Sources) : Json :=
  match t, p with
  | .hol, q =>
    let i := (Lem.Standard.Cmm.standardPart q).trans (Pattern.Partial.Parameter.component q.patterns _ _)
    let h := (Lem.Standard.Cmm.Parameters.hol q).hooks
    let back := (printers q).trans (traversal q (r := Lem.Standard.Cmm.printers q) rfl)
    let headers := headerBundle q i h (back.trans (parameters q.patterns _))
    let common := (Bundle.ofInstall (Directives.Cmm.Whole.reader q i)).union headers
    let a := (Lem.Standard.Cmm.traversalPart q).trans (Pattern.Partial.Parameter.component q.patterns _ _)
    let sel := (traversalSelector q).union (.global (cmmBase q)) rfl
    let ordinary := Recursion.Unfold.Written.Local.bundle (parameterSelector q.patterns sel) q.types
    check q root ss i h ((common.union (Single.bundle (Single.traversal? a))).union ordinary)
      (.root (Pattern.Source.Completion.parameter (Component.refl (D := q.types) _).rules))
  | .isabelle, q =>
    let trav := Component.right (a := Traversal.rules q.groups .isabelle) (b := q.rules) rfl
    let i := trav.trans (Pattern.Partial.Parameter.component q.patterns _ q.types)
    let h := (Lem.Standard.Cmm.Parameters.isabelle q).hooks
    let common := headerBundle q i h ((traversal q (r := q.rules) rfl).trans (parameters q.patterns _))
    let a := (Component.left (a := Traversal.rules q.groups .isabelle) (b := q.rules) rfl).trans
      (Pattern.Partial.Parameter.component q.patterns _ q.types)
    let sel := (traversalSelector q).union (.global (Governed.standard q)) rfl
    let ordinary := Recursion.Unfold.Written.Local.bundle (parameterSelector q.patterns sel) q.types
    check q root ss i h ((common.union (Single.bundle (Single.traversal? a))).union ordinary)
      (.root (Pattern.Source.Completion.parameter (Component.refl (D := q.types) _).rules))
  | _, _ => Report.failure "prepare" ⟨default, "expected HOL4 or Isabelle"⟩

-- The separate-witness extension retains the original declaration order.
-- Use the mathematical supply only to type check, never to evaluate a client.
private def light (q : Separate.Prepared t) (root : Surface.File) (ss : Sources)
    (hints : Surface.Rule → Option Surface.Ty) : Json :=
  let p := q.standard
  let base := Predicate.extend p rfl (Collect.extend p rfl (Mutual.Written.adapter p))
  let level := fun _ : String => 0
  let reductions := Mapped.extend level q.supply (fun s _ => s.path == ["Caml_typedef"]) hints base
  let hooks := (Separate.extend q.codec q.supply.predicates hints reductions).hooks
  let first := Bundle.nominalComponent p (fun _ => true)
  let R := Bundle.nominalRules p (fun _ => true)
  let S := (Collect.rules p.groups t).union R rfl
  let T := (Predicate.rules p.groups t).union S rfl
  let second : Component p.rules S p.types := first.trans (Component.right (a := Collect.rules p.groups t) (b := R) rfl)
  let toPred : Component S T p.types := Component.right (a := Predicate.rules p.groups t) (b := S) rfl
  let suffix := (Bundle.mappedComponent T level p.types).trans
    (Component.right (a := Separate.policy t q.codec) (b := Bundle.mappedRules T level) rfl)
  let last := (second.trans toPred).trans suffix
  have back := ((Supplement.nominal (r := p.rules) p.groups (fun _ => true)).trans
    (collectors p (r := R) rfl)).trans (Supplement.mapped level)
  let common := headerBundle p last hooks (back.trans (separate q (r := Bundle.mappedRules T level) rfl))
  have owner := (owns q).union ((Mutual.Written.Owns.mapped level).union
    (Mutual.Written.Owns.predicate.union (Mutual.Written.Owns.collect.union (.adapter p) rfl) rfl) rfl) rfl
  let nominal := Bundle.ofInstall (InstallReader.atTypes (Mutual.Whole.Inputs.pinned? owner) p.types)
  let coll := (Component.left (a := Collect.rules p.groups t) (b := R) rfl).trans (toPred.trans suffix)
  let pred := (Component.left (a := Predicate.rules p.groups t) (b := S) rfl).trans suffix
  let single := (Single.bundle (Single.collect? coll)).union (Single.bundle (Single.predicate? pred))
  let pick := (separateSelector q).union ((Bundle.mappedSelector (t := t) level).union (.nominal p) rfl) rfl
  let ordinary := Recursion.Unfold.Written.Local.bundle pick p.types
  have own : Indreln.Source.Adapter.OwnsRelations T :=
    Indreln.Source.Adapter.OwnsRelations.predicate.union
      (Indreln.Source.Adapter.OwnsRelations.collect.union (Mutual.Written.ownsRelations.union p.ownsRelations rfl) rfl) rfl
  let relations := Bundle.ofReader (Separate.Coverage.combined own level q.codec) p.types
  let bodies := (nominal.union single).union ordinary
  check p root ss last hooks ((common.union bodies).union relations)

private def ppcParts (paths : List String) :
    let c := PPC.setup paths p
    Component (Pattern.Partial.rules c.prepared.patterns c.rules) (PPC.policies paths p) c.prepared.types ×
    Component (Recursion.Spine.Search.rules c.prepared.patterns t) (PPC.policies paths p) c.prepared.types :=
  let c := PPC.setup paths p
  let left := Recursion.Spine.Search.rules c.prepared.patterns t
  let right := Pattern.Partial.rules c.prepared.patterns c.rules
  have eq : left.target = right.target := (PPC.component paths p).rules.1
  let last := Component.left (a := left.union right eq) (b := Unavailable.Signatures.rules t ["MachineDefTypes"])
    (D := c.prepared.types) rfl
  ⟨(Component.right eq).trans last, (Component.left eq).trans last⟩

-- Grant a point on match failure only. Parameter and function-pattern
-- completions are different rules and are absent from the PPC policy.
private def ppcPermit (paths : List String) :
    Pattern.Source.Completion.Permit (PPC.setup paths p).prepared.patterns (PPC.policies paths p) :=
  fun
    | .cases (some _) _ => some ⟨(PPC.setup paths p).rules, (ppcParts p paths).1.rules⟩
    | _ => none

def audit (target : Surface.Target) (ss : Sources) (fields : List (String × Surface.Ty)) : Json :=
  match parseSources ss with
  | .error e => Report.failure "parse" e
  | .ok [] => Report.failure "parse" ⟨default, "missing root"⟩
  | .ok files@(root :: _) =>
    let paths := ss.map Prod.fst
    let profile := Supplements.profile target paths
    if root.filename == "examples/ocaml_light/caml_typedef.lem" then
      let hints := fun (rule : Surface.Rule) => fields.lookup rule.name.val
      match Separate.prepare target files ["Caml_typedef"] hints profile with
      | .error e => Report.failure "prepare" e
      | .ok q => light q root ss hints
    else
      match Lem.Standard.prepare target files (profile := profile) with
      | .error e => Report.failure "prepare" e
      | .ok q =>
        if root.filename == "examples/cpp/cmm.lem" then cmm q root ss else
        let c := PPC.setup paths q
        let i := PPC.incl paths q
        let h := (PPC.full paths q).hooks
        have back := ppcBack q paths
        let parts := ppcParts q paths
        let j := (Pattern.Partial.component c.prepared.patterns c.rules c.prepared.types).trans parts.1
        let base := Library.Whole.bundleWith c.prepared i h back.1 back.2
        let collections := addOrdered (supplies q (Supplements.extras target paths)) j base
        let reserved := Bundle.ofInstall (Library.Word.Installation.Bitwise.unavailable c.prepared i)
        let types := Bundle.ofInstall (Unavailable.Signatures.Whole.install (r := PPC.policies paths q)
          (D := c.prepared.types) ["MachineDefTypes"])
        let common := (reserved.union types).union collections
        let relations := Bundle.ofReader (Coverage.Inputs.reader (ppcRelations q paths)) c.prepared.types
        let ordinary := Recursion.Unfold.Written.Local.bundle (ordinaryPPC q paths) c.prepared.types
        let search := Recursion.Spine.Search.Written.bundle c.prepared i parts.2.rules h
        let grant := ppcPermit q paths
        let B := (common.union relations).union (ordinary.union search)
        let utils := "examples/ppcmem-model/machineDefUtils.lem"
        let withImports := if root.filename != utils && paths.contains utils then
          B.union (classValues c.prepared i h grant utils) else B
        check c.prepared root ss i h withImports (.closure grant)

end Silmaril.Logic.Lem.Tests.ExampleReadings
