module

public import tests.lem.positive.Relations
public import Silmaril.Logic.Lem.Library.Whole.Supplied
public import Silmaril.Logic.Lem.Pattern.Source.Completion.Listed
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Clients
public import Lean.Data.Json
public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Checked
public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Read
public import Silmaril.Logic.Lem.Recursion.Clauses.Written.Read
public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written.Read

/-! # Reading the original test file independently of its imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Tests.Positive
open Elaboration Reconstruction.Whole Reconstruction.Whole.Supplement
open Recursion.Examples

variable {t : Surface.Target} {r : Rules} (h : t = r.target)

theorem clauses : PreservesHeaders r ((Recursion.Clauses.rules t).union r h) := by
  rintro w s ⟨l, d⟩ pub v form ((no | direct) | ⟨cs, step | std⟩)
  · exact no.elim
  · exact .inl direct
  · cases step.1 <;> contradiction
  · exact .inr ⟨cs, std⟩

theorem binary (g : Datatype.Adapter.Prepared) :
    PreservesHeaders r ((Recursion.Nominal.Binary.rules g t).union r h) := by
  rintro w s ⟨l, d⟩ pub v form ((bin | direct) | ⟨cs, no | std⟩)
  · cases bin with
    | mk _ _ _ x _ _ _ _ _ _ _ =>
      rcases x with ⟨_, _, e, _⟩
      cases e
      contradiction
  · exact .inl direct
  · exact no.elim
  · exact .inr ⟨cs, std⟩

theorem out10 (p : Lem.Standard.Prepared t) : PreservesHeaders p.rules (Out10.rules p) := by
  rintro _ s d _ _ form ((witness | no | direct) | ⟨cs, no | step | std⟩)
  · obtain ⟨_, e, _⟩ := witness
    have req := e.site
    unfold Out10.request at req
    split at req <;> simp_all [header]
  · exact no.elim
  · exact .inl direct
  · exact no.elim
  · obtain ⟨x, _⟩ := step
    obtain ⟨_, eq, _⟩ := x.site
    simp [eq, header] at form
  · exact .inr ⟨cs, std⟩

open Tests.Supplements (setup)
open Lem.Standard.Denotation.Whole (PreservesDescription)
open Lean (Json toJson)

variable (p : Lem.Standard.Prepared t)

structure Authority (r : Rules) : Prop where
  back : PreservesAllocations p.rules r
  desc : PreservesDescription p.rules r

theorem Authority.extend {p : Lem.Standard.Prepared t} {a b}
    (proof : Authority p a) (lift : PreservesHeaders a b) : Authority p b :=
  ⟨proof.back.trans lift.allocations, proof.desc.trans lift.description⟩

theorem Authority.standard : Authority p p.rules := ⟨.refl _, .refl _⟩

/-- Identify the existing supply dispatch. The witness carries the
chosen operation on HOL4 and gives independent inversion proofs. -/
def supply (add u t p) :
    let c := setup add u t p
    Library.Whole.Supplied c.prepared c.rules := by
  unfold setup
  split
  · split <;> split
    · exact .overOrdered _ _
    · exact .ordered _ _
    · exact .unfoldr _
    · exact .standard _
  · split
    · exact .unfoldr _
    · exact .standard _

theorem policy (add u t p) :
    let c := setup add u t p
    Authority c.prepared c.rules :=
  let a := supply add u t p
  ⟨a.allocations, Library.Whole.preservesDescription a.specs⟩

/-- Installation permissions for the extra test syntax do not apply
to imported jobs. Keep the component's exact contract and law. -/
def inFile {D} (root : String) (B : Bundle (some r) D) : Bundle (some r) D :=
  { B with install := fun {_ _ d _} hr hd i =>
    if d.span.start.file == root then B.install hr hd i else none }

theorem inFile_outside {D w s d pub} (root : String) (B : Bundle (some r) D)
    (hr : w.rules = some r) (hd : w.types = D) (i : CheckedInstallation w s d pub)
    (away : d.span.start.file ≠ root) : (inFile root B).install hr hd i = none := by
  simp [inFile, away]

/-- The additional reader, when present, must justify its installation
in the same containing policy and carriers. -/
def bundle (inc : Component p.rules r p.types) (proof : Authority p r) (hooks : Hooks (some r) p.types)
    (extra : Option (Bundle (some r) p.types)) : Bundle (some r) p.types :=
  let B := Library.Whole.bundleWith p inc hooks proof.back proof.desc
  match extra with
  | none => B
  | some more => B.union more

/-- Optional expression readings can use only operands located in the
issuing test. The ordinary reader and all imports retain their rules. -/
def reader (root : String) (inc : Component p.rules r p.types) (proof : Authority p r)
    (hooks : Hooks (some r) p.types) (extra : Option (Bundle (some r) p.types))
    (allow : Pattern.Source.Completion.Permit p.patterns r) (miss : Option (Pattern.Source.Completion.Point p r)) :=
  let B := bundle p inc proof hooks extra
  Pattern.Source.Completion.Listed.reader p inc [root] B.install hooks allow miss

open Pattern.Source.Completion in
/-- Recursive installations have a separate operand reader. Give it
only the parameter permission, with the same location check. -/
def clausePermit (root : String) {base} (h : (Pattern.Partial.Parameter.rules p.patterns base).Included r) :
    Permit p.patterns r :=
  fun e => if Listed.Located e root then parameter h e else none

open Pattern.Source.Completion in
theorem clausePermit_iff (root : String) {base} (h : (Pattern.Partial.Parameter.rules p.patterns base).Included r)
    (e : Surface.ExprNode) :
    (clausePermit p root h e).isSome ↔ Listed.Located e root ∧ (parameter h e).isSome := by
  by_cases ok : Listed.Located e root
  · rw [clausePermit, ite_eq_left ok, and_iff_right ok]
  · simp [clausePermit, ok]

def partialReader :=
  let inc := Out10.standard p
  let normal := Authority.standard p
  let hooks := (Out10.adapter p).hooks
  (bundle p inc (normal.extend (out10 p)) hooks (some (Out10.Written.withOrdinary p))).readerWith p inc 256 hooks

def exception (x : JobResult) : Json :=
  let kind := match x.job with
    | .definition .. => "definition"
    | .install .. => "install"
    | .claim .. => "claim"
  .mkObj [("index", toJson x.jobIndex), ("kind", toJson kind),
    ("line", toJson x.span.start.line), ("column", toJson x.span.start.column)]

variable {P : Profile} {A : Alignment P} {D : Core.TypeModel}

structure Root where
  complete : Bool
  matched : Nat
  declines : List JobResult

/-- Request the readings for the actual root code independently of
its dependencies. On a decline, visit every job for diagnostics. -/
def rootReport (R : ReaderAt A (some r) D) {w js v}
    (c : Code w js v) (hr : w.rules = some r) (hd : w.types = D) (idx : Nat) (file : String) : Root :=
  let complete := (R.readings? c hr hd).isSome
  let missing := if complete then [] else (R.reportCode c hr hd idx file).filter (!·.accepted)
  ⟨complete, js.length - missing.length, missing⟩

/-- Success of this test does not depend on reading any other file.
Each issued job has a source tree matched at its own preceding world. -/
theorem rootReady (R : ReaderAt A (some r) D) {w js v}
    (c : Code w js v) (hr : w.rules = some r) (hd : w.types = D) (idx : Nat) (file : String)
    (ok : (rootReport R c hr hd idx file).complete) : Reconstruction.Whole.Ready A (Reconstruction.eraseCode c) :=
  fun i =>
    let x := Row.Reading.matched (row (Reconstruction.eraseCode c) i) ((R.readings? c hr hd).get ok i)
    ⟨x.val, x.property⟩

/-- Check each import in its own original prefix. A failed file
decision never short-circuits the check of a later file. -/
def sites (root : String) (R : ReaderAt A (some r) D)
    {w v reg out fs} (chain : Files t reg w fs out v) (hr : w.rules = some r) (hd : w.types = D)
    (idx := 0) : Option Root × List (String × Bool) :=
  match chain with
  | .nil .. => (none, [])
  | .cons (f := f) a tail =>
    let rest := sites root R tail (a.code.extension.rules_eq.trans hr) (a.code.extension.types_eq.trans hd) (idx+1)
    if f.filename == root then (some (rootReport R a.code hr hd idx root), rest.2)
    else (rest.1, (f.filename, (R.code? a.code hr hd).isSome) :: rest.2)

/-- The file summary for a successful traversal. Only `inspect` tests
whether the history admits this summary. -/
def completeView (root : String) {w v reg out fs} :
    Files t reg w fs out v → Option Root × List (String × Bool)
  | .nil .. => (none, [])
  | .cons (f := f) a tail =>
    let rest := completeView root tail
    if f.filename == root then (some ⟨true, a.jobs.length, []⟩, rest.2)
    else (rest.1, (f.filename, true) :: rest.2)

private theorem completeView_eq (root : String) (R : ReaderAt A (some r) D) {w v reg out fs}
    (chain : Files t reg w fs out v) (hr : w.rules = some r) (hd : w.types = D) (idx : Nat)
    (ok : (R.readFiles? chain hr hd).isSome) : completeView root chain = sites root R chain hr hd idx := by
  induction chain generalizing idx with
  | nil => rfl
  | cons a tail ih =>
    have compact := (R.readFiles_isSome (.cons a tail) hr hd).symm.trans ok
    cases x : R.code? a.code hr hd with
    | none => simp [ReaderAt.files?, x] at compact
    | some v =>
      cases y : R.readings? a.code hr hd with
      | none => simp [ReaderAt.readFiles?, y] at ok; cases ok
      | some z =>
        let hr' := a.code.extension.rules_eq.trans hr
        let hd' := a.code.extension.types_eq.trans hd
        have rest : (R.readFiles? tail hr' hd').isSome := by
          cases h : R.readFiles? tail hr' hd' with
          | none => simp [ReaderAt.readFiles?, y, h] at ok; cases ok
          | some _ => rfl
        simp [completeView, sites, rootReport, ih hr' hd' (idx+1) rest, x, y]

/-- Request a data-retaining certificate on the original build. If it
declines, inspect each file independently, including the root. -/
def inspect {fs} (root : String) (R : ReaderAt A (some r) D) (b : DevelopmentWith r D fs) :=
  let ok := (R.readBuild? b rfl rfl).isSome
  (ok, if ok then completeView root b.files else sites root R b.files rfl rfl)

theorem inspect_eq {fs} (root : String) (R : ReaderAt A (some r) D) (b : DevelopmentWith r D fs) :
    inspect root R b = ((R.readBuild? b rfl rfl).isSome, sites root R b.files rfl rfl) := by
  simp only [inspect]
  split
  · rename_i h
    have ok : (R.readFiles? b.files rfl rfl).isSome := by simpa [ReaderAt.readBuild?] using h
    rw [completeView_eq root R b.files rfl rfl 0 ok]
  · rfl

def report {fs} (root : String) (R : ReaderAt A (some r) D) (b : DevelopmentWith r D fs) : Json :=
  let (ok, files) := inspect root R b
  match files with
  | (none, _) => .mkObj []
  | (some jobs, deps) => .mkObj [("typed", .mkObj [
      ("rootRead", toJson jobs.complete), ("rootMatched", toJson jobs.matched),
      ("exceptions", toJson (jobs.declines.map exception)), ("imports", toJson deps),
      ("certificate", toJson ok), ("truth", .null)])]

end Silmaril.Logic.Lem.Tests.Positive
