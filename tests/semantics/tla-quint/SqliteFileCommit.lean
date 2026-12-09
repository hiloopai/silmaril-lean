module

import all Silmaril.Logic.Temporal.TLA.Elaborator.Defs
import all Silmaril.Logic.Temporal.TLA.Defs
import Silmaril.Logic.Temporal.TLA.Elaborator.Thms
import Silmaril.Logic.Temporal.TLA.Kernel.Thms
import Silmaril.Logic.Temporal.TLA.Encoding.Thms
import Silmaril.Logic.Temporal.TLA.Import.Defs
import Silmaril.Formats.Sqlite.Commit.Thms
import Lean.Data.Json
import Lean.Util.CollectAxioms
meta import Lean.Data.Json
meta import Silmaril.Formats.Sqlite.Commit.Defs
meta import Silmaril.Logic.Temporal.TLA.Import.Defs
meta import Silmaril.ProofFormats.TLA.SurfaceSExp.Defs

/-! # The SQLite per-file rollback commit, through Quint and TLA+

`SqliteFileCommit.qnt` restates `Silmaril.Formats.Sqlite.Commit.FileStep` for
one file (`ι := Unit`, every file participating). The pinned Quint exporter
produced `SqliteFileCommit.tla`. This regression compares the imported
`q_init` and `q_step` with the repository's own `FState.init` and `FileStep`:

* the parser output of the exact export bytes equals `tree` (compiled `#guard`;
  the parser is `partial`, so the kernel cannot run it), and the kernel
  elaborates `tree`;
* `enc` maps all 18 values of `FState Unit` injectively onto the states whose
  integer coordinates lie in `0..2`; the kernel decides the imported initial
  set and raw step on that whole domain with `Kernel.Bounded`;
* `init_iff` and `step_iff` are the resulting relation equalities, and
  `step_represented` shows `q_step` never leaves the represented states, so
  `reachable_iff` and `reachable_atomic` carry `file_atomic` to every state
  reachable under the imported formulas;
* `SqliteEarlyWrite.tla` drops the hot-journal guard of `writeDb`; it is
  accepted by the same pipeline, differs from `FileStep` and reaches a state
  that recovers `torn`.

The claims stop at this abstract crash model. -/

open Silmaril.Logic.Temporal.TLA
open Silmaril.ProofFormats.TLA
open Silmaril.Formats.Sqlite.Commit
open Surface (Expr ModuleUnit)

namespace SqliteFileCommitImport

/-! ## The exported modules -/

private def profile : Import.Profile :=
  .quintApalache0624 [("done", .bool), ("db", .int), ("journal", .int)]
private def source : String := include_str "SqliteFileCommit.tla"
private def earlySource : String := include_str "SqliteEarlyWrite.tla"

private def ref (name : String) : Expr := .ref (.operator (.ident name)) [] []
private def bin (op : String) (left right : Expr) : Expr := .infix (.symbol op) left right
private def defn (name : String) (body : Expr) : ModuleUnit :=
  .definition (.operator .ordinary (.ident name []) body)
private def nat (n : Nat) : Expr := .literal (.natural n)
private def conj : List Expr → Expr
  | [] => ref "TRUE"
  | e :: es => es.foldl (bin "/\\") e
private def assign (name : String) (value : Expr) : Expr :=
  bin ":=" (.postfix .prime (ref name)) value
private def isNat (name : String) (n : Nat) : Expr := bin "=" (ref name) (nat n)

/-- The surface tree of the export. `early` omits `journal = 1` from `writeDb`. -/
private def treeOf (name : String) (early : Bool) : Surface.Module :=
  let notDone := Expr.prefix .negation (ref "done")
  let hot := if early then [] else [isNat "journal" 1]
  ⟨name, ["Integers", "Sequences", "FiniteSets", "TLC", "Apalache", "Variants"],
    [.variables ["done"], .variables ["db"], .variables ["journal"],
      defn "init" (conj [bin "=" (ref "done") (ref "FALSE"), isNat "db" 0, isNat "journal" 0]),
      defn "openJournal" (conj [notDone, isNat "journal" 0, assign "done" (ref "done"),
        assign "db" (ref "db"), assign "journal" (nat 1)]),
      defn "writeDb" (.rigidQuant .exists (.bounded [⟨.names ["image"], .setEnum [nat 1, nat 2]⟩])
        (conj ([notDone] ++ hot ++ [assign "done" (ref "done"), assign "db" (ref "image"),
          assign "journal" (ref "journal")]))),
      defn "commit" (conj [notDone, isNat "journal" 1, isNat "db" 2, assign "done" (ref "TRUE"),
        assign "db" (ref "db"), assign "journal" (nat 0)]),
      defn "step" (bin "\\/" (bin "\\/" (ref "openJournal") (ref "writeDb")) (ref "commit")),
      defn "q_init" (ref "init"), defn "q_step" (ref "step")]⟩

private def tree : Surface.Module := treeOf "SqliteFileCommit" false
private def earlyTree : Surface.Module := treeOf "SqliteEarlyWrite" true

-- Match the entire parser result of each export to the tree the kernel elaborates.
#guard match Surface.Parser.parseModule source with
  | .ok parsed => SurfaceSExp.encodeModuleText parsed == SurfaceSExp.encodeModuleText tree
  | .error _ => false

#guard match Surface.Parser.parseModule earlySource with
  | .ok parsed => SurfaceSExp.encodeModuleText parsed == SurfaceSExp.encodeModuleText earlyTree
  | .error _ => false

private def ρ := profile.signature.noRigid
private abbrev TState := Kernel.State profile.signature.scope
private abbrev Init := Kernel.StatePredicate profile.signature.scope
private abbrev Step := Kernel.StepPredicate profile.signature.scope

private def checked := Elaborator.elaborate profile.libraries profile.signature tree
private def earlyChecked := Elaborator.elaborate profile.libraries profile.signature earlyTree

private def init : Init := (checked >>= (·.statePredicate "q_init")).toOption.get (by decide)
private def step : Step := (checked >>= (·.stepPredicate "q_step")).toOption.get (by decide)
private def earlyInit : Init :=
  (earlyChecked >>= (·.statePredicate "q_init")).toOption.get (by decide)
private def earlyStep : Step :=
  (earlyChecked >>= (·.stepPredicate "q_step")).toOption.get (by decide)

/-! ## What the imported formulas say

These hold by definitional unfolding of the elaborated predicates. Each
disjunct of `q_step` keeps the side conditions of one `FileStep` constructor
and constrains every primed variable. -/

private def doneOf (σ : TState) : Bool := σ .bool ⟨"done", rfl⟩
private def dbOf (σ : TState) : Int := σ .int ⟨"db", rfl⟩
private def journalOf (σ : TState) : Int := σ .int ⟨"journal", rfl⟩

private theorem init_holds (σ : TState) :
    init.toStatePred.eval ρ σ ↔ (doneOf σ = false ∧ dbOf σ = 0) ∧ journalOf σ = 0 :=
  Iff.rfl

private theorem step_holds (σ τ : TState) : step.toAction ρ σ τ ↔
    -- openJournal
    (((((¬doneOf σ = true ∧ journalOf σ = 0) ∧ doneOf τ = doneOf σ) ∧ dbOf τ = dbOf σ) ∧
        journalOf τ = 1) ∨
      -- writeDb, image ∈ {torn, new}
      (∃ v ∈ ([1, 2] : List Int), (((¬doneOf σ = true ∧ journalOf σ = 1) ∧
        doneOf τ = doneOf σ) ∧ dbOf τ = v) ∧ journalOf τ = journalOf σ)) ∨
    -- commit
    (((((¬doneOf σ = true ∧ journalOf σ = 1) ∧ dbOf σ = 2) ∧ doneOf τ = true) ∧
      dbOf τ = dbOf σ) ∧ journalOf τ = 0) :=
  Iff.rfl

private theorem earlyInit_holds (σ : TState) :
    earlyInit.toStatePred.eval ρ σ ↔ (doneOf σ = false ∧ dbOf σ = 0) ∧ journalOf σ = 0 :=
  Iff.rfl

/-- The negative control's `writeDb` has no journal guard. -/
private theorem earlyStep_holds (σ τ : TState) : earlyStep.toAction ρ σ τ ↔
    (((((¬doneOf σ = true ∧ journalOf σ = 0) ∧ doneOf τ = doneOf σ) ∧ dbOf τ = dbOf σ) ∧
        journalOf τ = 1) ∨
      (∃ v ∈ ([1, 2] : List Int), ((¬doneOf σ = true ∧
        doneOf τ = doneOf σ) ∧ dbOf τ = v) ∧ journalOf τ = journalOf σ)) ∨
    (((((¬doneOf σ = true ∧ journalOf σ = 1) ∧ dbOf σ = 2) ∧ doneOf τ = true) ∧
      dbOf τ = dbOf σ) ∧ journalOf τ = 0) :=
  Iff.rfl

/-- A state has exactly the three declared coordinates. -/
private theorem state_ext {σ τ : TState} (h₁ : doneOf σ = doneOf τ) (h₂ : dbOf σ = dbOf τ)
    (h₃ : journalOf σ = journalOf τ) : σ = τ := by
  funext a ⟨name, hname⟩
  have key := hname
  simp only [profile, Import.Profile.quintApalache0624, List.lookup] at key
  cases a <;> cases e₀ : name == "done" <;> cases e₁ : name == "db" <;>
    cases e₂ : name == "journal" <;> simp only [e₀, e₁, e₂] at key <;>
    first
    | exact absurd key (by decide)
    | (obtain rfl := beq_iff_eq.mp e₀; exact h₁)
    | (obtain rfl := beq_iff_eq.mp e₁; exact h₂)
    | (obtain rfl := beq_iff_eq.mp e₂; exact h₃)

/-! ## The encoding of `FState Unit` -/

/-- `FState Unit` as its three coordinates. -/
private abbrev Code := Bool × Image × Journal
private def all : Unit → Bool := fun _ => true

private def ofCode : Code → FState Unit
  | (done, db, journal) => { done := fun _ => done, db := fun _ => db, journal := fun _ => journal }
private def toCode (s : FState Unit) : Code := (s.done (), s.db (), s.journal ())

private theorem ofCode_toCode (s : FState Unit) : ofCode (toCode s) = s := rfl

private def codes : List Code :=
  [false, true].flatMap fun done => [Image.old, .torn, .new].flatMap fun db =>
    [Journal.absent, .hot, .linked].map fun journal => (done, db, journal)

private theorem mem_codes (c : Code) : c ∈ codes := by
  obtain ⟨done, db, journal⟩ := c
  cases done <;> cases db <;> cases journal <;> decide

private theorem codes_length : codes.length = 18 ∧ codes.Nodup := by decide

private def imageCode : Image → Int | .old => 0 | .torn => 1 | .new => 2
private def journalCode : Journal → Int | .absent => 0 | .hot => 1 | .linked => 2
private def imageOf (n : Int) : Image := if n = 0 then .old else if n = 1 then .torn else .new
private def journalOfCode (n : Int) : Journal :=
  if n = 0 then .absent else if n = 1 then .hot else .linked

/-- `done ↦ done ()`, `db ↦ 0/1/2` for `old/torn/new`, `journal ↦ 0/1/2` for
`absent/hot/linked`. -/
private def enc (s : FState Unit) : TState
  | .bool, _ => s.done ()
  | .int, name => if name.val = "db" then imageCode (s.db ()) else journalCode (s.journal ())

private def decode (σ : TState) : FState Unit :=
  ofCode (doneOf σ, imageOf (dbOf σ), journalOfCode (journalOf σ))

/-- The states that `enc` covers: every integer coordinate in `0..2`. -/
private def Represented (σ : TState) : Prop :=
  0 ≤ dbOf σ ∧ dbOf σ ≤ 2 ∧ 0 ≤ journalOf σ ∧ journalOf σ ≤ 2

private theorem enc_coords (s : FState Unit) : doneOf (enc s) = s.done () ∧
    dbOf (enc s) = imageCode (s.db ()) ∧ journalOf (enc s) = journalCode (s.journal ()) :=
  ⟨rfl, by simp [dbOf, enc], by simp [journalOf, enc]⟩

private theorem decode_enc (s : FState Unit) : decode (enc s) = s := by
  rw [← ofCode_toCode s]
  generalize toCode s = c
  obtain ⟨done, db, journal⟩ := c
  cases db <;> cases journal <;> rfl

private theorem enc_injective {s t : FState Unit} (h : enc s = enc t) : s = t := by
  rw [← decode_enc s, h, decode_enc]

private theorem imageCode_imageOf {n : Int} (h₀ : 0 ≤ n) (h₂ : n ≤ 2) :
    imageCode (imageOf n) = n := by
  unfold imageOf; split_ifs <;> simp [imageCode] <;> omega

private theorem journalCode_journalOfCode {n : Int} (h₀ : 0 ≤ n) (h₂ : n ≤ 2) :
    journalCode (journalOfCode n) = n := by
  unfold journalOfCode; split_ifs <;> simp [journalCode] <;> omega

private theorem represented_iff (σ : TState) : Represented σ ↔ ∃ s, enc s = σ := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨decode σ, state_ext rfl ?_ ?_⟩
    · rw [(enc_coords _).2.1]; exact imageCode_imageOf h₁ h₂
    · rw [(enc_coords _).2.2]; exact journalCode_journalOfCode h₃ h₄
  · rintro ⟨s, rfl⟩
    obtain ⟨-, h₂, h₃⟩ := enc_coords s
    rw [Represented, h₂, h₃]
    cases s.db () <;> cases s.journal () <;> decide

/-! ## Exhaustive kernel comparison on the represented domain -/

private def domain : Kernel.Bounded profile.signature.scope Code := ⟨codes, fun c => enc (ofCode c)⟩

/-- The `FileStep` relation on codes. `fileStepB_iff` proves it is the
inductive relation itself, constructor by constructor. -/
private def fileStepB : Code → Code → Bool
  | (done, db, journal), (done', db', journal') =>
    !done && (
      (journal == .absent && done' == done && db' == db && journal' == .hot) ||
      (journal == .hot && db' != .old && done' == done && journal' == journal) ||
      (journal == .hot && db == .new && done' == true && db' == db && journal' == .absent))

private theorem fileStepB_iff (s t : FState Unit) :
    FileStep all s t ↔ fileStepB (toCode s) (toCode t) = true := by
  constructor
  · intro h
    cases h with
    | openJournal i hp hd hj => simp_all [toCode, fileStepB, upd]
    | writeDb i img hp hd hj himg => simp_all [toCode, fileStepB, upd]
    | commit i hp hd hj hdb => simp_all [toCode, fileStepB, upd]
  · intro h
    rw [← ofCode_toCode s, ← ofCode_toCode t]
    generalize toCode s = c, toCode t = d at h
    obtain ⟨done, db, journal⟩ := c
    obtain ⟨done', db', journal'⟩ := d
    simp only [fileStepB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
      bne_iff_ne, ne_eq] at h
    obtain ⟨rfl, (⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, hne⟩, rfl⟩, rfl⟩) |
      ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩⟩ := h
    · exact FileStep.openJournal _ () rfl rfl rfl
    · exact FileStep.writeDb _ () _ rfl rfl rfl hne
    · exact FileStep.commit _ () rfl rfl rfl rfl

private def fileTransitions : List (Code × Code) :=
  codes.flatMap fun c => (codes.filter (fileStepB c)).map (c, ·)

private theorem mem_fileTransitions (c d : Code) : (c, d) ∈ fileTransitions ↔ fileStepB c d = true := by
  simp [fileTransitions, mem_codes]

/-- Kernel evaluation of the imported initial predicate on all 18 states. -/
private theorem initials_eq : domain.initials ρ init = [toCode FState.init] := by decide +kernel

/-- Kernel evaluation of the imported raw step on all 324 ordered pairs. -/
private theorem transitions_eq : domain.transitions ρ step = fileTransitions := by decide +kernel

private theorem fileTransitions_length : fileTransitions.length = 10 := by decide +kernel

/-! ## Agreement through the checked-table API

`Kernel.Agreement.of_tables` turns the two kernel-decided table equations
into agreement of the imported predicates with `FState.init` and `FileStep`
on encoded states. Closure is proved separately, from the integer ranges. -/

/-- `FileReachable` is the generic reachability of `FState.init` and `FileStep`. -/
private theorem fileReachable_iff (s : FState Unit) :
    FileReachable all s ↔ Reachable (· = FState.init) (FileStep all) s := by
  constructor
  · intro h
    induction h with
    | init => exact .init rfl
    | step _ hst ih => exact ih.step hst
  · intro h
    induction h with
    | init h => exact h ▸ .init
    | step _ hst ih => exact ih.step hst

theorem agreement : Kernel.Agreement ρ init step enc (· = FState.init) (FileStep all) :=
  .of_tables domain toCode (fun s => mem_codes (toCode s)) (fun _ => rfl) initials_eq transitions_eq
    (fun s => by
      rw [List.mem_singleton]
      exact ⟨fun h => h ▸ rfl, fun h => by rw [← ofCode_toCode s, h]; rfl⟩)
    (fun s t => by rw [mem_fileTransitions, fileStepB_iff])

theorem init_iff (s : FState Unit) : s = FState.init ↔ init.toStatePred.eval ρ (enc s) :=
  agreement.init_iff s

theorem step_iff (s t : FState Unit) : FileStep all s t ↔ step.toAction ρ (enc s) (enc t) :=
  agreement.step_iff s t

/-- The raw relations contain exactly two self-loops, both `writeDb` rewriting
the current image under a hot journal. Neither adds stuttering elsewhere. -/
theorem stutter_iff (s : FState Unit) :
    step.toAction ρ (enc s) (enc s) ↔ toCode s ∈ [(false, .torn, .hot), (false, .new, .hot)] := by
  rw [← step_iff, fileStepB_iff]
  generalize toCode s = c
  obtain ⟨done, db, journal⟩ := c
  cases done <;> cases db <;> cases journal <;> decide

/-- `q_init` and `q_step` stay inside the represented states. -/
theorem init_represented {σ : TState} (h : init.toStatePred.eval ρ σ) : Represented σ := by
  rw [init_holds] at h
  obtain ⟨⟨-, h₂⟩, h₃⟩ := h
  simp [Represented, h₂, h₃]

theorem step_represented {σ τ : TState} (hσ : Represented σ) (h : step.toAction ρ σ τ) :
    Represented τ := by
  obtain ⟨_, _, _, _⟩ := hσ
  rw [step_holds] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  unfold Represented
  rcases h with (h | ⟨v, hv, h⟩) | h <;> omega

theorem closed : Kernel.Closed ρ init step enc :=
  ⟨fun _ h => (represented_iff _).1 (init_represented h),
    fun s _ h => (represented_iff _).1 (step_represented ((represented_iff _).2 ⟨s, rfl⟩) h)⟩

/-- Reachability under imported `q_init` and `q_step`, on arbitrary
valuations of the three variables. -/
abbrev Reach (initial : Init) (next : Step) : TState → Prop :=
  Reachable (initial.toStatePred.eval ρ) (next.toAction ρ)

theorem reachable_iff (σ : TState) : Reach init step σ ↔ ∃ s, FileReachable all s ∧ enc s = σ := by
  simp only [Reach, agreement.reachable_iff closed, fileReachable_iff]

/-- `file_atomic`, carried to every state reachable under the imported formulas. -/
theorem reachable_atomic {σ : TState} (h : Reach init step σ) :
    ∃ s, enc s = σ ∧ (s.recover () = .old ∨ s.recover () = .new) :=
  agreement.invariant closed (fun s hs => file_atomic ((fileReachable_iff s).2 hs) ()) h

/-! ## Stuttering under the full observation

`<<done, db, journal>>` determines the kernel state and `enc` is injective, so
the bracket agrees with `FileStep` plus whole-state stuttering, and it reaches
the same states. -/

/-- `[q_step]_<<done, db, journal>>`: the full-state bracket adds every diagonal pair. -/
private def observe : Kernel.StateExpr profile.signature.scope (Bool × Int × Int) :=
  fun _ σ => (doneOf σ, dbOf σ, journalOf σ)

private theorem observe_full ⦃σ τ : TState⦄ (h : observe ρ σ = observe ρ τ) : σ = τ := by
  simp only [observe, Prod.mk.injEq] at h
  exact state_ext h.1 h.2.1 h.2.2

theorem bracket_iff (s t : FState Unit) :
    (step.bracket observe).toAction ρ (enc s) (enc t) ↔ FileStep all s t ∨ s = t :=
  ((agreement.bracket (fun _ _ => enc_injective) observe observe_full).step_iff s t).symm

theorem bracket_reachable_iff (σ : TState) :
    Reach init (step.bracket observe) σ ↔ ∃ s, FileReachable all s ∧ enc s = σ := by
  simp only [Reach, (agreement.bracket (fun _ _ => enc_injective) observe observe_full).reachable_iff
    (closed.bracket observe observe_full), reachable_stutter, fileReachable_iff]

private theorem bracket_count : (domain.transitions ρ (step.bracket observe)).length = 26 := by
  decide +kernel

/-! ## Behaviors under the full observation and a partial one

Under `<<done, db, journal>>` the imported `Init /\ [][q_step]_vars` has
exactly the encodings of `FileStep` behaviors with whole-state stuttering
(`Agreement.sat_iff_full`, from `agreement`, `closed` and injectivity).

Under the partial observation `done`, the observation-change relation still
agrees with the reference view `s.done ()`, and `closed` still holds for the
raw step. Bracket closure fails: a step that keeps `done` may set `db` to an
integer that encodes no image, and the resulting kernel behavior satisfies the
imported formula without being the encoding of any reference behavior. -/

/-- `Init /\ [][q_step]_<<done, db, journal>>` over kernel behaviors. -/
theorem behaviors_iff (σ : Behavior TState) :
    (Formula.conj (.state (init.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observe ρ))).Sat σ ↔
      ∃ τ : Behavior (FState Unit), τ.map enc = σ ∧
        (Formula.conj (.state (· = FState.init)) (.alwaysBracket (FileStep all) id)).Sat τ :=
  agreement.sat_iff_full closed (fun _ _ => enc_injective) observe_full σ

/-- Only `done` is observed. -/
private def observeDone : Kernel.StateExpr profile.signature.scope Bool := fun _ σ => doneOf σ

theorem done_agreement :
    Kernel.ObservationAgreement ρ observeDone enc fun s : FState Unit => s.done () :=
  ⟨fun _ _ => Iff.rfl⟩

/-- `done = FALSE`, `db = 7`, `journal = 0`: no `FState Unit` encodes it. -/
private def stray : TState
  | .bool, _ => false
  | .int, name => if name.val = "db" then (7 : Int) else (0 : Int)

private theorem stray_unencoded : ¬∃ s, enc s = stray := fun h => by
  obtain ⟨-, h₂, -, -⟩ := (represented_iff stray).2 h
  exact absurd h₂ (by simp [dbOf, stray])

/-- Start at the encoded initial state, then keep `done` and move to `stray`. -/
private def leak : Behavior TState
  | 0 => enc FState.init
  | _ + 1 => stray

theorem leak_sat : (Formula.conj (.state (init.toStatePred.eval ρ))
    (.alwaysBracket (step.toAction ρ) (observeDone ρ))).Sat leak := by
  refine ⟨(init_iff _).1 rfl, fun j _ => Or.inr ?_⟩
  cases j <;> rfl

theorem leak_not_encoded : ¬∃ τ : Behavior (FState Unit), τ.map enc = leak :=
  fun ⟨τ, h⟩ => stray_unencoded ⟨τ 1, congrFun h 1⟩

/-- Closure of the raw step (`closed`) does not give bracket closure for the
partial observation. -/
theorem done_not_bracketClosed : ¬Kernel.BracketClosed ρ init step observeDone enc :=
  fun h => stray_unencoded ((h.encoded leak_sat 1))

/-- With every other hypothesis of `Agreement.sat_iff` available, the
behavior correspondence fails for the partial observation. -/
theorem done_not_behaviors : ¬∀ σ : Behavior TState,
    (Formula.conj (.state (init.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observeDone ρ))).Sat σ ↔
      ∃ τ : Behavior (FState Unit), τ.map enc = σ ∧
        (Formula.conj (.state (· = FState.init))
          (.alwaysBracket (FileStep all) fun s => s.done ())).Sat τ := fun h => by
  obtain ⟨τ, hτ, -⟩ := (h leak).1 leak_sat
  exact leak_not_encoded ⟨τ, hτ⟩

/-! ## Negative controls: a wrong encoding and a durable write before the journal -/

/-- Swap the codes of `old` and `new`. -/
private def encSwap (s : FState Unit) : TState :=
  enc (ofCode (s.done (), (match s.db () with | .old => .new | .new => .old | .torn => .torn),
    s.journal ()))

/-- The imported formulas do not agree with `FileStep` under the swapped encoding. -/
theorem swap_not_agreement :
    ¬Kernel.Agreement ρ init step encSwap (· = FState.init) (FileStep all) := fun h => by
  have h₀ := (init_iff _).2 ((h.init_iff FState.init).1 rfl)
  exact absurd (congrArg toCode h₀) (by decide)

private def earlyTorn : FState Unit := ofCode (false, .torn, .absent)

theorem early_differs : earlyInit.toStatePred.eval ρ (enc FState.init) ∧
    earlyStep.toAction ρ (enc FState.init) (enc earlyTorn) ∧ ¬FileStep all FState.init earlyTorn := by
  refine ⟨(earlyInit_holds _).2 ?_, (earlyStep_holds _ _).2 ?_, ?_⟩
  · simp only [(enc_coords _).1, (enc_coords _).2.1, (enc_coords _).2.2]
    decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    refine Or.inl (Or.inr ⟨1, Or.inl rfl, ?_⟩)
    simp only [(enc_coords _).1, (enc_coords _).2.1, (enc_coords _).2.2]
    decide
  · rw [fileStepB_iff]; decide

/-- The early-write export does not agree with `FileStep`, under the same encoding. -/
theorem early_not_agreement :
    ¬Kernel.Agreement ρ earlyInit earlyStep enc (· = FState.init) (FileStep all) := fun h =>
  early_differs.2.2 ((h.step_iff _ _).2 early_differs.2.1)

theorem early_torn : Reach earlyInit earlyStep (enc earlyTorn) ∧ earlyTorn.recover () = .torn :=
  ⟨.step (.init early_differs.1) early_differs.2.1, rfl⟩

/-- The transported atomicity invariant fails for the control. -/
theorem early_not_atomic : ¬∀ σ, Reach earlyInit earlyStep σ →
    ∃ s, enc s = σ ∧ (s.recover () = .old ∨ s.recover () = .new) := fun h => by
  obtain ⟨s, hs, hrec⟩ := h _ early_torn.1
  rw [enc_injective hs, early_torn.2] at hrec
  exact absurd hrec (by decide)

private theorem early_transitions : (domain.transitions ρ earlyStep).length = 22 := by decide +kernel

/-! ## The importer on the export bytes and the tool oracle -/

private def encodeCode : Code → Lean.Json
  | (done, db, journal) => .arr #[.bool done, .num (imageCode db), .num (journalCode journal)]

-- The importer on the exact bytes agrees with the kernel-checked lists.
#guard match Import.importModule profile source with
  | .ok imported => domain.initials ρ imported.initial == [toCode FState.init] &&
      domain.transitions ρ imported.step == fileTransitions
  | .error _ => false

-- `SqliteFileCommit.json`, which `check-sqlite.cjs` compares with TLC, encodes these lists.
#guard (Lean.Json.parse (include_str "SqliteFileCommit.json")).toOption == some (Lean.Json.mkObj [
  ("variables", Lean.toJson ["done", "db", "journal"]),
  ("states", .arr (codes.map encodeCode).toArray),
  ("initial", .arr #[encodeCode (toCode FState.init)]),
  ("transitions", .arr (fileTransitions.map fun (c, d) => .arr #[encodeCode c, encodeCode d]).toArray)])

end SqliteFileCommitImport

-- Transitive axiom audit of the kernel results.
open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``SqliteFileCommitImport.init_iff, ``SqliteFileCommitImport.step_iff,
      ``SqliteFileCommitImport.agreement, ``SqliteFileCommitImport.closed,
      ``SqliteFileCommitImport.stutter_iff, ``SqliteFileCommitImport.bracket_iff,
      ``SqliteFileCommitImport.bracket_reachable_iff, ``SqliteFileCommitImport.behaviors_iff,
      ``SqliteFileCommitImport.done_agreement, ``SqliteFileCommitImport.leak_sat,
      ``SqliteFileCommitImport.leak_not_encoded, ``SqliteFileCommitImport.done_not_bracketClosed,
      ``SqliteFileCommitImport.done_not_behaviors,
      ``SqliteFileCommitImport.init_represented, ``SqliteFileCommitImport.step_represented,
      ``SqliteFileCommitImport.reachable_iff, ``SqliteFileCommitImport.reachable_atomic,
      ``SqliteFileCommitImport.swap_not_agreement, ``SqliteFileCommitImport.early_differs,
      ``SqliteFileCommitImport.early_not_agreement, ``SqliteFileCommitImport.early_torn,
      ``SqliteFileCommitImport.early_not_atomic] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"
