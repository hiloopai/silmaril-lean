module

import Silmaril.Dwarf.Macros.Thms

/-! # A two-object macro history with independent compiler observations -/

namespace Silmaril.Dwarf.Macros.HistoryChecks

/-- The primary file is /t/a. Import from the supplement, then undefine A
using another string from the supplement. The local string is a decoy. -/
def mainImage (off : UInt8) : Line.Image := {
  objectId := 4, endian := .little,
  sections := fun
    | .abbrev => some ⟨#[1,0x11,0, 3,8, 0x1b,8, 0x10,0x17, 0x79,0x17, 0,0,0]⟩
    | .info => some ⟨#[21,0,0,0, 5,0,1,1, 0,0,0,0, 1,97,0,46,0, 0,0,0,0, 0,0,0,0]⟩
    | .line => some ⟨#[33,0,0,0, 5,0,1,0,25,0,0,0,
                       1,1,1,0,1,5,0,1,1,1, 1,1,8,1,46,0, 2,1,8,4,11,1,97,0,21]⟩
    | .sup => some ⟨#[5,0,0,98,0,1,42]⟩
    | .str => some ⟨#[66,32,49,0,66,0]⟩
    | .macroInfo => some ⟨#[5,0,2,0,0,0,0, 3,0,0, 10,off,0,0,0, 9,2,4,0,0,0, 4,0]⟩
    | _ => none }

def otherImage (id : UInt8) : Line.Image := {
  objectId := 8, endian := .little,
  sections := fun
    | .sup => some ⟨#[5,0,1,0,1,id]⟩
    | .macroInfo => some ⟨#[5,0,0,7,9,0,0,0,0, 5,0,0,5,1,0,0,0,0,0]⟩
    | .str => some ⟨#[65,32,49,0,65,0]⟩
    | _ => none }

def source : Line.Input := {
  path := [47,116,47,97],
  bytes := [35,100,101,102,105,110,101,32,65,32,49,10, 35,117,110,100,101,102,32,65,10] }

def inv : Line.Invocation := ⟨[47,116], [47,116], 7⟩
def script : List Directives.Action :=
  [.enter ⟨none,0⟩ 7, .define ⟨some 7,1⟩ ⟨[65], none, [49]⟩,
   .undefine ⟨some 7,2⟩ [65], .leave 7]

def run : Compilation := {
  files := {
    emitted := fun x u i => x = mainImage 0 ∧ u = ⟨4, .info, 0⟩ ∧ i = inv,
    assigned := fun n id => n = 0 ∧ id = 7,
    opened := fun id file => id = 7 ∧ file = source }
  actions := fun xs => xs = script }

def obs : Line.Inputs := {
  invocation := inv,
  assigned := fun n => if n = 0 then some 7 else none,
  opened := fun id => if id = 7 then some source else none }

theorem evidence : Line.Witnessed run.files (mainImage 0) ⟨4,.info,0⟩ obs := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_⟩ <;> simp [obs, run] <;> grind

def matchesResult (m : Except Error Context) (k : Nat) (o : Line.Inputs) : Bool :=
  match m with
  | .error _ => false
  | .ok c => decide (c.home.source.cu.header.id = ⟨4,.info,0⟩) &&
    match checkHistory c o k script with
    | .error _ => false
    | .ok s => (s.lookup [65]).isNone

def accepts (off id : UInt8) (k : Nat) (o := obs) : Bool :=
  matchesResult (openObjects (mainImage off) 0 false (some (otherImage id))) k o

theorem complete : accepts 0 42 6 = true := by decide +kernel
theorem interior : accepts 1 42 6 = false := by decide +kernel
theorem wrongPeer : accepts 0 43 6 = false := by decide +kernel
theorem exhausted : accepts 0 42 5 = false := by decide +kernel
theorem wrongFile : accepts 0 42 6 { obs with opened := fun _ => some { source with path := [98] } } =
    false := by decide +kernel

private theorem unpack (m : Except Error Context) (ok : matchesResult m 6 obs = true) :
    ∃ c s, m = .ok c ∧ c.home.source.cu.header.id = ⟨4,.info,0⟩ ∧
      checkHistory c obs 6 script = .ok s ∧ s.lookup [65] = none := by
  cases m with
  | error _ => contradiction
  | ok c =>
    simp only [matchesResult, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨id, passed⟩ := ok
    split at passed
    · contradiction
    · exact ⟨c, _, rfl, id, by assumption, Option.isNone_iff_eq_none.mp passed⟩

theorem certified : ∃ c s,
    Correct run (mainImage 0) 0 false (some (otherImage 42)) c inv .standard script s ∧
    s.lookup [65] = none := by
  obtain ⟨c, s, hc, id, hs, env⟩ := unpack (openObjects (mainImage 0) 0 false (some (otherImage 42))) complete
  have w : Line.Witnessed run.files (mainImage 0) c.home.source.cu.header.id obs := id.symm ▸ evidence
  exact ⟨c, s, checkHistory_sound (run := run) (script := script) hc w rfl hs, env⟩

/-- A path and size alone cannot distinguish this substitution. -/
def forged : Line.Inputs :=
  { obs with opened := fun _ => some { source with bytes := 33 :: source.bytes.tail } }

theorem sameSize : accepts 0 42 6 forged = true := by decide +kernel

theorem noWitness : ¬ Line.Witnessed run.files (mainImage 0) ⟨4,.info,0⟩ forged := by
  intro w
  have eq := (w.opened 7 _ rfl source).mp ⟨rfl, rfl⟩
  exact (by decide +kernel : source ≠ { source with bytes := 33 :: source.bytes.tail }) eq

def executes (xs : List Directives.Action) : Bool :=
  (Directives.check .standard 7 (xs.map (·.spell .standard)) xs).isSome

theorem lateOption : executes (script ++ [.undefine ⟨none,0⟩ [65]]) = false := by decide +kernel
theorem wrongParent :
    executes [.enter ⟨none,0⟩ 7, .enter ⟨some 8,1⟩ 9, .leave 9, .leave 7] = false := by decide +kernel
theorem wrongExit : executes [.enter ⟨none,0⟩ 7, .leave 8] = false := by decide +kernel
theorem noPrimary : executes [] = false := by decide +kernel
theorem repeatedArg :
    (Directives.Definition.mk [65] (some [[66],[66]]) []).valid = false := by decide +kernel

end Silmaril.Dwarf.Macros.HistoryChecks
