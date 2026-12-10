module

public import Silmaril.Calculi.Forsp.Thms
public import Silmaril.Calculi.ForspSyntax.Examples
import Silmaril.Proofs.Calculi.ForspSyntax.Eval
import Silmaril.Proofs.Calculi.ForspSyntax.Forth
import Silmaril.Proofs.Calculi.ForspSyntax.Lowering
import Silmaril.Proofs.Calculi.ForspSyntax.Reader

/-! # Forsp reader and lowering theorems -/

public section

namespace Silmaril.Calculi.ForspSyntax

/-- Characterize *all* successful token parses, without a bound on nesting depth. -/
theorem parseTokens_iff (ts : List Token) (xs : Forms) :
    parseTokens ts = .ok xs ↔ xs.tokens = ts :=
  ⟨Proofs.tokens_of_parseTokens ts xs, fun h => h ▸ Proofs.parseTokens_tokens xs⟩

theorem parse_iff (r : Reader) (text : String) (xs : Forms) :
    parse r text = .ok xs ↔ lex r text = .ok xs.tokens :=
  Proofs.parse_iff r text xs

theorem lex_renderTokens (r : Reader) (ts : List Token) (h : ∀ t ∈ ts, t.Printable r) :
    lex r (renderTokens ts) = .ok ts :=
  Proofs.lex_renderTokens r ts h

/-- Exact text round trip, before macro expansion or number recognition. -/
theorem parse_render (r : Reader) (xs : Forms) (h : xs.Printable r) :
    parse r xs.render = .ok xs := by
  rw [parse, Forms.render, lex_renderTokens r xs.tokens h]
  exact Proofs.parseTokens_tokens xs

open Forsp

variable {S D P W : Type}

/-- Exact stream equality, even in quoted and delayed sublists. -/
theorem read_expand (a : Alphabet S D) (xs : Forms) (q : Leaf)
    (hq : q.objects a = [Obj.sym (P := P) a.quote]) :
    (xs.expand q).read (P := P) a = xs.read a :=
  Proofs.read_expand a xs q hq

theorem read_quoteOnly (a : Alphabet S D) (xs : Forms) :
    (xs.expand .tick).read (P := P) a = xs.read a :=
  read_expand a xs .tick rfl

theorem read_longhand (xs : Forms) :
    (xs.expand (.scalar .plain "quote")).read (P := P) reference = xs.read reference :=
  read_expand reference xs _ rfl

/-- The target text must be printable. In particular an empty adjacent key
has no standalone scalar spelling. -/
theorem readText_expand (r : Reader) (a : Alphabet S D) (xs : Forms) (q : Leaf)
    (hq : q.objects a = [Obj.sym (P := P) a.quote]) (h : (xs.expand q).Printable r) :
    readText (P := P) r a (xs.expand q).render = .ok (xs.read a) := by
  rw [readText, parse_render r _ h]
  exact congrArg Except.ok (read_expand a xs q hq)

/-- Exact criterion for agreement between a distinguished quote instruction
and a reserved symbol. This compares read objects, including quoted data. -/
theorem read_typed_modes_iff (xs : Forms) :
    xs.read (P := P) (typed .primitive) = xs.read (typed .symbol) ↔ xs.avoidsQuoteName :=
  ⟨Proofs.avoids_of_read_eq xs, Proofs.read_typed_modes xs⟩

/-- Any two readings with identical objects have the same exact
core runs. In particular, expansion preserves every outcome and prefix. -/
theorem runs_expand [DecidableEq S] (rules : Rules S W) (rel : PrimSpec S D P W)
    (a : Alphabet S D) (xs : Forms) (q : Leaf) (fuel : Nat)
    (hq : q.objects a = [Obj.sym (P := P) a.quote]) (st : ListStore S D P W)
    (k : List (Obj S D P × Env S D P)) (r : ListResult S D P W) :
    Runs rules rel fuel ⟨.code (Obj.list ((xs.expand q).read a)), st, k⟩ r ↔
      Runs rules rel fuel ⟨.code (Obj.list (xs.read a)), st, k⟩ r := by
  rw [read_expand a xs q hq]

/-- An executed tick takes exactly one expanded sibling. This also covers
a tick followed by another macro, and a trailing tick. -/
theorem tick_step [DecidableEq S] (rules : Rules S W) (rel : PrimSpec S D P W)
    (a : Alphabet S D) (hq : a.quote = rules.quote) (xs : Forms)
    (st : ListStore S D P W) (k : List (Obj S D P × Env S D P)) :
    Step rules rel ⟨.code (Obj.list ((Forms.leaf .tick xs).read a)), st, k⟩
      (match xs.read a with
       | [] => .error .missingQuote st
       | v :: rest => .more ⟨.code (Obj.list rest), { st with stack := v :: st.stack }, k⟩) := by
  simp only [Forms.read, Leaf.objects, hq]
  cases xs.read (P := P) a with
  | nil => exact .missingQuote
  | cons => exact .quote

/-- In primitive mode even a final ordinary `quote` resolves as a name.
The value to force can be any binding, including a closure or a primitive. -/
theorem primitive_quote_resolves (rel : PrimSpec Name Literal P W) (xs : Forms)
    (st : ListStore Name Literal P W) (k : List (Obj Name Literal P × Env Name Literal P))
    (v : Obj Name Literal P) (hv : lookup (.word "quote") st.env = some v) :
    Step { quote := .quote } rel
      ⟨.code (Obj.list ((Forms.leaf (.scalar .plain "quote") xs).read (typed .primitive))), st, k⟩
      (.more ⟨.force v (Obj.list (xs.read (typed .primitive))), st, k⟩) :=
  .resolve (fun h => Name.noConfusion h) hv

/-- Starting at a labelled `$` or `^`, two transitions push the key and
resolve the current binding, whether primitive, ordinary value or closure.
No assumption about the handler or the binding of `quote` is needed. -/
theorem macro_resolves (b : Binding) (key : String) (xs : Forms) (i : Nat)
    (rel : PrimSpec String Int64 Reference.Prim Reference.World) (st : Reference.State)
    (k : List (Reference.Value × Env String Int64 Reference.Prim)) (v : Reference.Value)
    (hv : lookup b.name st.env = some v) :
    Runs Reference.rules rel 2
      ⟨.code (Reference.label (Obj.list ((Forms.leaf (b.leaf key) xs).read reference)) i).1, st, k⟩
      (.more ⟨.force v (Reference.label (Obj.list (xs.read reference)) (i + 3)).1,
        { st with stack := object (reference.word key) :: st.stack }, k⟩) :=
  Proofs.macro_resolves b key xs i rel st k v hv

theorem runFile_of_readText {text : String} {macros : Macros} {body : Reference.Value}
    {input : List Reference.Value} (h : readText { macros } reference text = .ok (body :: input))
    (fuel : Nat) : runFile fuel text macros = .ok (Reference.run fuel body input) := by
  simp only [runFile, evalFile, h]

/-- End-to-end soundness and completeness for the reference file runner,
including input to `read`, terminal faults and resumable prefixes. -/
theorem runFile_iff (fuel : Nat) (text : String) (macros : Macros) (out : FileResult) :
    runFile fuel text macros = .ok out ↔ ∃ xs : Forms, ∃ body input,
      lex { macros } text = .ok xs.tokens ∧ xs.read reference = body :: input ∧
      Within Reference.rules (graph Reference.handler) fuel (Reference.start body input) out := by
  simp only [runFile, Proofs.evalFile_iff, Reference.run, Forsp.run_iff]

/-- Compile an entire parsed file, including its input, to tick-only text
for the core reference machine. Equality includes the full store and continuation. -/
theorem runFile_quoteOnly (fuel : Nat) (text : String) (xs : Forms)
    (source : parse {} text = .ok xs)
    (target : (xs.expand .tick).Printable { macros := .quoteOnly }) :
    runFile fuel (xs.expand .tick).render .quoteOnly = runFile fuel text := by
  simp only [runFile, evalFile, readText, parse_render _ _ target, source, Except.map, read_quoteOnly]

/-- Every successful text conversion preserves the entire result at every budget. -/
theorem quoteOnlyText?_correct {text target : String} (h : quoteOnlyText? text = some target)
    (fuel : Nat) : runFile fuel target .quoteOnly = runFile fuel text := by
  obtain ⟨xs, hs, ht, rfl⟩ := Proofs.quoteOnlyText?_spec text target h
  exact runFile_quoteOnly fuel text xs hs ht

/-- The two quote modes also have identical full runs on the guarded text. -/
theorem runTyped_modes (fuel : Nat) (text : String) (macros : Macros) (xs : Forms)
    (h : parse { macros, strings := true } text = .ok xs) (ha : xs.avoidsQuoteName) :
    runTyped .primitive fuel text macros = runTyped .symbol fuel text macros := by
  simp only [runTyped, evalFile, readText, h, Except.map, (read_typed_modes_iff xs).mpr ha]

namespace Forth

variable (f : Recognizer D) (rules : Rules String W) (handler : ListHandler String D P W)

/-- Exact agreement, including suspensions, unless an otherwise unbound
instruction is recognized. The handler, effects and budget are arbitrary. -/
theorem run_eq (fuel : Nat) (c : ListConfig String D P W)
    (miss : ∀ x st, Forsp.run rules handler fuel c = .error (.unbound x) st → f x = none) :
    run f rules handler fuel c = Forsp.run rules handler fuel c :=
  Proofs.run_eq f rules handler fuel c miss

variable (x : String) (st : ListStore String D P W) (rest : Obj String D P)
  (k : List (Obj String D P × Env String D P)) (i : Nat)

/-- Any real binding takes precedence, including a callable binding of a numeral. -/
theorem bound (v : Obj String D P) (hx : x ≠ rules.quote) (hv : lookup x st.env = some v) :
    run f rules handler 1 ⟨.code (.pair (.sym x) rest i), st, k⟩ =
      .more ⟨.force v rest, st, k⟩ := by
  simp [run, Forsp.run, step, dispatch, hx, EnvOps.lookup, hv]

/-- A dictionary miss takes two transitions to push the recognized value.
A recognized string is passive when forced, so it cannot recursively look itself up. -/
theorem recognized (v : String ⊕ D) (hx : x ≠ rules.quote) (hv : lookup x st.env = none)
    (hf : f x = some v) :
    run f rules handler 2 ⟨.code (.pair (.sym x) rest i), st, k⟩ =
      .more ⟨.code rest, { st with stack := object v :: st.stack }, k⟩ := by
  cases v <;> simp [run, Forsp.run, step, dispatch, hx, EnvOps.lookup, hv, hf, object, StackOps.push]

end Forth

/-! ## Transfer the core's certified executions to source text -/

set_option maxRecDepth 8192 in
theorem Examples.read_factorialFive :
    readText {} reference Examples.factorialFive = .ok [Forsp.Examples.factorial 5] := rfl

theorem Examples.read_omega :
    readText {} reference Examples.omega = .ok [Forsp.Examples.omega] := rfl

theorem Examples.factorial_result (fuel : Nat) (h : 607 ≤ fuel) :
    ∃ st, runFile fuel Examples.factorialFive = .ok (.done st) ∧
      st.stack = [] ∧ st.world.output = [.data 120] := by
  rw [runFile_of_readText Examples.read_factorialFive, Reference.run]
  obtain ⟨st, hs, he⟩ := Forsp.Examples.factorial_five
  exact ⟨st, congrArg Except.ok (Forsp.run_iff.mp ⟨607, h, hs, .inr trivial⟩), he⟩

theorem Examples.omega_more (fuel : Nat) :
    ∃ c, runFile fuel Examples.omega = .ok (.more c) := by
  rw [runFile_of_readText Examples.read_omega, Reference.run]
  obtain ⟨c, hc⟩ := (Forsp.diverges_iff.mp Forsp.Examples.omega_diverges) fuel
  exact ⟨c, congrArg Except.ok hc⟩

end Silmaril.Calculi.ForspSyntax
