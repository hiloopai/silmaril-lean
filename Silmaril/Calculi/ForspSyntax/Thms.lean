module

public import Silmaril.Calculi.Forsp.Thms
public import Silmaril.Calculi.ForspSyntax.Forth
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

/-- With a separate quote instruction, an ordinary word named `quote` may be rebound. -/
theorem read_typed_modes (xs : Forms) (h : xs.avoidsQuoteName) :
    xs.read (P := P) (typed .primitive) = xs.read (typed .symbol) :=
  Proofs.read_typed_modes xs h

/-- Any two readings with identical objects have the same exact
core runs. In particular, expansion preserves every outcome and prefix. -/
theorem runs_expand [DecidableEq S] (rules : Rules S W) (rel : PrimSpec S D P W)
    (a : Alphabet S D) (xs : Forms) (q : Leaf) (fuel : Nat)
    (hq : q.objects a = [Obj.sym (P := P) a.quote]) (st : ListStore S D P W)
    (k : List (Obj S D P × Env S D P)) (r : ListResult S D P W) :
    Runs rules rel fuel ⟨.code (Obj.list ((xs.expand q).read a)), st, k⟩ r ↔
      Runs rules rel fuel ⟨.code (Obj.list (xs.read a)), st, k⟩ r := by
  rw [read_expand a xs q hq]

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
end Silmaril.Calculi.ForspSyntax
