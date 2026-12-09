module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Exit.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Exit

/-! # Native replay of a reachable-ranked flat table to its structured expansion

For a typed flat table `g : FiniteCFG Φ blocks exits n` whose entry passes the
reachable-only check `entryCheck`, at any signature over `τ`:

- **`exitReachable_replay`**: the original native CFG `g.erase` is natively
  equal (`WithBoundEntryEta.Eqv`: once-bound CFG η and local branch β) to
  its structured expansion `(exitReachable w r).toSSA` at the
  original exits `List.ofFn D`. The proof unfolds only reachable ranked rows
  (`reentry` at each entered row, local branch β at each local jump) and
  discards the whole CFG at each exit (`cfgBrExit`, `cfgZero`, and
  `cfgOutward` for the one-row join CFGs). Unreachable rows are only typed;
  they may be cyclic, and no rank or shape is assumed for them. The shared
  context, each row's packet and the exit positions are unchanged;
- **`exitReachable_term`**: the packed LetCase term of the expansion is
  exactly the term emitted by the existing compiler `compileReachable`.

Rows may use `let₂`: it becomes `FiniteExit.let₂`, which evaluates its pair
operand once and binds the first then the second component, exactly as the
flat syntax does. No condition is imposed on rows the entry does not reach.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open Region.Paper

universe u v

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {blocks exits n : Nat} {β : BoundCtx τ n} {R : Fin blocks → τ} {D : Fin exits → τ}
  {g : FiniteCFG Φ blocks exits n}

/-- The exact flat typing of a typed written table (any captured context). -/
theorem Witness.flatTyped (w : Witness g β R D) : g.HasType β R D :=
  ⟨body_hasType w.entry, fun j => body_hasType (w.block j)⟩

/-- **Native replay of the original flat CFG to its reachable structured
expansion**, at the original exits. -/
theorem exitReachable_replay (w : Witness g β R D) (ranked : entryCheck g = true) :
    WithBoundEntryEta.Eqv β.toList g.erase (exitReachable w ranked).toSSA (List.ofFn D) :=
  exitReachable_replay_proof w ranked

/-- **The expansion's packed term is the compiled term.** -/
theorem exitReachable_term (w : Witness g β R D) (ranked : entryCheck g = true) :
    (exitReachable w ranked).encode.toLetCase.1 = (compileReachable w ranked).toLetCase.1 :=
  exitReachable_term_proof w ranked

/-- Reified regions depend only on the reified term. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.Code.ofLetCase_toSSA_eq {m : Nat} {β β' : BoundCtx τ m}
    {t : LetCase.LocallyNameless.Tm Empty Φ m} {A A' : τ}
    (d : LetCase.LocallyNameless.Derivation Φ (.nil : Ctx Empty τ) β t A)
    (d' : LetCase.LocallyNameless.Derivation Φ (.nil : Ctx Empty τ) β' t A') (i : Nat) :
    (Code.ofLetCase d).toSSA i = (Code.ofLetCase d').toSSA i :=
  _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ofLetCase_toSSA_eq d d' i

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
