module

public import Silmaril.Languages.Starlark.Lists.StableSort.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.StableSort

public section

namespace Silmaril.Languages.Starlark.Lists.StableSort

variable {α ε : Type} {test : α → α → Except ε Bool → Prop} {before : α → α → Except ε Bool}

theorem inserts_iff (agrees : ∀ a b out, test a b out ↔ before a b = out)
    (value : α) (reversed : List α) (last : Option ε) (out : List α × Option ε) :
    Inserts test value reversed last out ↔ insertRight before value reversed last = out :=
  Silmaril.Proofs.Languages.Starlark.Lists.StableSort.insert_iff agrees value reversed last out

theorem runs_iff (agrees : ∀ a b out, test a b out ↔ before a b = out)
    (values reversed : List α) (last : Option ε) (out : List α × Option ε) :
    Runs test values reversed last out ↔ run before values reversed last = out :=
  Silmaril.Proofs.Languages.Starlark.Lists.StableSort.runs_iff agrees values reversed last out

/-- The sort only permutes input elements. For Starlark values this preserves
cell references and does not copy their contents. -/
theorem runs_perm {values reversed : List α} {last : Option ε} {out : List α × Option ε}
    (ran : Runs test values reversed last out) : out.1.Perm (reversed.reverse ++ values) :=
  Silmaril.Proofs.Languages.Starlark.Lists.StableSort.runs_perm ran

/-- Each class whose elements never strictly precede each other retains
its original subsequence, not just its multiset. This applies to both
ascending and descending comparisons. -/
theorem runs_ties (keep : α → Bool) (notStrict : ∀ a b, keep a = true → keep b = true → ¬ test a b (.ok true))
    {values reversed : List α} {last : Option ε} {out : List α × Option ε}
    (ran : Runs test values reversed last out) : out.1.filter keep = (reversed.reverse ++ values).filter keep :=
  Silmaril.Proofs.Languages.Starlark.Lists.StableSort.runs_ties keep notStrict ran

/-- With a deterministic strict weak order, no later element strictly
precedes an earlier one. The comparison layer supplies the order laws for
its domain; the insertion rules also support comparison faults. -/
theorem runs_order
    (functional : ∀ a b r s, test a b r → test a b s → r = s)
    (trans : ∀ a b c, ¬ test a b (.ok true) → ¬ test b c (.ok true) → ¬ test a c (.ok true))
    (asymm : ∀ a b, test a b (.ok true) → ¬ test b a (.ok true))
    {values reversed : List α} {last : Option ε} {out : List α × Option ε}
    (ran : Runs test values reversed last out) :
    reversed.Pairwise (fun a b => ¬ test a b (.ok true)) → out.1.Pairwise (fun a b => ¬ test b a (.ok true)) :=
  Silmaril.Proofs.Languages.Starlark.Lists.StableSort.runs_order functional trans asymm ran

end Silmaril.Languages.Starlark.Lists.StableSort
