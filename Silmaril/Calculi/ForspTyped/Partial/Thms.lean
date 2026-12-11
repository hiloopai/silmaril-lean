module

public import Silmaril.Calculi.Forsp.Thms
public import Silmaril.Calculi.ForspTyped.Partial.Defs
import Silmaril.Proofs.Calculi.ForspTyped.FixedPoint
import Silmaril.Proofs.Calculi.ForspTyped.Composition
import Silmaril.Proofs.Calculi.ForspTyped.Realization
import Silmaril.Proofs.Calculi.ForspTyped.Completeness
import Silmaril.Proofs.Calculi.ForspTyped.Observations

/-! # The least solution and its exact finite observations -/

public section
namespace Silmaril.Calculi.ForspTyped.Partial

open Forsp

variable {S D P W : Type}

theorem seq_assoc (f g h : Transformer S D P W) :
    seq (seq f g) h = seq f (seq g h) := Proofs.seq_assoc f g h

theorem pure_seq (f : Transformer S D P W) : seq pureT f = f := Proofs.pure_seq f

theorem seq_pure (f : Transformer S D P W) : seq f pureT = f := Proofs.seq_pure f

variable [DecidableEq S] {rules : Rules S W} {spec : PrimSpec S D P W}
variable {f g : Calls S D P W} {body tail v : Obj S D P}

theorem interpret_mono (h : Below f g) : Below (interpret rules f) (interpret rules g) :=
  Proofs.interpret_mono h

theorem unfold_mono (h : Below f g) : Below (unfoldCalls rules spec f) (unfoldCalls rules spec g) :=
  Proofs.unfold_mono h

/-- The least solution satisfies the recursive equations. -/
theorem calls_fixed (rules : Rules S W) (spec : PrimSpec S D P W) :
    calls rules spec = unfoldCalls rules spec (calls rules spec) :=
  Proofs.calls_fixed rules spec

/-- Fixed-point induction by a pointwise upper bound. -/
theorem calls_least (h : Below (unfoldCalls rules spec f) f) : Below (calls rules spec) f :=
  fun _ _ _ hv => hv f h

/-- Concatenation is composition whenever the prefix does not leave a
quotation pending. This holds even for partial and recursive calls. -/
theorem denote_append {xs : List (Obj S D P)} (hx : Boundary rules.quote xs)
    (ys : List (Obj S D P)) :
    denote rules spec (.list (xs ++ ys)) =
      seq (denote rules spec (.list xs)) (denote rules spec (.list ys)) :=
  Proofs.interpret_append hx ys

theorem denote_symbol {x : S} (hx : x ≠ rules.quote) (i : Nat) :
    denote rules spec (.pair (.sym x) tail i) =
      seq (resolve (calls rules spec) x) (denote rules spec tail) := Proofs.symbol hx i

theorem denote_quote (i j : Nat) :
    denote rules spec (.pair (.sym rules.quote) (.pair v tail j) i) =
      seq (push v) (denote rules spec tail) := by simp [denote, interpret]

theorem denote_thunk (h : body.isSpine = true) (i : Nat) :
    denote rules spec (.pair body tail i) =
      seq (capture rules body) (denote rules spec tail) := Proofs.thunk h i

theorem denote_literal (h : v.isLiteral = true) (i : Nat) :
    denote rules spec (.pair v tail i) =
      seq (push v) (denote rules spec tail) := Proofs.literal h i

theorem calls_passive (h : v.isPassive = true) : calls rules spec v = push v :=
  Proofs.passive h

variable {st : ListStore S D P W} {r r' : Outcome S D P W}

/-- Exact may-semantics for arbitrary primitive relations, including the
store at a fault. There is no typing or well-formedness premise. -/
theorem adequacy :
    denote rules spec body st r ↔ ∃ n, Runs rules spec n ⟨.code body, st, []⟩ (result r) :=
  ⟨Proofs.realizes, fun ⟨_, run⟩ => Proofs.complete run⟩

variable {h : ListHandler S D P W}

/-- For a total handler a finite observation is exactly a terminal result
of the executable evaluator at some budget. -/
theorem executable :
    denote rules (graph h) body st r ↔ ∃ n, run rules h n ⟨.code body, st, []⟩ = result r :=
  Proofs.executable

theorem unique (a : denote rules (graph h) body st r)
    (b : denote rules (graph h) body st r') : r = r' := Proofs.unique a b

/-- An empty denotation characterizes divergence for total deterministic handlers. -/
theorem empty_iff_diverges :
    (∀ r, ¬ denote rules (graph h) body st r) ↔
      Diverges rules (graph h) ⟨.code body, st, []⟩ := Proofs.empty_iff_diverges

end Silmaril.Calculi.ForspTyped.Partial
