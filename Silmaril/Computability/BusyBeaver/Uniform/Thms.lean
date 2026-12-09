module

public import Silmaril.Computability.BusyBeaver.Uniform.Bootstrap.Defs
public import Mathlib.Computability.Reduce
import Silmaril.Proofs.Computability.BusyBeaver.Uniform.Bootstrap
import Silmaril.Proofs.Computability.BusyBeaver.Uniform.Evaluation
import Silmaril.Proofs.Computability.BusyBeaver.Uniform.Reduction

public section

namespace Silmaril.Computability.BusyBeaver.TableCode

/-- The uniform representation covers every indexed typed table. -/
@[simp] theorem decode_encode (p : Program) : (encode p).decode = p :=
  Proofs.decode_encode p

/-- Canonical encoding preserves the blank-start halting predicate. -/
theorem halts_encode (p : Program) : (encode p).Halts ↔ p.machine.haltTime.Dom :=
  Iff.of_eq (congrArg (fun q : Program => q.machine.haltTime.Dom) (decode_encode p))

/-- Canonicalizing redundant codes preserves the represented typed program. -/
@[simp] theorem normalize_decode (p : TableCode) : p.normalize.decode = p.decode :=
  decode_encode p.decode

/-- A canonical representation is available uniformly by a primitive recursive function. -/
theorem normalize_prim : Primrec TableCode.normalize :=
  Proofs.normalize_prim

/-- Bounded execution is primitive recursive uniformly in the code and the fuel. -/
theorem boundedRun_prim : Primrec₂ fun (p : TableCode) (fuel : Nat) =>
    p.runFrom (init 0 []) fuel :=
  Proofs.boundedRun_prim

/-- Searching the common bounded evaluator gives a partial recursive semidecision procedure. -/
theorem evaluate_partrec : Partrec TableCode.evaluate :=
  Proofs.evaluate_partrec

/-- The evaluator's domain is precisely blank-start halting of the represented table. -/
theorem evaluate_dom (p : TableCode) : p.evaluate.Dom ↔ p.Halts :=
  Proofs.evaluate_dom p

/-- Blank-start halting is the existence of a finite blocked run prefix. -/
theorem halts_iff_blocked (p : TableCode) : p.Halts ↔ ∃ n, p.runFrom (init 0 []) n = none :=
  Proofs.halts_iff_blocked p

theorem halts_re : REPred TableCode.Halts :=
  evaluate_partrec.dom_re.of_eq evaluate_dom

/-- The generator of blank-tape startup tables is primitive recursive in the input word. -/
theorem load_prim (b : TableCode) (start : Nat) : Primrec (b.load start) :=
  Proofs.load_prim b start

/-- A blank-start wrapper halts exactly when its body halts on the installed word. -/
theorem load_halts_iff (b : TableCode) (start : Nat) (word : List Nat) (hn : word ≠ [])
    (hs : start < b.1 + 1) (hw : ∀ a ∈ word, a < b.2.1 + 1) :
    (b.load start word).Halts ↔ ∃ n, b.runFrom (init start (word ++ [0])) n = none :=
  (Proofs.halts_iff_blocked _).trans (Proofs.load_halt_iff b start word hn hs hw)

/-- A single total computable reduction works for every Mathlib program and argument. -/
theorem uniform_halting_reduction :
    ManyOneReducible (fun p : Nat.Partrec.Code × Nat => (p.1.eval p.2).Dom) TableCode.Halts :=
  Proofs.uniform_halting_reduction

/-- For each fixed source argument, Mathlib halting reduces by a total computable map to uniformly
coded arbitrary-dimension blank-start tables. -/
theorem halting_reduction (arg : Nat) :
    ManyOneReducible (fun c : Nat.Partrec.Code => (c.eval arg).Dom) TableCode.Halts :=
  Proofs.halting_reduction arg

end Silmaril.Computability.BusyBeaver.TableCode
