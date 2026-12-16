module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Proofs

open Futex (Addr)
open Silmaril.X86.MemoryModel.Tso (Mem)
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom)

variable {T : Type} {mode : Mode} {t : T}

theorem eval_iff (env : Env Atom) (op : Op) (es tail : List (Futex.Event T)) (v : Val) :
    Tm.Eval (instr mode t) env (invoke op) es v tail ↔
      instr mode t op (.pair (env 0) (env 1)) es v tail := by
  constructor
  · intro h
    cases h with
    | op arg use =>
      cases arg with
      | pair p x => cases p; cases x; exact use
  · exact fun h => .op (.pair .var .var) h

variable {K : Type} [DecidableEq T] {key : Addr → Option K} {m m' : Mem}
variable {w w' u u' : Futex.Slots T} {nr : Nat} {xs : List Reg} {req : Request}
variable {ret : Reg} {e : Futex.Event T}

theorem completed_immediate (hd : decode mode nr xs = some req)
    (h : Step mode key m w t (.sys nr xs) (some ret) e w') :
    Completed t req [e] ret := by
  cases h with
  | mismatch h _ _ _ _ =>
    cases Option.some.inj (hd.symm.trans h)
    exact .mismatch ..
  | wake h _ _ _ pick _ =>
    cases Option.some.inj (hd.symm.trans h)
    exact .wake _ _ _ pick.2.1

theorem completed_resume {why : Futex.Cause} (hd : decode mode nr xs = some req)
    (park : Step mode key m w t (.sys nr xs) none e w')
    (finish : Step mode key m' u t .resume (some ret) (.resume t req.addr why) u') :
    Completed t req [e, .resume t req.addr why] ret := by
  cases park with
  | park h _ _ _ =>
    cases Option.some.inj (hd.symm.trans h)
    cases finish with
    | selected _ => exact .waited _ _ _ _ (.inl rfl)
    | spurious _ => exact .waited _ _ _ _ (.inl rfl)
    | interrupted _ => exact .waited _ _ _ _ (.inr ⟨rfl, rfl⟩)

end Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Proofs
