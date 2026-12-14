module

public import Silmaril.Calculi.Forth.Typed.State
public import Silmaril.Calculi.Forth.Typed.Rank
public import Silmaril.Calculi.Forth.Thms
import Silmaril.Proofs.Calculi.Forth.Typed.Safety
import Silmaril.Proofs.Calculi.Forth.Typed.Finite
import Silmaril.Proofs.Calculi.Forth.Typed.Rank

/-! # Recursive safety and total adequacy for finite expansions -/

public section
namespace Silmaril.Calculi.Forth.Typed

variable {A N P T : Type} {S : Spec A P T} {sig : Signatures N T}
variable {M : Machine A N P} {d : Dictionary A N P} {ws : Code A N P}
variable {i o : Shape T} {n : N} {c : State A N P} {r : Outcome A}

/-- Dictionary lookup supplies a typed body for the entire current stack. -/
theorem DictTyped.resolve (hd : DictTyped S sig d) (h : CallType sig n i o) :
    ∃ body, d n = some body ∧ Nonempty (HasType S sig body i o) :=
  Proofs.resolve hd h

/-- A step continues at the same target shape or successfully returns
a stack of that shape. The dictionary may be mutually recursive. -/
theorem progress (hd : DictTyped S sig M.dict) (hp : SafePrim S M) (hc : Ready S sig c o) :
    Progress S sig o (M.step c) := Proofs.progress hd hp hc

theorem preservation (hd : DictTyped S sig M.dict) (hp : SafePrim S M)
    (hc : Ready S sig c o) {c' : State A N P} (he : M.step c = .more c') :
    Ready S sig c' o := by simpa only [he, Progress] using progress hd hp hc

theorem eval_safe (hd : DictTyped S sig M.dict) (hp : SafePrim S M)
    (hc : Ready S sig c o) (hr : Eval M c r) : Returns S o r :=
  Proofs.eval_safe hd hp hc hr

theorem run_safe (hd : DictTyped S sig M.dict) (hp : SafePrim S M)
    (f : HasType S sig ws i o) (x : Stack S i) {fuel : Nat}
    (hr : M.run fuel ⟨ws, x.val, []⟩ = some r) : Returns S o r :=
  eval_safe hd hp (.mk x.property f .nil) (run_sound hr)

theorem SafePrim.models (hp : SafePrim S M) : Models M (safeHandler hp) :=
  fun _ _ _ _ _ => unpack_ok _ _

theorem Models.safe {h : Handler S Id} (hm : Models M h) : SafePrim S M :=
  fun p _ _ hp xs => ⟨h p hp xs, hm p _ _ hp xs⟩

/-- Every derivation over a ranked, well-typed dictionary can be expanded. -/
theorem HasType.finite (f : HasType S sig ws i o) {rank : N → Nat}
    (hd : DictTyped S sig d) (hr : Ranked sig d rank) : Nonempty (Finite S d ws i o) :=
  Proofs.ranked hd hr f

variable {h : Handler S Id}

/-- A finite expansion may precede any computation, even an untyped suffix. -/
theorem Finite.prepend (f : Finite S M.dict ws i o) (hm : Models M h) (x : Stack S i)
    (k : Code A N P) (ks : List (Code A N P))
    (hk : Eval M ⟨k, (f.denote M.test h x).val, ks⟩ r) :
    Eval M ⟨ws ++ k, x.val, ks⟩ r := Proofs.prepend hm f x k ks hk

/-- Exact adequacy including exclusion of faults and existence of a result. -/
theorem Finite.eval_iff (f : Finite S M.dict ws i o) (hm : Models M h) (x : Stack S i) :
    Eval M ⟨f.erase, x.val, []⟩ r ↔ r = .ok (f.denote M.test h x).val :=
  let e := Proofs.eval hm f x
  ⟨fun hr => hr.deterministic e, fun eq => eq.symm ▸ e⟩

theorem Finite.run_iff (f : Finite S M.dict ws i o) (hm : Models M h) (x : Stack S i) :
    (∃ fuel, M.run fuel ⟨ws, x.val, []⟩ = some r) ↔ r = .ok (f.denote M.test h x).val :=
  eval_iff_run.symm.trans (f.eval_iff hm x)

/-- Once sufficiently fuelled, the executable machine always returns the
compositional result. Unused dictionary entries need no typing or rank. -/
theorem Finite.total (f : Finite S M.dict ws i o) (hp : SafePrim S M) (x : Stack S i) :
    ∃ n, ∀ fuel ≥ n, M.run fuel ⟨ws, x.val, []⟩ =
      some (.ok (f.denote M.test (safeHandler hp) x).val) :=
  ((f.eval_iff hp.models x).mpr rfl).eventually

end Silmaril.Calculi.Forth.Typed
