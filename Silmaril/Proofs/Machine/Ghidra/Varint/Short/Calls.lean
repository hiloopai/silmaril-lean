module

public import Silmaril.Machine.Ghidra.Varint.Short.Calls
import Silmaril.Machine.Ghidra.Varint.Thms
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Finite
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Get
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Put

namespace Silmaril.Machine.Ghidra.Varint.Short.Proofs

public theorem exec_iff (c : Call) (s : Codec.State) (l : Codec.Layout)
    (domain : c.allowed s l) (y : Except Codec.Fault (UInt64 × Codec.State)) :
    Exec c s l y ↔ y = callSpec c s l := by
  cases c with
  | length x => simp [Exec, callSpec, length_eq, and_assoc]
  | put x => exact finite_iff (invoke_put x s l domain 12 (by decide)) (putSpec_finite x s l) y
  | get => exact finite_iff (invoke_get s l domain 16 (by decide)) (getSpec_finite s l) y

public theorem execs_iff (cs : List Call) (s : Codec.State) (l : Codec.Layout)
    (domain : InDomain cs s l) (y : Except Codec.Fault (List UInt64 × Codec.State)) :
    Execs cs s l y ↔ y = callsSpec cs s l := by
  induction cs generalizing s y with
  | nil => rfl
  | cons c rest ih =>
    simp only [Execs, callsSpec, exec_iff c s l domain.1, exists_eq_left]
    cases h : callSpec c s l with
    | error _ => rfl
    | ok pair =>
      obtain ⟨n, t⟩ := pair
      simp only [ih t (domain.2 n t h), exists_eq_left]
      rfl

public theorem inDomain_of_no_get (cs : List Call) (s : Codec.State) (l : Codec.Layout)
    (noGet : Call.get ∉ cs) (short : ∀ x, Call.put x ∈ cs → x.toNat < 16384) :
    InDomain cs s l := by
  induction cs generalizing s with
  | nil => trivial
  | cons c rest ih =>
    constructor
    · cases c with
      | length _ => trivial
      | put x => exact short x (by simp)
      | get => exact (noGet (by simp)).elim
    · intro _ t _
      exact ih t (fun h => noGet (.tail c h)) (fun x h => short x (.tail c h))

end Silmaril.Machine.Ghidra.Varint.Short.Proofs
