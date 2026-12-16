module

public import Silmaril.SSA.CallsABI.Thms
public import Silmaril.SSA.SQLite.CallsABI.Fragment
import Silmaril.SSA.SQLite.CallsABI.Exports
import Silmaril.Proofs.SSA.SQLite.CallsABI

run_cmd Silmaril.SSA.SQLite.CallsABI.exportModule `Silmaril.SSA.CallsABI.Thms

public section
namespace Silmaril.SSA.SQLite.CallsABI

variable {W E : Type}

/-- Meaning of the native λ_iter term for the default pthread entry. -/
theorem lower_enter (m : Model W E) :
    lower? m enterTerm = some (fun xs => pthreadMutexEnter m xs.1) :=
  Proofs.SSA.SQLite.CallsABI.lower_enter m

/-- Dropping the integer status preserves all helper events and the post-state. -/
theorem enter_iff (m : Model W E) (p : BitVec 64) (w : W) (tr : List E) (w' : W) :
    pthreadMutexEnter m p w tr () w' ↔ ∃ rc, lockSite.call m (p, ()) w tr rc w' :=
  Proofs.SSA.SQLite.CallsABI.enter_iff m p w tr w'

end Silmaril.SSA.SQLite.CallsABI
