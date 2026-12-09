module

public import Silmaril.Logic.ACL2.Recursive.Activation.Defs
public import Silmaril.Logic.ACL2.Recursive.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.Recursive.Activation

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Recursive

variable {S R : Signature} {n : Nat}

/-- Every body satisfies its own activation predicate. -/
theorem activates_self (M : Model S) (env : Env M n) (body : Body S R n) :
    body.CallsSatisfy M env (body.Activates M env) := by
  induction body with
  | base => trivial
  | call => exact fun _ h => h
  | apply _ args ih =>
    exact fun i => (ih i).mono fun _ activates p h => activates p (h i)
  | ite _ yes no ihy ihn =>
    exact ⟨fun ht => ihy.mono fun _ activates p h => activates p (h.1 ht),
      fun ht => ihn.mono fun _ activates p h => activates p (h.2 ht)⟩

end Silmaril.Proofs.Logic.ACL2.Recursive.Activation
