module

public import Silmaril.SSA.DeadlockOutcomes.Thms

/-!
# Neel Krishnaswami's two-lock example

The two threads in *SSA v2*, decision 30 and `notes/concurrent/equations.md`
§4.12, use the same two locks. The release sequence is fixed across the swap.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.DeadlockOutcomes.Locks

open Nom

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

/-- Indices `false` and `true` name the first and second lock. -/
inductive Cmd
  | take (key : Bool)
  | give (key : Bool)

/-- Only the two acquisitions can move. -/
def script (swap : Bool) : List Cmd :=
  [.take swap, .take (!swap), .give true, .give false]

/-- The child stops and the main thread returns. Every command is a genuine thread node. -/
noncomputable def code (locks : Bool → 𝔸) (child : Bool) :
    List Cmd → Tree (thrSig 𝔸 S).R PUnit
  | [] => if child then Tree.node ⟨.inr .stop, PUnit.unit⟩ (fun _ => Tree.ret PUnit.unit)
      else Tree.ret PUnit.unit
  | .take k :: cs => Tree.node ⟨.inr .acquire, locks k⟩ fun _ => code locks child cs
  | .give k :: cs => Tree.node ⟨.inr .release, locks k⟩ fun _ => code locks child cs

/-- Two free locks and two threads, just after the fork. -/
noncomputable def start (locks : Bool → 𝔸) (tid : 𝔸) (swap : Bool) : St 𝔸 S PUnit :=
  let s := St.init (code locks false (script false))
  let s := (s.setLock (locks false) .free).setLock (locks true) .free
  s.addThr tid (code locks true (script swap))

/-- The claimed outcome set of the example. -/
def results {W : Type u} [NomSepAlg 𝔸 W] (swap : Bool) (w : W) :
    Set (Outcome (Res 𝔸 (PUnit.{u+1} × W))) :=
  {a | a = .exit (Res.mk ∅ (PUnit.unit, w)) ∨ (swap = true ∧ a = .deadlock)}

def names (ℓ m : 𝔸) (k : Bool) : 𝔸 := if k then m else ℓ

/-- Fork the two scripts. The parent does not use the handle. -/
noncomputable def launch (ℓ m : 𝔸) (swap : Bool) : Tree (thrSig 𝔸 S).R PUnit :=
  Tree.node ⟨.inr .fork, PUnit.unit⟩ fun r =>
    match r with
    | .inl _ => code (names ℓ m) false (script false)
    | .inr _ => code (names ℓ m) true (script swap)

/-- Closed scheduler input with no auxiliary threads, locks, or names supplied. -/
noncomputable def program (swap : Bool) : Tree (thrSig 𝔸 S).R PUnit :=
  Tree.node ⟨.inr .newlock, PUnit.unit⟩ fun ℓ =>
    Tree.node ⟨.inr .newlock, PUnit.unit⟩ fun m => launch ℓ m swap

end SSA.DeadlockOutcomes.Locks
