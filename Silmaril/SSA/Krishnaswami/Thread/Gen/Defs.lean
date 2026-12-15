module

public import Silmaril.SSA.Krishnaswami.Thread.Parts.Thms
public import Silmaril.SSA.Krishnaswami.Run.Holds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Gen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The predicates of effects on the thread generators (notes/concurrent/syntax.md 1.5, (F8))

* `thrGen π a p`: the thread node `a`, done with the part `p`, has a generator with `π`.
  `ro` and `det` hold of none; `nb` of every one but `join` and `acquire`.  `stop` has no
  generator, and has each predicate.  An action of the model is not a thread node, and has each
  predicate here.
* `thrGen_frame`: the predicate is kept by a frame.  `thrGen_ro`, `thrGen_det`: no thread
  generator has `ro`, and none has `det`.  `thrGen_smul`: it is equivariant.
* `Fx.nbOnly`: the predicates of `⟨fork⟩`, `⟨detach(v)⟩`, `⟨newlock⟩`, `⟨release(v)⟩` and
  `⟨destroy(v)⟩`: `nb` only.  `⟨join(v)⟩`, `⟨acquire(v)⟩` and `⟨acquire₁(v)⟩` have none
  (`Fx.none`).

That no thread generator has `det` is decision 31 of the plan: a tree that is `det`-safe reaches
no thread node but `stop`, so every end of its first segment is an exit or a `stop`, as for `ro`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace Fx

/-- The predicates of `⟨fork⟩`, `⟨detach(v)⟩`, `⟨newlock⟩`, `⟨release(v)⟩` and `⟨destroy(v)⟩`:
`nb` only. -/
def nbOnly : Fx := ⟨False, False, True⟩

end Fx

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml]

/-- The thread node `a`, done with the part `p`, has a generator with `π`.  The part is not
looked at: no predicate of a thread generator depends on it. -/
def thrGen (π : Pred) (a : (thrSigF 𝔸 Fml S).Act) (_p : Part 𝔸 W Fml) : Prop :=
  match a with
  | ⟨.inl _, _⟩ => True
  | ⟨.inr .stop, _⟩ => True
  | ⟨.inr .acquire, _⟩ => False
  | ⟨.inr .join, _⟩ => False
  | ⟨.inr .fork, _⟩ => π = .nb
  | ⟨.inr .detach, _⟩ => π = .nb
  | ⟨.inr .newlock, _⟩ => π = .nb
  | ⟨.inr .release, _⟩ => π = .nb
  | ⟨.inr .destroy, _⟩ => π = .nb

end SSA
