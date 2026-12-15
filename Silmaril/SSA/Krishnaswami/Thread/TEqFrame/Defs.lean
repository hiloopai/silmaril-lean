module

public import Silmaril.SSA.Krishnaswami.Thread.TEqFrameRun.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqFrame.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The frame law of equality at a type ((G5) (b))

If `c ≈_T c'` at `p`, then at `p · f`, for the postconditions beside `f`.

The first segments: `Thread/TEqFrameRun.lean`.  At a thread node, the clause from `p · f` gives the
continuation `p' · f` where the clause from `p` gives `p'`, and gives a child of a `fork` the same
part: `Gives.unframe`.  This is the fact that the clause gives one thing (`SafeDF.gives`), for the
clause from `p` beside the frame (`SafeDF.frame`).  So it is for parts whose locks have precise
formulas, as reflexivity is.

* `SafeDF.gives_node`: the clause of a thread node in safety, for the relation "the clause gives",
  and any continuations.
* `Gives.mode_unique`: the postconditions of a continuation are determined by the node and the
  result.
* `Gives.unframe`: what the clause gives from `p · f`.
* `TEq.frame`: (G5) (b).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

/-- The relation "the clause gives": the tree is the continuation `κ₀ r` at a result `r`, with a
part that the clause of the node gives it, for its postconditions. -/
def GivesRel {Y : Type u} (sem : Fml → Set (Part 𝔸 W Fml)) (G : Finset 𝔸) (p : Part 𝔸 W Fml)
    (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
    (κ₀ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R Y) (Q₀ : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)) :
    SafeRelD 𝔸 S W Fml Y :=
  fun Q' _ G' c' p' => ∃ (r : ThrKind.Ret 𝔸 k) (m : EndMode Fml),
    Gives sem G p k v r m G' p' ∧ c' = κ₀ r ∧ Q' = m.post Q₀

end SSA
