module

public import Silmaril.SSA.ThreadLaws.ChildStops.Defs
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Defs

/-! Neel Krishnaswami, *SSA v2*, `lean/SSA/Thread/PoolForkJoin.lean` and
`lean/SSA/Thread/PoolLawForkJoin.lean` at
`d313f96b7fd926454ca15d676f23000fc438d9ce`. Adapted to the pinned pool semantics.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Pool

variable {𝔸 : Type u} {S : ActSig.{u}} {Fml X : Type u}

/-- A stop node. Its response type is empty. -/
noncomputable abbrev stopN
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X) :
    Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.node ⟨.inr .stop, PUnit.unit⟩ κs

/-- The parent joins its fresh child and continues with `r`. The child runs `c` and stops. -/
noncomputable abbrev fjK {P Q : Fml}
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Z : Type u} (c : Tree (thrSigF 𝔸 Fml S).R Z) (r : Tree (thrSigF 𝔸 Fml S).R X) :
    (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X :=
  Sum.elim (fun a => joinN a r) fun _ => Tree.bind c fun _ => stopN κs

end SSA.Pool
