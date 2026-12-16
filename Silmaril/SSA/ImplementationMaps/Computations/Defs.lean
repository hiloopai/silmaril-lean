module

public import Silmaril.SSA.ImplementationMaps.Defs
public import Silmaril.SSA.ImplementationMaps.Validity.Thms

/-! # Boundary cases of Neel Krishnaswami's implementation semantics -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

/-- The action repeats, discarding every result. -/
noncomputable def repeatAction {S : ActSig} {X : Type} (a : S.Act) : Tree S.R X :=
  Tree.dagger (fun _ : Unit => Tree.node a fun _ => Tree.ret (.inr ())) ()

end SSA.Ref.ImplementationMaps
