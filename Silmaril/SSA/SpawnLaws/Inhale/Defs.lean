module

public import Silmaril.SSA.SpawnLaws.Thms
public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Thms
public import Silmaril.SSA.Krishnaswami.Par.ActsLoop.Thms

@[expose] public section

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA

universe u

/-- An action tree with well-founded branches and no bottom leaves.
A branch may still block or fault. Branching need not be finite. -/
inductive Returning {S : ActSig.{u}} {X : Type u} : Tree S.R X → Prop
  | ret (x : X) : Returning (Tree.ret x)
  | node {a : S.Act} {κ : S.R a → Tree S.R X} :
      (∀ b, Returning (κ b)) → Returning (Tree.node a κ)

namespace Inhale

/-- Krishnaswami's heap scheduler lifted through the single-sort ghost signature. -/
noncomputable abbrev sched (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    (GhostHeap.HM 𝔸).Sched :=
  (heapSched (𝔸 := 𝔸)).ghost (fun _ : Unit => Unit)

end Inhale
end Silmaril.SSA.SpawnLaws
