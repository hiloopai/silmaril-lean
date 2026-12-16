module

public import Silmaril.SSA.Krishnaswami.Ref.GhostComm.Thms
public import Silmaril.SSA.Krishnaswami.Std.Model.Thms

/-! Minimal test of the earlier unrestricted inhale discussed in
Neel Krishnaswami's theory §0.2. See NOTICES/KrishnaswamiSSA. -/

@[expose] public noncomputable section

namespace SSA.GhostWitnesses.Old

open Nom

/-- Only new and unrestricted empty-footprint inhale. The result is a name. -/
abbrev sig : ActSig where
  Kind := Bool
  Arg _ := PUnit
  Ret _ := ℕ

def exposed (w : Heap ℕ) := Set.range fun a : ℕ => Res.mk (∅ : Finset ℕ) (a, w)

def machine : Machine ℕ sig (Heap ℕ) where
  step a w := if a.kind then some (newSet w) else some (exposed w)

abbrev action (b : Bool) : sig.Act := ⟨b, .unit⟩
abbrev fresh : Tree sig.R ℕ := Tree.op (action true)
abbrev anyName : Tree sig.R ℕ := Tree.op (action false)

/-- Generate a private name but return a fixed value. -/
def discard {X : Type} (x : X) : Tree sig.R X := fresh.bind fun _ => Tree.ret x

end SSA.GhostWitnesses.Old
