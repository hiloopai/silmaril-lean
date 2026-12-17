module

public import Silmaril.SSA.LocalDivergence.Runs.Observer.Thms

/-!
# Carrying a child handle across feedback

Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, (O) at
`64f20713c8112010468463a5306e49e4acf802cb`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.SplitJoin

open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunLimit
open Nom SepAlg Pool Pool.UniformSwap
open scoped Pointwise ProdAlg

noncomputable section

abbrev Owned := Part ℕ (Heap ℕ) (thr ℕ).Fml

local instance nominalFormula : Nominal ℕ (thr ℕ).Fml := (thr ℕ).nomF
local instance nominalTokens : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml) := inferInstance
local instance sepOwned : SepAlg Owned := (inferInstance : NomSepAlg ℕ Owned).toSepAlg

/-- Idle with a remembered value, or awaiting a particular child. -/
abbrev State (X : Type) := X ⊕ (X × ℕ)

/-- No resource transfer to or from the child. -/
def emptyPost : (thr ℕ).Fml := ⟨.emp, 0⟩

/-- The only resource during the second round is the pending handle. -/
def owned {X : Type} : State X → Owned
  | .inl _ => emp
  | .inr (_, i) => hdl (Heap ℕ) i emptyPost

def invariant (X : Type) : Set (State X × Owned) := {u | u.2 = owned u.1}

/-- Fork now and join next round. On joining, replace the
remembered value with a function of the joined thread ID. -/
def body {X : Type} (remember : ℕ → X) : State X → (thr ℕ).Tr (Unit ⊕ State X)
  | .inl a => Tree.node ⟨.inr .fork, (emptyPost, emptyPost)⟩
      (Sum.elim (fun i => Tree.ret (.inr (.inr (a, i)))) (fun _ => Tree.stopT))
  | .inr (_, i) => joinN i (Tree.ret (.inr (.inl (remember i))))

/-- Drop the old ID and retain the new handle if present. -/
def erase : State ℕ → State Unit
  | .inl _ => .inl ()
  | .inr (_, i) => .inr ((), i)

abbrev source := body id
abbrev target := body (fun _ => ())

end
end SSA.Designated.SC.Std.SplitJoin
