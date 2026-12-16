module

public import Silmaril.SSA.Krishnaswami.Thread.Sig.Threads.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Sig.Threads

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Sig.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

section Sig

variable {𝔸 : Type u} [DecidableEq 𝔸]

instance : Nominal 𝔸 (ThrSet 𝔸) where
  one_smul E := by exact ThrSet.proof_one_smul E
  mul_smul π ρ E := by exact ThrSet.proof_mul_smul π ρ E
  exists_supports E := by exact ThrSet.proof_exists_supports E

variable (𝔸)

/-- The argument of a thread node. -/
def ThrKind.Arg : ThrKind.{u} → Type u
  | .fork => PUnit
  | .stop => PUnit
  | .join => 𝔸
  | .detach => 𝔸
  | .newlock => PUnit
  | .acquire => 𝔸
  | .release => 𝔸
  | .destroy => 𝔸

/-- The result of a thread node.  `fork` gives the id of the child to the parent and `()` to the
child. -/
def ThrKind.Ret : ThrKind.{u} → Type u
  | .fork => 𝔸 ⊕ PUnit
  | .stop => PEmpty
  | .join => PUnit
  | .detach => PUnit
  | .newlock => 𝔸
  | .acquire => PUnit
  | .release => PUnit
  | .destroy => PUnit

instance ThrKind.instArg (k : ThrKind.{u}) : Nominal 𝔸 (ThrKind.Arg 𝔸 k) :=
  match k with
  | .fork => Nominal.discrete 𝔸 PUnit
  | .stop => Nominal.discrete 𝔸 PUnit
  | .join => inferInstanceAs (Nominal 𝔸 𝔸)
  | .detach => inferInstanceAs (Nominal 𝔸 𝔸)
  | .newlock => Nominal.discrete 𝔸 PUnit
  | .acquire => inferInstanceAs (Nominal 𝔸 𝔸)
  | .release => inferInstanceAs (Nominal 𝔸 𝔸)
  | .destroy => inferInstanceAs (Nominal 𝔸 𝔸)

instance ThrKind.instRet (k : ThrKind.{u}) : Nominal 𝔸 (ThrKind.Ret 𝔸 k) :=
  match k with
  | .fork => inferInstanceAs (Nominal 𝔸 (𝔸 ⊕ PUnit.{u + 1}))
  | .stop => Nominal.discrete 𝔸 PEmpty
  | .join => Nominal.discrete 𝔸 PUnit
  | .detach => Nominal.discrete 𝔸 PUnit
  | .newlock => inferInstanceAs (Nominal 𝔸 𝔸)
  | .acquire => Nominal.discrete 𝔸 PUnit
  | .release => Nominal.discrete 𝔸 PUnit
  | .destroy => Nominal.discrete 𝔸 PUnit

/-- The argument of an action of a scheduler. -/
def SchKind.Arg : SchKind.{u} → Type u
  | .pick => ThrSet 𝔸
  | .fresh => PUnit
  | .abort => PUnit

/-- The result of an action of a scheduler. -/
def SchKind.Ret : SchKind.{u} → Type u
  | .pick => Thr 𝔸
  | .fresh => 𝔸
  | .abort => PEmpty

instance SchKind.instArg (k : SchKind.{u}) : Nominal 𝔸 (SchKind.Arg 𝔸 k) :=
  match k with
  | .pick => inferInstanceAs (Nominal 𝔸 (ThrSet 𝔸))
  | .fresh => Nominal.discrete 𝔸 PUnit
  | .abort => Nominal.discrete 𝔸 PUnit

instance SchKind.instRet (k : SchKind.{u}) : Nominal 𝔸 (SchKind.Ret 𝔸 k) :=
  match k with
  | .pick => inferInstanceAs (Nominal 𝔸 (Thr 𝔸))
  | .fresh => inferInstanceAs (Nominal 𝔸 𝔸)
  | .abort => Nominal.discrete 𝔸 PEmpty

variable (S : ActSig.{u}) [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

/-- The signature of thread trees: the actions of `S`, and the thread nodes. -/
def thrSig : ActSig.{u} where
  Kind := S.Kind ⊕ ThrKind.{u}
  Arg := Sum.elim S.Arg (ThrKind.Arg 𝔸)
  Ret := Sum.elim S.Ret (ThrKind.Ret 𝔸)

instance thrSig.instArg (k : (thrSig 𝔸 S).Kind) : Nominal 𝔸 ((thrSig 𝔸 S).Arg k) :=
  match k with
  | .inl k => inferInstanceAs (Nominal 𝔸 (S.Arg k))
  | .inr k => inferInstanceAs (Nominal 𝔸 (ThrKind.Arg 𝔸 k))

instance thrSig.instRet (k : (thrSig 𝔸 S).Kind) : Nominal 𝔸 ((thrSig 𝔸 S).Ret k) :=
  match k with
  | .inl k => inferInstanceAs (Nominal 𝔸 (S.Ret k))
  | .inr k => inferInstanceAs (Nominal 𝔸 (ThrKind.Ret 𝔸 k))

/-- The signature of a scheduled program: the actions of `S`, and those of the scheduler. -/
def schedSig : ActSig.{u} where
  Kind := S.Kind ⊕ SchKind.{u}
  Arg := Sum.elim S.Arg (SchKind.Arg 𝔸)
  Ret := Sum.elim S.Ret (SchKind.Ret 𝔸)

instance schedSig.instArg (k : (schedSig 𝔸 S).Kind) : Nominal 𝔸 ((schedSig 𝔸 S).Arg k) :=
  match k with
  | .inl k => inferInstanceAs (Nominal 𝔸 (S.Arg k))
  | .inr k => inferInstanceAs (Nominal 𝔸 (SchKind.Arg 𝔸 k))

instance schedSig.instRet (k : (schedSig 𝔸 S).Kind) : Nominal 𝔸 ((schedSig 𝔸 S).Ret k) :=
  match k with
  | .inl k => inferInstanceAs (Nominal 𝔸 (S.Ret k))
  | .inr k => inferInstanceAs (Nominal 𝔸 (SchKind.Ret 𝔸 k))

end Sig

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-- The outcomes of `pick E`: a thread of `E`, and the state as it was. -/
def pickSet (E : ThrSet 𝔸) (w : W) : Set (Res 𝔸 (Thr 𝔸 × W)) :=
  {o | ∃ i ∈ E.set, o = Res.mk ∅ (i, w)}

/-- The machine with the actions of a scheduler. -/
def withSched (M : Machine 𝔸 S W) : Machine 𝔸 (schedSig 𝔸 S) W where
  step a w :=
    match a with
    | ⟨.inl k, v⟩ => M.step ⟨k, v⟩ w
    | ⟨.inr .pick, E⟩ => some (pickSet E w)
    | ⟨.inr .fresh, _⟩ => some (newSet (𝔸 := 𝔸) w)
    | ⟨.inr .abort, _⟩ => none

end Machine

end SSA
