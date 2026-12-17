module

public import Silmaril.SSA.Krishnaswami.Thread.Held.Thms

/-! Independent Silmaril definitions for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §10.5, decision 78 at
`cca8a962e129308e1466db1fc2d63aa56455f8c2`. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

universe u
namespace SSA.NoStartRO

open Nom SepAlg
open scoped ProdAlg

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]

/-- A whole free lock can be destroyed to recover its deposit, possibly
by first exchanging it for a second whole free lock at the same name. -/
def Deposit (sem : F → Set (Part A W F)) (a : A) (R : F) (r : Part A W F) : Prop :=
  r ∈ sem R ∨ ∃ B, cell W a (LCell.full false B) ∈ sem R ∧ r ∈ sem B

/-- At ceiling zero, the parent cannot acquire or join. Reserve compatible
deposits for destruction in a frame. Check *all* whole cells of the combined
part, including cells inside deposits. The frame need not be a pool table. -/
def Reserved (sem : F → Set (Part A W F)) (p : Part A W F) : Prop :=
  ∃ (s : Finset A) (d : A → Part A W F) (r g z : Part A W F),
    BigJoin d s r ∧ Sub r g ∧ Join p g z ∧ NoHeld z ∧
      ∀ a R, z.2.2.1.val a = some (LCell.full false R) → a ∈ s ∧ Deposit sem a R (d a)

end SSA.NoStartRO
