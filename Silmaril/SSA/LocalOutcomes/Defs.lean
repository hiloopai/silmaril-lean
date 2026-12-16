module

public import Silmaril.SSA.Krishnaswami.Run.Agree.Thms

/-!
# Local outcomes

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-theory.md` §6.4 (M12).
New formalization on the original run semantics. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine

universe u

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Every representative avoiding the frame can be joined to it. -/
def Fits (O : Set (Option (Res 𝔸 (X × W)))) (g : W) : Prop :=
  ∀ B x h, some (Res.mk B (x, h)) ∈ O → Disjoint B (supp g) → ∃ w, Join h g w

/-- Add a frame to exits modulo name restriction. Preserve possible divergence. -/
def tensor (O : Set (Option (Res 𝔸 (X × W)))) (g : W) : Set (Option (Res 𝔸 (X × W))) :=
  {t | match t with
  | none => none ∈ O
  | some o => ∃ B x h w, some (Res.mk B (x, h)) ∈ O ∧ Disjoint B (supp g) ∧
      Join h g w ∧ o = Res.mk B (x, w)}

/-- M12 at a single owned state. Outer `none` (fault) is excluded. -/
def Framed (M : Machine 𝔸 S W) (c : Tree S.R X) (h : W) : Prop :=
  ∃ O, M.out c h = some O ∧ ∀ g w, Join h g w →
    Fits O g ∧ M.out c w = some (tensor O g)

/-- An equivalent operational presentation. The source and target frames may be
exchanged, so neither exits nor divergence may be lost or introduced. -/
structure LocalAt (M : Machine 𝔸 S W) (c : Tree S.R X) (h : W) : Prop where
  safe : ∀ {g w}, Join h g w → ¬ M.Faults c w
  exits : ∀ {g w k v o}, Join h g w → Join h k v → M.ExitsTo c w o →
    ∃ B x h' w' v', o = Res.mk B (x, w') ∧ Disjoint B (supp g ∪ supp k) ∧
      Join h' g w' ∧ Join h' k v' ∧ M.ExitsTo c v (Res.mk B (x, v'))
  div : ∀ {g w k v}, Join h g w → Join h k v → M.Diverges c w → M.Diverges c v

/-- Pointwise locality on a precondition. -/
def Local (M : Machine 𝔸 S W) (c : Tree S.R X) (P : Set W) : Prop :=
  ∀ h ∈ P, LocalAt M c h

end SSA.LocalOutcomes
