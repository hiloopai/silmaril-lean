module

public import Silmaril.SSA.Krishnaswami.Par.Ghost.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Ghost

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Ghost.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Sets

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem orFault_ne_none {β : Type*} {O : Set β} (h : orFault O ≠ none) : O.Nonempty :=
  proof_orFault_ne_none h

/-- A representative that is equal to one with no private name. -/
theorem res_eq_empty {B : Finset 𝔸} {y y₀ : A} (h : Res.mk B y = Res.mk ∅ y₀)
    (hB : B ⊆ supp y) : y = y₀ ∧ B = ∅ :=
  proof_res_eq_empty h hB

/-- An outcome of an inhale from `h · g`: the heap that was added, and the part after it. -/
theorem inhaleSet_frame (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} {h g w : W} (hj : Join h g w)
    {B : Finset 𝔸} {b : A} {w' : W} (hmem : Res.mk B (b, w') ∈ inhaleSet 𝓟 w)
    (hdP : Disjoint B (supp 𝓟)) (hdw : Disjoint B (supp w)) :
    ∃ p h', p ∈ 𝓟.sat b ∧ Join h p h' ∧ Join h' g w' ∧ supp (𝔸 := 𝔸) (b, p) \ supp 𝓟 ⊆ B :=
  proof_inhaleSet_frame hW1 hj hmem hdP hdw

/-- An outcome of `new`: the state is unchanged, and the name is private. -/
theorem newSet_frame {w : W} {B : Finset 𝔸} {b : 𝔸} {w' : W}
    (hmem : Res.mk B (b, w') ∈ newSet w) (hdw : Disjoint B (supp w)) : w' = w ∧ b ∈ B :=
  proof_newSet_frame hmem hdw

end Sets

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

/-- An `inhale` may be moved to a frame in which its result is defined. -/
theorem persAct_inhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} (𝓟 : Fam 𝔸 (El s) W) :
    (M₀.withGhost El).PersAct
      (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.inhale s)) 𝓟) :=
  proof_persAct_inhale hW1 𝓟

/-- `new` is local. -/
theorem localAct_new (hW1 : NomSepAlg.W1 𝔸 W) :
    (M₀.withGhost El).LocalAct
      (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr .new) PUnit.unit) :=
  proof_localAct_new hW1

/-- An `exhale` of a determinate family is local. -/
theorem localAct_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hdet : 𝓟.Determinate) :
    (M₀.withGhost El).LocalAct
      (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.exhale s)) 𝓟) :=
  proof_localAct_exhale hW1 hdet

/-- An `observe` of a functional family is local. -/
theorem localAct_observe (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hfun : 𝓟.Functional) :
    (M₀.withGhost El).LocalAct
      (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.observe s)) 𝓟) :=
  proof_localAct_observe hW1 hfun

/-- An action of `M₀` that is local is local in the machine with ghost steps. -/
theorem localAct_base {a : S₀.Act} (ha : M₀.LocalAct a) :
    (M₀.withGhost El).LocalAct
      (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inl a.kind) a.arg) :=
  proof_localAct_base ha

theorem GLocal.localAct (hW1 : NomSepAlg.W1 𝔸 W) {a : (ghostSig 𝔸 S₀ El W).Act}
    (h : GLocal El M₀ a) : (M₀.withGhost El).LocalAct a :=
  GLocal.proof_localAct hW1 h

theorem GAct.persAct (hW1 : NomSepAlg.W1 𝔸 W) {a : (ghostSig 𝔸 S₀ El W).Act}
    (h : GAct El M₀ a) : (M₀.withGhost El).PersAct a := by
  cases h with
  | loc h => exact (h.localAct hW1).persAct
  | inhale 𝓟 => exact persAct_inhale hW1 𝓟

variable {X : Type u} [Nominal 𝔸 X]

/-- A tree of the machine with ghost steps, from a part from which it does not fault. -/
theorem withGhost_persInv (hW1 : NomSepAlg.W1 𝔸 W) :
    (M₀.withGhost El).PersInv (fun (c : Tree (ghostSig 𝔸 S₀ El W).R X) (h : W) =>
      Acts (GAct El M₀) c ∧ ¬ (M₀.withGhost El).Faults c h) :=
  persInv_acts hW1 fun _ ha => ha.persAct hW1

/-- The same for a tree without `inhale`: it is local. -/
theorem withGhost_localInv (hW1 : NomSepAlg.W1 𝔸 W) :
    (M₀.withGhost El).LocalInv (fun (c : Tree (ghostSig 𝔸 S₀ El W).R X) (h : W) =>
      Acts (GLocal El M₀) c ∧ ¬ (M₀.withGhost El).Faults c h) :=
  localInv_acts hW1 fun _ ha => ha.localAct hW1

end Machine

end SSA
