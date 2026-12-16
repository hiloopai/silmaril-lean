module

public import Silmaril.SSA.BaseObservations.Ghost.Defs
import Silmaril.Proofs.SSA.BaseObservations.Ghost

/-! Silmaril proofs for Neel Krishnaswami's λ_lab with assertions.
See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseObservations

open Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 W T : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : ActSig} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {El : T → Type} [∀ s, Nominal 𝔸 (El s)] {s : T}
  (M : Machine 𝔸 S W) (F : Fam 𝔸 (El s) W) {P : Set W} {Q : Set (El s × W)}
  {D : Finset 𝔸}

/-- The fresh-name test on the owned heap is necessary and sufficient in every frame. -/
theorem inhale_iff (hw : NomSepAlg.W1 𝔸 W) (hq : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (inhaleT S s F) P Q ↔ P ⊆ inhalePre F Q D :=
  Proofs.inhale_iff M F hw hq

/-- Determinate removal needs just one split whose remainder satisfies the postcondition. -/
theorem exhale_iff (hw : NomSepAlg.W1 𝔸 W) (hd : F.Determinate)
    (hq : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (exhaleT S s F) P Q ↔ P ⊆ exhalePre F Q :=
  Proofs.exhale_iff M F hw hd hq

/-- Functional observation needs one split. The postcondition sees the original heap. -/
theorem observe_iff (hw : NomSepAlg.W1 𝔸 W) (hf : F.Functional)
    (hq : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (observeT S s F) P Q ↔ P ⊆ observePre F Q :=
  Proofs.observe_iff M F hw hf hq

/-- A private result may always be represented away from a given public name. -/
theorem wand_strict (z : 𝔸) :
    let Q : Set (𝔸 × W) := {v | v.1 ≠ z}
    Supports ({z} : Set 𝔸) Q ∧
      inhalePre (names 𝔸 W) Q {z} = Set.univ ∧ wandPre (names 𝔸 W) Q = ∅ :=
  Proofs.wand_strict z

/-- Exact removal test even when the witness or remainder is ambiguous. -/
theorem exhale_framed (hw : NomSepAlg.W1 𝔸 W) (hq : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (exhaleT S s F) P Q ↔ P ⊆ framedPre false F Q D :=
  Proofs.exhale_framed M F hw hq

/-- Exact observation test without functionality. -/
theorem observe_framed (hw : NomSepAlg.W1 𝔸 W) (hq : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (observeT S s F) P Q ↔ P ⊆ framedPre true F Q D :=
  Proofs.observe_framed M F hw hq

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- With determinacy, every split gives the same witness and remainder. -/
theorem split_exhale (hd : F.Determinate) : splitPre false F Q = exhalePre F Q :=
  Proofs.split_exhale F hd

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- For observation, only the witness needs to be unique. -/
theorem split_observe (hf : F.Functional) : splitPre true F Q = observePre F Q :=
  Proofs.split_observe F hf

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Strict exactness of the existential resource and functionality of the witness. -/
theorem outputs_unique_iff {A : Type} [Nominal 𝔸 A] (R : Fam 𝔸 A W) :
    (outputs R).Subsingleton ↔ ({h | ∃ x, h ∈ R.sat x} : Set W).Subsingleton ∧ R.Functional :=
  Proofs.outputs_unique_iff R

/-- A unique compatible addition introduces no private names. -/
theorem inhale_singleton {A : Type} [Nominal 𝔸 A] {R : Fam 𝔸 A W} {x : A} {r g v : W}
    (hr : (outputs R).Subsingleton) (hx : (x, r) ∈ outputs R) (jr : Join r g v) :
    inhaleSet R g = {Res.mk ∅ (x, v)} :=
  Proofs.inhale_singleton hr hx jr

/-- Base §4.10 with no new names. For unit removal, determinacy is precision. Only the output must be strictly unique. -/
theorem replace_zero {t : T} (R : Fam 𝔸 (El t) W)
    (he : (M.withGhost El).Equivariant) (hi : (M.withGhost El).NoInvent)
    (hw : NomSepAlg.W1 𝔸 W) (hd : F.Determinate) (hr : (outputs R).Subsingleton)
    {c : Tree (ghostSig 𝔸 S El W).R (El t)}
    (hc : (M.withGhost El).TripleTotal c {h | ∃ x, h ∈ F.sat x} (outputs R))
    (hn : (M.withGhost El).Nb D c {h | ∃ x, h ∈ F.sat x}) :
    (M.withGhost El).Agree c ((exhaleT S s F).bind (fun _ => inhaleT S t R))
      {h | ∃ x, h ∈ F.sat x} :=
  Proofs.replace_zero M F R he hi hw hd hr hc hn

/-- The unrestricted wand always suffices. -/
theorem wand_sufficient : wandPre F Q ⊆ inhalePre F Q D :=
  fun _ h x p t hp hj _ => h x p hp t hj

/-- The ordinary wand is exact if no addition carries a private name. -/
theorem wand_exact (hf : ∀ x p, p ∈ F.sat x → supp (𝔸 := 𝔸) (x, p) ⊆ supp F) :
    inhalePre F Q D = wandPre F Q :=
  Set.Subset.antisymm (fun _ h x p hp t hj =>
    h x p t hp hj (by rw [Finset.sdiff_eq_empty_iff_subset.mpr (hf x p hp)]; exact disjoint_bot_left))
    (wand_sufficient F)

end SSA.BaseObservations
