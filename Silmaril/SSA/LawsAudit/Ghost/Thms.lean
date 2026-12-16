module

public import Silmaril.SSA.Krishnaswami.Ghost.Triples.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Mach.Thms
public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Term.Thms
public import Silmaril.SSA.BaseObservations.Ghost.Thms
import Silmaril.Proofs.SSA.LawsAudit.Ghost.Thms

/-!
# Weakest preconditions for nominal ghost steps

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md` §3.8.
See `NOTICES/KrishnaswamiSSA`. We lift Silmaril’s `BaseObservations`
tests to the concurrent machine, including the impossible input.
-/

public section

namespace SSA.LawsAudit.Ghost

open Nom SepAlg
open scoped Pointwise
open Silmaril.SSA.AssertionPowerset (wand)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  {J : Type} {El : J → Type} {W : Type}
  [∀ j, Nominal 𝔸 (El j)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {j : J} {F : Fam 𝔸 (El j) W}
  {P : Set W} {Q : Set (El j × W)} {D : Finset 𝔸}

open Machine in
/-- The single-step tests also apply to the restricted concurrent machine.
Inhale is admitted unconditionally, exhale under determinacy and observe under functionality. -/
theorem admitted {a : (ghostSig 𝔸 S El W).Act} (ha : TStep 𝔸 S El W a)
    (Q : Set ((ghostSig 𝔸 S El W).R a × W)) :
    (M.withGhostT El).Triple (Tree.op a) P Q ↔
      (M.withGhost El).Triple (Tree.op a) P Q :=
  Proofs.admitted ha Q

/-- Test compatible additions whose private names avoid the input and
a support of the post. There is no nonemptiness test. -/
theorem inhale_iff (hw : NomSepAlg.W1 𝔸 W) (hs : Supports (↑D : Set 𝔸) Q) :
    (M.withGhostT El).Triple (inhaleT S j F) P Q ↔ P ⊆ BaseObservations.inhalePre F Q D :=
  Proofs.inhale_iff hw hs

/-- The split test requires existence and excludes every bad remainder.
Any one inhabited input forces global determinacy. -/
theorem exhale_iff (hw : NomSepAlg.W1 𝔸 W) (hs : Supports (↑D : Set 𝔸) Q) :
    (M.withGhostT El).Triple (exhaleT S j F) P Q ↔
      (P.Nonempty → F.Determinate) ∧ P ⊆ BaseObservations.splitPre false F Q :=
  Proofs.exhale_iff hw hs

/-- Test the original state for every matching witness. An inhabited
input forces global functionality. -/
theorem observe_iff (hw : NomSepAlg.W1 𝔸 W) (hs : Supports (↑D : Set 𝔸) Q) :
    (M.withGhostT El).Triple (observeT S j F) P Q ↔
      (P.Nonempty → F.Functional) ∧ P ⊆ BaseObservations.splitPre true F Q :=
  Proofs.observe_iff hw hs

/-- On the concurrent standard heap, an available location-valued inhale
can avoid any particular name, whereas the ordinary wand tests it. -/
theorem wand_not_necessary (k : 𝔸) :
    let I := Std.model 𝔸
    let F := (Ref.Assn.emp : Ref.Assn I [.base .loc]).fam PUnit.unit
    let Q := {v : 𝔸 × Heap 𝔸 | v.1 ≠ k}
    I.Mt.Triple (I.inhale (.base .loc) F) {emp} Q ∧
      (∀ w, (inhaleSet F w).Nonempty) ∧ emp ∉ wand (F.sat k) {w | (k, w) ∈ Q} :=
  Proofs.wand_not_necessary k

end SSA.LawsAudit.Ghost
