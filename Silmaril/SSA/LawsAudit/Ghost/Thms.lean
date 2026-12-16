module

public import Silmaril.SSA.Krishnaswami.Ghost.Triples.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostOnly.Thms
public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Term.Thms
public import Silmaril.SSA.AssertionPowerset.Framed.Thms
import Silmaril.Proofs.SSA.LawsAudit.Ghost.Thms

/-!
# Weakest preconditions for nominal ghost steps

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md` §3.8.
See `NOTICES/KrishnaswamiSSA`. The renaming argument follows his `inhaleSet_rep`.
We test arbitrary finitely supported posts against the original framed triples.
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

/-- Test extensions of the owned part alone. Names brought in privately must
avoid the input and a support of the post. There is no nonemptiness test. -/
theorem inhale_iff (hw : NomSepAlg.W1 𝔸 W) (hs : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (inhaleT S j F) P Q ↔
      ∀ h ∈ P, ∀ x p z, p ∈ F.sat x → Join h p z →
        Disjoint (supp (𝔸 := 𝔸) (x, p) \ supp F) (supp h ∪ D) → (x, z) ∈ Q :=
  Proofs.inhale_iff hw hs

/-- The ordinary separating implication is sufficient. -/
theorem inhale_of_wand (hw : NomSepAlg.W1 𝔸 W) (hs : Supports (↑D : Set 𝔸) Q)
    (h : ∀ x, P ⊆ wand (F.sat x) {w | (x, w) ∈ Q}) :
    (M.withGhost El).Triple (inhaleT S j F) P Q :=
  Proofs.inhale_of_wand hw hs h

/-- On Krishnaswami's standard heap, inhaling a location and no resource
can guarantee that the result differs from a given name. The wand fails
even with empty input, by testing that very name. -/
theorem wand_not_necessary (k : 𝔸) :
    let I := Std.model 𝔸
    let F := (Ref.Assn.emp : Ref.Assn I [.base .loc]).fam PUnit.unit
    let Q := {v : 𝔸 × Heap 𝔸 | v.1 ≠ k}
    I.M.Triple (I.inhale (.base .loc) F) {emp} Q ∧
      (∀ w, (inhaleSet F w).Nonempty) ∧ emp ∉ wand (F.sat k) {w | (k, w) ∈ Q} :=
  Proofs.wand_not_necessary k

/-- Determinate exhale tests the remainder at the unique witness. -/
theorem exhale_iff (hw : NomSepAlg.W1 𝔸 W) (hd : F.Determinate)
    (hs : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (exhaleT S j F) P Q ↔
      ∀ h ∈ P, ∃ x, h ∈ star (F.sat x) {r | (x, r) ∈ Q} :=
  Proofs.exhale_iff hw hd hs

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The existential exhale test equals existence plus absence of a bad split. -/
theorem exhale_test (hd : F.Determinate) (h : W) :
    (∃ x, h ∈ star (F.sat x) {r | (x, r) ∈ Q}) ↔
      (∃ x, h ∈ star (F.sat x) Set.univ) ∧ ∀ x, h ∉ star (F.sat x) {r | (x, r) ∉ Q} :=
  Proofs.exhale_test hd h

/-- Functional observation tests the original state and requires a witness. -/
theorem observe_iff (hw : NomSepAlg.W1 𝔸 W) (hf : F.Functional)
    (hs : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (observeT S j F) P Q ↔
      ∀ h ∈ P, (∃ x, h ∈ star (F.sat x) Set.univ) ∧
        ∀ x, h ∈ star (F.sat x) Set.univ → (x, h) ∈ Q :=
  Proofs.observe_iff hw hf hs

end SSA.LawsAudit.Ghost
