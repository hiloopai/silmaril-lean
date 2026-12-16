module

public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Safety.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Compatibility.Safety.Bridge
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Compatibility.Safety.Release

/-!
# Comparing Neel Krishnaswami's two safety relations

These are new Silmaril results about `Thread/Parts.lean`, `Thread/PartsTot.lean`
and `Thread/TEq.lean` in [ssa-v2](https://github.com/neel-krishnaswami/ssa-v2).
The names without a suffix refer to `80df7eaef18731316a51ccf036a32b6eb662b033`.
At `dc2923236a7349a66e9b3a9670d6590f23c112b5` the release clause also
requires precision of the formula on the held cell. We use the suffix `Rev`
for the relations that depend on this change.

* `toPinned` forgets the extra test. For total safety it preserves each ordinal
  stage, for either choice of mode.
* `iff_pinned` assumes every formula is precise. The local converse needs
  precision only of locks in the current part and parts that formulas supply.
  For thread equality this local argument also uses `NoInvent` and `W1` to
  track parts at segment ends. Neither converse asks for monotone posts.
* `releaseThenStop_separates_safety` and `releaseThenStop_separates_tEq` show
  that the unrestricted converses fail. Even a continuation that accepts every
  resulting part cannot discharge the revised precision test for a formula
  interpreted as the full set of parts.
-/

public section

universe u

namespace SSA.Machine

open Nom
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

section Partial

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {R : SafeRelD 𝔸 S W Fml X}

theorem SafeDFRev.toPinned (h : M.SafeDFRev sem R Q Sp D c p) :
    M.SafeDF sem R Q Sp D c p :=
  Proofs.Safety.stepDF h

/-- With the continuation relation fixed, only the current part matters. -/
theorem SafeDF.toRevised (h : M.SafeDF sem R Q Sp D c p) (hL : LocksPrecise sem p) :
    M.SafeDFRev sem R Q Sp D c p :=
  Proofs.Safety.stepDFRev h hL

theorem SafeDFRev.iff_pinned_of_locksPrecise (hL : LocksPrecise sem p) :
    M.SafeDFRev sem R Q Sp D c p ↔ M.SafeDF sem R Q Sp D c p :=
  ⟨SafeDFRev.toPinned, fun h => h.toRevised hL⟩

theorem SafeDRev.toPinned (h : M.SafeDRev sem Q Sp D c p) :
    M.SafeD sem Q Sp D c p :=
  let ⟨R, hr, step⟩ := h
  ⟨R, hr, fun _ _ _ _ _ hx => (step _ _ _ _ _ hx).toPinned⟩

theorem SafeD.toRevised (h : M.SafeD sem Q Sp D c p)
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.SafeDRev sem Q Sp D c p :=
  Proofs.Safety.safeDRev h hsem hL

theorem SafeDRev.iff_pinned_of_locksPrecise
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.SafeDRev sem Q Sp D c p ↔ M.SafeD sem Q Sp D c p :=
  ⟨SafeDRev.toPinned, fun h => h.toRevised hsem hL⟩

theorem SafeDRev.iff_pinned (hP : ∀ φ, Precise sem φ) :
    M.SafeDRev sem Q Sp D c p ↔ M.SafeD sem Q Sp D c p :=
  iff_pinned_of_locksPrecise (fun _ _ _ _ _ _ => hP _) (fun _ _ _ => hP _)

end Partial

section Total

variable {tot : Prop} {lvl : Fml → ℕ} {α : Ordinal.{u}} {m : WithTop ℕ} {O : Finset ℕ}
  {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {R : SafeRelDT 𝔸 S W Fml X}

theorem SafeDTFRev.toPinned (h : M.SafeDTFRev tot sem lvl R Q Sp D c p m O) :
    M.SafeDTF tot sem lvl R Q Sp D c p m O :=
  Proofs.Safety.stepDTF h

/-- With the continuation relation fixed, only the current part matters. -/
theorem SafeDTF.toRevised (h : M.SafeDTF tot sem lvl R Q Sp D c p m O) (hL : LocksPrecise sem p) :
    M.SafeDTFRev tot sem lvl R Q Sp D c p m O :=
  Proofs.Safety.stepDTFRev h hL

theorem SafeDTFRev.iff_pinned_of_locksPrecise (hL : LocksPrecise sem p) :
    M.SafeDTFRev tot sem lvl R Q Sp D c p m O ↔ M.SafeDTF tot sem lvl R Q Sp D c p m O :=
  ⟨SafeDTFRev.toPinned, fun h => h.toRevised hL⟩

/-- No increase in the ordinal bound is needed. -/
theorem SafeDTORev.toPinned (h : M.SafeDTORev tot sem lvl α Q Sp D c p m O) :
    M.SafeDTO tot sem lvl α Q Sp D c p m O :=
  Proofs.Safety.stageDTO h

theorem SafeDTO.toRevised (h : M.SafeDTO tot sem lvl α Q Sp D c p m O)
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.SafeDTORev tot sem lvl α Q Sp D c p m O :=
  Proofs.Safety.stageDTORev h hsem hL

theorem SafeDTORev.iff_pinned_of_locksPrecise
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.SafeDTORev tot sem lvl α Q Sp D c p m O ↔ M.SafeDTO tot sem lvl α Q Sp D c p m O :=
  ⟨SafeDTORev.toPinned, fun h => h.toRevised hsem hL⟩

theorem SafeDTORev.iff_pinned (hP : ∀ φ, Precise sem φ) :
    M.SafeDTORev tot sem lvl α Q Sp D c p m O ↔ M.SafeDTO tot sem lvl α Q Sp D c p m O :=
  iff_pinned_of_locksPrecise (fun _ _ _ _ _ _ => hP _) (fun _ _ _ => hP _)

theorem SafeDTotRev.toPinned (h : M.SafeDTotRev tot sem lvl Q Sp D c p m O) :
    M.SafeDTot tot sem lvl Q Sp D c p m O :=
  let ⟨α, hs⟩ := h
  ⟨α, hs.toPinned⟩

theorem SafeDTot.toRevised (h : M.SafeDTot tot sem lvl Q Sp D c p m O)
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.SafeDTotRev tot sem lvl Q Sp D c p m O :=
  let ⟨α, hs⟩ := h
  ⟨α, hs.toRevised hsem hL⟩

theorem SafeDTotRev.iff_pinned_of_locksPrecise
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.SafeDTotRev tot sem lvl Q Sp D c p m O ↔ M.SafeDTot tot sem lvl Q Sp D c p m O :=
  ⟨SafeDTotRev.toPinned, fun h => h.toRevised hsem hL⟩

theorem SafeDTotRev.iff_pinned (hP : ∀ φ, Precise sem φ) :
    M.SafeDTotRev tot sem lvl Q Sp D c p m O ↔ M.SafeDTot tot sem lvl Q Sp D c p m O :=
  iff_pinned_of_locksPrecise (fun _ _ _ _ _ _ => hP _) (fun _ _ _ => hP _)

end Total

section Equality

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {R : TEqRel 𝔸 S W Fml X}

theorem TEqFRev.toPinned (h : M.TEqFRev sem R Q Sp D c c' p) :
    M.TEqF sem R Q Sp D c c' p :=
  ⟨h.part, h.safe.toPinned, h.safe'.toPinned, h.seg⟩

theorem TEqF.toRevised (h : M.TEqF sem R Q Sp D c c' p)
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.TEqFRev sem R Q Sp D c c' p :=
  ⟨h.part, h.safe.toRevised hsem hL, h.safe'.toRevised hsem hL, h.seg⟩

theorem TEqFRev.iff_pinned_of_locksPrecise
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.TEqFRev sem R Q Sp D c c' p ↔ M.TEqF sem R Q Sp D c c' p :=
  ⟨TEqFRev.toPinned, fun h => h.toRevised hsem hL⟩

theorem TEqFRev.iff_pinned (hP : ∀ φ, Precise sem φ) :
    M.TEqFRev sem R Q Sp D c c' p ↔ M.TEqF sem R Q Sp D c c' p :=
  iff_pinned_of_locksPrecise (fun _ _ _ _ _ _ => hP _) (fun _ _ _ => hP _)

theorem TEqRev.toPinned (h : M.TEqRev sem Q Sp D c c' p) :
    M.TEq sem Q Sp D c c' p :=
  let ⟨R, hr, step⟩ := h
  ⟨R, hr, fun _ _ _ _ _ _ hx => (step _ _ _ _ _ _ hx).toPinned⟩

theorem TEq.toRevised (h : M.TEq sem Q Sp D c c' p)
    (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.TEqRev sem Q Sp D c c' p :=
  Proofs.Safety.eqRev h hI hW hsem hL

theorem TEqRev.iff_pinned_of_locksPrecise
    (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hL : LocksPrecise sem p) :
    M.TEqRev sem Q Sp D c c' p ↔ M.TEq sem Q Sp D c c' p :=
  ⟨TEqRev.toPinned, fun h => h.toRevised hI hW hsem hL⟩

/-- Uniform precision gives equality of the relations without a machine premise. -/
theorem TEqRev.iff_pinned (hP : ∀ φ, Precise sem φ) :
    M.TEqRev sem Q Sp D c c' p ↔ M.TEq sem Q Sp D c c' p :=
  ⟨TEqRev.toPinned, fun ⟨R, hr, step⟩ => ⟨R, hr, fun _ _ _ _ _ _ hx =>
    (TEqFRev.iff_pinned hP).2 (step _ _ _ _ _ _ hx)⟩⟩

end Equality

/-! ## Strictness at release -/

variable (M X)

/-- The pinned relations admit this finite computation even in total mode. -/
theorem releaseThenStop_separates_safety (ℓ : 𝔸) (φ : Fml) (lvl : Fml → ℕ) :
    let p := cell W ℓ (LCell.full true φ)
    let D := supp (𝔸 := 𝔸) p
    let c := releaseThenStop Fml S X ℓ
    let sem := fun _ => Set.univ
    M.SafeD sem (fun _ => ∅) (fun _ => Set.univ) D c p ∧
      ¬ M.SafeDRev sem (fun _ => ∅) (fun _ => Set.univ) D c p ∧
      M.SafeDTot True sem lvl (fun _ _ => ∅) (fun _ _ => Set.univ) D c p ⊤ {lvl φ} ∧
      ¬ M.SafeDTotRev True sem lvl (fun _ _ => ∅) (fun _ _ => Set.univ) D c p ⊤ {lvl φ} :=
  Proofs.Safety.releaseSafety M X ℓ φ lvl

/-- The pinned equality relates the computation to itself. Revised safety excludes it. -/
theorem releaseThenStop_separates_tEq (hW : NomSepAlg.W1 𝔸 W) (ℓ : 𝔸) (φ : Fml) :
    let p := cell W ℓ (LCell.full true φ)
    let D := supp (𝔸 := 𝔸) p
    let c := releaseThenStop Fml S X ℓ
    let sem := fun _ => Set.univ
    M.TEq sem (fun _ => ∅) (fun _ => Set.univ) D c c p ∧
      ¬ M.TEqRev sem (fun _ => ∅) (fun _ => Set.univ) D c c p :=
  Proofs.Safety.releaseTEq M X hW ℓ φ

end SSA.Machine
