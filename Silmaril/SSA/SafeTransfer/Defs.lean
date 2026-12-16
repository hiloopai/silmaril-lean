module

public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotNames.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotLaws.Thms

/-!
# Safety transfer for Neel Krishnaswami's SSA trees

New definitions for K3f, h and i of *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`, `notes/concurrent/theorems.md`.
The machine, its framed steps and all safety judgments come from Krishnaswami's
pinned development. See the [guide](README.md) and `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

/-- The known names, residual base tree and owned part. The frame can change between steps. -/
abbrev FramedConfig (𝔸 : Type u) (S : ActSig.{u}) (W X : Type u) :=
  Finset 𝔸 × Tree S.R X × W

/-- A real step in some frame, keeping that frame and avoiding the known names.
The successor is on the left, as in `Acc`. -/
def FramedNext (y x : FramedConfig 𝔸 S W X) : Prop :=
  ∃ g w B N w', Join x.2.2 g w ∧ M.StepN x.2.1 w B N y.2.1 w' ∧ Disjoint B x.1 ∧
    Join y.2.2 g w' ∧ y.1 = x.1 ∪ supp w ∪ N

/-- The two local requirements of total thread safety beyond base safety.
Absence of faults is already part of `Safe {emp}`. -/
def FramedLive (x : FramedConfig 𝔸 S W X) : Prop :=
  x.2.1 ≠ ⊥ ∧ ∀ a κ, x.2.1 = Tree.node a κ → ∀ g w, Join x.2.2 g w → M.step a w ≠ some ∅

/-- Accessibility with local progress at every reachable configuration.
For `tot = False` only accessibility remains. -/
inductive FramedProgress (tot : Prop) : FramedConfig 𝔸 S W X → Prop
  | intro {x} (live : tot → M.FramedLive x)
      (next : ∀ y, M.FramedNext y x → FramedProgress tot y) : FramedProgress tot x

variable {Fml : Type u} [Nominal 𝔸 Fml]

/-- The exit contract of the base embedding. Lockset and tokens are unchanged. -/
def framedPost (Q : Finset 𝔸 → Set (X × W)) (τ : Tok 𝔸 Fml) (O : Finset ℕ) : PostT 𝔸 W Fml X :=
  fun O' D' => {y | O' = O ∧ y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'}

/-- One-way transport of a name- and lockset-indexed postcondition. -/
def MovesPost {Y : Type u} [MulAction (FinPerm 𝔸) Y] (π : FinPerm 𝔸)
    (Q Q' : Finset ℕ → Finset 𝔸 → Set Y) : Prop :=
  ∀ O D y, y ∈ Q O D → π • y ∈ Q' O (D.map π.toEmbedding)

/-- Rename the resources and results and read the original postcondition
at the inverse image of the known names. The lockset stays fixed. -/
def permutePost {Y : Type u} [MulAction (FinPerm 𝔸) Y] (π : FinPerm 𝔸)
    (Q : Finset ℕ → Finset 𝔸 → Set Y) : Finset ℕ → Finset 𝔸 → Set Y :=
  fun O D => π • Q O (D.map π⁻¹.toEmbedding)

/-- Sufficient support bounds for forgetting names. Check only the types of
allocations present in the tree using `Acts`. A lock invariant may name its
owned resources. No other operation constrains the formula language. -/
def SupportedChoice (sem : Fml → Set (Part 𝔸 W Fml)) (a : (thrSig 𝔸 S).Act) : Prop :=
  match a.kind with
  | .inr .fork => ∀ φ : Fml, supp (𝔸 := 𝔸) φ = ∅
  | .inr .newlock => ∀ φ p, p ∈ sem φ → supp (𝔸 := 𝔸) φ ⊆ supp p
  | _ => True

end SSA.Machine
