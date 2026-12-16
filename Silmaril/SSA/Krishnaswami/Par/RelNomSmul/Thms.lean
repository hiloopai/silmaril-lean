module

public import Silmaril.SSA.Krishnaswami.Par.RelNom.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.RelNomSmul

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/RelNomSmul.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Agreement along frames with related ends, and names (notes/concurrent/model.md 5.8, 5.9)

`RelNom ρ s c c' h` of `Par/RelNom.lean` is told a set `s` of names that are known, and its
relation on results is told the names known at the two ends.  Here are the three laws of names.

* `RelNom.mono_exits`: a weaker relation on results, where it is asked only at the pairs of exits
  of the two trees beside one environment.  So the relation can be weakened with what is known of
  the exits of each tree: with safety, for the first segments of thread trees.
* `RelNom.smul`: agreement with related ends is carried by every permutation, with the relation
  on results seen through the permutation.
* `RelNom.forget`: names can be forgotten.  If `s` has the names of the two trees and of the part,
  an agreement that knows `s'` is one that knows `s`.  A run beside an environment that makes a
  name of `s'` is renamed, so the relation on results holds of the results after a permutation
  that fixes `s`, for a set of names that has the image of those known at the two ends.

These are the lemmas of this development on `RelNom` that open the runs along frames: the first
does not; the second carries what a tree shows by `AExits.transport`, `ACovers.transport`,
`ADivAt.transport` and `AInfs.transport`; the third by `AExits.rename`, `AExits.smul`,
`AExits.change`, and for the other three clauses as `RefNom.forget` does, by `ARuns.rename`,
`ACovers.back`, `ARuns.divAt_change`, `ADivAt.back` and `AInfs.change` of `Par/AlongNom.lean`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X']
  {ρ ρ' : Finset 𝔸 → X → X' → W → Prop} {s s' : Finset 𝔸} {c : Tree S.R X}
  {c' : Tree S.R X'} {h : W}

/-! ## A weaker relation, at the exits -/

theorem RelHalf.mono_exits (hr : M.RelHalf ρ s c c' h)
    (hρ : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h₁ : W) (q₁ : E.Q) (B' : Finset 𝔸) (x' : X'),
        M.AExits E D c h q B N x h₁ q₁ → M.AExits E D c' h q B' N x' h₁ q₁ →
        ρ (D ∪ N ∪ (B ∪ B')) x x' h₁ → ρ' (D ∪ N ∪ (B ∪ B')) x x' h₁) :
    M.RelHalf ρ' s c c' h :=
  RelHalf.proof_mono_exits hr hρ

/-- A weaker relation on results, asked at the pairs of exits of the two trees beside one
environment, at the same state of it and with the same part. -/
theorem RelNom.mono_exits (hr : M.RelNom ρ s c c' h)
    (hρ : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h₁ : W) (q₁ : E.Q) (B' : Finset 𝔸) (x' : X'),
        M.AExits E D c h q B N x h₁ q₁ → M.AExits E D c' h q B' N x' h₁ q₁ →
        ρ (D ∪ N ∪ (B ∪ B')) x x' h₁ → ρ' (D ∪ N ∪ (B ∪ B')) x x' h₁) :
    M.RelNom ρ' s c c' h :=
  RelNom.proof_mono_exits hr hρ

/-- One half of agreement with related ends is carried by every permutation.  A run of `π • c`
beside `E` is a run of `c` beside `E` seen through `π`. -/
theorem RelHalf.smul (hE : M.Equivariant) (π : FinPerm 𝔸) (hr : M.RelHalf ρ s c c' h) :
    M.RelHalf (fun G x x' h' =>
        ρ (G.map π⁻¹.toEmbedding) (π⁻¹ • x) (π⁻¹ • x') (π⁻¹ • h'))
      (s.map π.toEmbedding) (π • c) (π • c') (π • h) :=
  RelHalf.proof_smul hE π hr

/-- Agreement with related ends is carried by every permutation, with the relation on results
seen through the permutation. -/
theorem RelNom.smul (hE : M.Equivariant) (π : FinPerm 𝔸) (hr : M.RelNom ρ s c c' h) :
    M.RelNom (fun G x x' h' =>
        ρ (G.map π⁻¹.toEmbedding) (π⁻¹ • x) (π⁻¹ • x') (π⁻¹ • h'))
      (s.map π.toEmbedding) (π • c) (π • c') (π • h) :=
  ⟨hr.left.smul hE π, hr.right.smul hE π⟩

/-- One half of forgetting names. -/
theorem RelHalf.forget (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hr : M.RelHalf ρ s' c c' h) :
    M.RelHalf (fun G x x' h' => ∃ (π : FinPerm 𝔸) (G₁ : Finset 𝔸), (∀ a ∈ s, π a = a) ∧
        G.map π.toEmbedding ⊆ G₁ ∧ ρ G₁ (π • x) (π • x') (π • h')) s c c' h :=
  RelHalf.proof_forget hE hI hW hc hc' hh hr

/-- Names can be forgotten: an agreement with related ends that knows `s'` is one that knows `s`,
if `s` has the names of the two trees and of the part.  The relation on results holds after a
permutation that fixes `s`, for a set of names that has the image of those known at the two
ends. -/
theorem RelNom.forget (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hr : M.RelNom ρ s' c c' h) :
    M.RelNom (fun G x x' h' => ∃ (π : FinPerm 𝔸) (G₁ : Finset 𝔸), (∀ a ∈ s, π a = a) ∧
        G.map π.toEmbedding ⊆ G₁ ∧ ρ G₁ (π • x) (π • x') (π • h')) s c c' h :=
  ⟨hr.left.forget hE hI hW hc hc' hh, hr.right.forget hE hI hW hc' hc hh⟩

end Machine

end SSA
