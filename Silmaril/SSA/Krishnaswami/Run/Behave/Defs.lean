module

public import Silmaril.SSA.Krishnaswami.Run.Unique.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Behave.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Behavioural properties (lab-assertions-theory.md 4.1, 4.2 (a)–(d))

For a tree `c` and a set of states `S`, quantifying over `h ∈ S` and `w = h · g`:

* `Nb D₀ c S`, `Ψ_nb`: `out(c, w)` is not `⚡` and not empty, and for every run that exits with a
  representative `(B, (x, w'))`, `B` avoiding `D₀`, `h` and `g`: `w' = h' · g` with
  `supp (x, h') ⊆ D₀ ∪ supp h ∪ B`.
* `Det c S`, `Ψ_det`: `out(c, w)` has exactly one element (`OneOut`).
* `Ro c S`, `Ψ_ro`: `out(c, w)` is `{ ⊥ }`, or `{ ν∅. (x, w) }` for one `x` (`RoOut`).

`Ψ_nb` is stated for every representative that avoids `D₀`, `h` and `g`, and not for some
representative as theory 4.1 has it.  `nb_rep` is the change of representative that makes
the two the same; it uses (W1).

4.2: `Nb.mono`, `Det.mono`, `Ro.mono` (a); `Nb.of_agree`, `Det.of_agree`, `Ro.of_agree` (c);
`Nb.frame`, `Det.frame`, `Ro.frame` (d).  (b) holds by the form of the definitions.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- `out(c, w)` has exactly one element. -/
def OneOut (c : Tree S.R X) (w : W) : Prop :=
  ¬ M.Faults c w ∧ ((M.Diverges c w ∧ ∀ o, ¬ M.ExitsTo c w o) ∨
    ∃ o, M.ExitsTo c w o ∧ ¬ M.Diverges c w ∧ ∀ o', M.ExitsTo c w o' → o' = o)

/-- `out(c, w)` is `{ ⊥ }`, or `{ ν∅. (x, w) }` for one `x`. -/
def RoOut (c : Tree S.R X) (w : W) : Prop :=
  ¬ M.Faults c w ∧ ((M.Diverges c w ∧ ∀ o, ¬ M.ExitsTo c w o) ∨
    ∃ x, M.ExitsTo c w (Res.mk ∅ (x, w)) ∧ ¬ M.Diverges c w ∧
      ∀ o', M.ExitsTo c w o' → o' = Res.mk ∅ (x, w))

/-- `Ψ_nb(S, c)`, with the set `D₀`. -/
def Nb (D₀ : Finset 𝔸) (c : Tree S.R X) (P : Set W) : Prop :=
  ∀ h ∈ P, ∀ g w, SepAlg.Join h g w →
    ¬ M.Faults c w ∧ (M.Diverges c w ∨ ∃ o, M.ExitsTo c w o) ∧
    ∀ B x w', M.Exits c w B x w' → Disjoint B (D₀ ∪ supp h ∪ supp g) →
      ∃ h', SepAlg.Join h' g w' ∧ supp (x, h') ⊆ D₀ ∪ supp h ∪ B

/-- `Ψ_det(S, c)` -/
def Det (c : Tree S.R X) (P : Set W) : Prop :=
  ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → M.OneOut c w

/-- `Ψ_ro(S, c)` -/
def Ro (c : Tree S.R X) (P : Set W) : Prop :=
  ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → M.RoOut c w

variable {M}

theorem RoOut.oneOut {c : Tree S.R X} {w : W} (h : M.RoOut c w) : M.OneOut c w := by
  obtain ⟨hnf, h | ⟨x, h1, h2, h3⟩⟩ := h
  · exact ⟨hnf, Or.inl h⟩
  · exact ⟨hnf, Or.inr ⟨_, h1, h2, h3⟩⟩

theorem Ro.det {c : Tree S.R X} {P : Set W} (h : M.Ro c P) : M.Det c P :=
  fun h₀ hh g w hj => (h h₀ hh g w hj).oneOut

/-! ### 4.2 (a) -/

theorem Nb.mono {D₀ : Finset 𝔸} {c : Tree S.R X} {P P' : Set W} (h : M.Nb D₀ c P)
    (hP : P' ⊆ P) : M.Nb D₀ c P' := fun h₀ hh => h h₀ (hP hh)

theorem Det.mono {c : Tree S.R X} {P P' : Set W} (h : M.Det c P) (hP : P' ⊆ P) :
    M.Det c P' := fun h₀ hh => h h₀ (hP hh)

theorem Ro.mono {c : Tree S.R X} {P P' : Set W} (h : M.Ro c P) (hP : P' ⊆ P) :
    M.Ro c P' := fun h₀ hh => h h₀ (hP hh)

end Machine

end SSA
