module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunSafety.Thread.PoolLeR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeR.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

namespace LeR

/-- **The order carries validity on runs down** (decision 64; (H3)).  If `c ≤ c'` on runs at `p` and `c'` is
valid with `p` for `Post`, then `c` is.  That no run faults, that no other thread returns and that the
thread stops as it may are of `c` itself.  That a result is in `Post`: the environment that takes it
comes to a state that the pool of `c'` comes to as well.  `Post` does not tell apart two sets of
names known that both have `D` and the names of the result. -/
theorem validRuns (hW : NomSepAlg.W1 𝔸 W) {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hPost : ∀ (D₁ D₂ : Finset 𝔸) (e : X × Part 𝔸 W Fml), D ⊆ D₁ → D ⊆ D₂ → supp e ⊆ D₂ →
      e ∈ Post D₁ → e ∈ Post D₂)
    (h : LeR M sem Sp D c c' p) (hv : ValidRuns M sem Post Sp D c' p) :
    ValidRuns M sem Post Sp D c p :=
  proof_validRuns hW hPost h hv

end LeR

/-! ## Both ways -/

namespace EquivR

theorem refl (h : ValidRuns M sem (fun _ => Set.univ) Sp D c p) : EquivR M sem Sp D c c p :=
  ⟨LeR.refl h, LeR.refl h⟩

theorem symm (h : EquivR M sem Sp D c c' p) : EquivR M sem Sp D c' c p :=
  ⟨h.2, h.1⟩

theorem trans (h : EquivR M sem Sp D c c' p) (h' : EquivR M sem Sp D c' c'' p) :
    EquivR M sem Sp D c c'' p :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem mono (h : EquivR M sem Sp D c c' p) (hD : D ⊆ D') : EquivR M sem Sp D' c c' p :=
  ⟨h.1.mono hD, h.2.mono hD⟩

/-- **From the equality of `EquivSRev`**, with the fifth clause both ways. -/
theorem of_equivS (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) (h : EquivSRev M sem Sp D c c' p)
    (hst : ShowsStuckS M sem Sp D c c' p) (hst' : ShowsStuckS M sem Sp D c' c p) :
    EquivR M sem Sp D c c' p :=
  ⟨LeR.of_leS hSp h.1 hst, LeR.of_leS hSp h.2 hst'⟩

/-- **Equal trees have the same triples**, read on runs. -/
theorem validRuns_iff (hW : NomSepAlg.W1 𝔸 W) {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hPost : ∀ (D₁ D₂ : Finset 𝔸) (e : X × Part 𝔸 W Fml), D ⊆ D₁ → D ⊆ D₂ → supp e ⊆ D₂ →
      e ∈ Post D₁ → e ∈ Post D₂)
    (h : EquivR M sem Sp D c c' p) :
    ValidRuns M sem Post Sp D c p ↔ ValidRuns M sem Post Sp D c' p :=
  ⟨LeR.validRuns hW hPost h.2, LeR.validRuns hW hPost h.1⟩

end EquivR

end Pool

end SSA
