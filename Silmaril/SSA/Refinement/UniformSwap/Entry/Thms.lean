module

public import Silmaril.SSA.Refinement.UniformSwap.Entry.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Entry

/-!
# Finite fresh reserves from transpositions

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-- A private swap preserves the invariant and projected input at the same part. -/
theorem Square.swap_entry (H : Square M sem J J' sd c c' τ) {x : A} {p : Part 𝔸 W Fml}
    (hx : (x, p) ∈ J) {D : Finset 𝔸} (hd : sd ∪ supp x ∪ supp p ⊆ D) {a b : 𝔸}
    (ha : a ∉ sd ∪ supp (τ x) ∪ supp p) (hb : b ∉ D) :
    let y := FinPerm.swap a b • x
    (y, p) ∈ J ∧ τ y = τ x ∧ supp y ⊆ insert b ((supp x).erase a) :=
  Proofs.swap_entry H hx hd ha hb

/-- A single-source test admitting a fresh replacement whenever it
accepts admits an entire reserve, even in a pool with live siblings. -/
theorem Square.reserve_at (H : Square M sem J J' sd c c' τ) (step : NoIsolation M sem J sd c τ)
    {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q} {t : 𝔸} {z : Signal}
    {x : A} {p : Part 𝔸 W Fml} (hx : (x, p) ∈ J) {D : Finset 𝔸} (hd : sd ∪ supp x ∪ supp p ⊆ D)
    {σ : Cfg 𝔸 S W Fml Y} (known : Known E D σ q) (good : GoodRev M sem D σ (E.part q))
    (ready : σ.pool.val t = some (Tree.dagger c x, p)) (ok : z.holds M sem E q D σ) :
    ∃ R : Finset 𝔸, ∃ y, Disjoint R D ∧ (y, p) ∈ J ∧ τ y = τ x ∧
      supp y ⊆ sd ∪ supp (τ x) ∪ supp p ∪ R ∧ z.holds M sem E q (D ∪ R) (σ.setThr t (Tree.dagger c y) p) :=
  Proofs.reserve_at H step hx hd known good ready ok

/-- Pointwise order under one swap excludes isolation, by P3. -/
theorem Square.noIsolation (H : Square M sem J J' sd c c' τ) (step : Swaps M sem J sd c τ) :
    NoIsolation M sem J sd c τ := Proofs.noIsolation H step

/-- Reserving one more atom cannot destroy the test on unchanged code.
Future allocations can be renamed along one run. -/
theorem Signal.pad {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q} {z : Signal}
    (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant)
    (hs : ∀ (π : FinPerm 𝔸) (f : Fml) (p : Part 𝔸 W Fml), p ∈ sem f → π • p ∈ sem (π • f))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} (known : Known E D σ q) (yes : z.holds M sem E q D σ) (b : 𝔸) :
    z.holds M sem E q (insert b D) σ := Proofs.signal_pad hw he hs known yes b

end SSA.Pool.UniformSwap
