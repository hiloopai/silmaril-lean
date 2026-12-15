module

public import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolForget

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolForget.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A permutation that fixes the images by `π` of the names of `D` does nothing, after `π`, to what
`D` supports. -/
theorem mul_smul_of_fixes_map {α : Type*} [MulAction (FinPerm 𝔸) α] {D : Finset 𝔸} {x : α}
    (hx : Supports (↑D : Set 𝔸) x) {π ρ : FinPerm 𝔸}
    (hρ : ∀ a ∈ D.map π.toEmbedding, ρ a = a) : (ρ * π) • x = π • x :=
  proof_mul_smul_of_fixes_map hx hρ

section Sims

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A run is a run from fewer names known: the names that a step makes avoid fewer names. -/
theorem fewer_sim :
    Sys.Sim (sys M sem E) (sys M sem E) (fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) :=
  proof_fewer_sim

variable [MulAction (FinPerm 𝔸) E.Q]

/-- What a step or a move needs to be one with the names `s` known besides: a renaming that goes
on from `π`, fixes the names known and makes the new names off `s`. -/
theorem exists_more {D₀ D s B : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml}
    {π : FinPerm 𝔸} (hD₀ : D₀ ⊆ D) (hK : Known E D σ q) (hπ : ∀ a ∈ D₀, π a = a)
    (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ π' : FinPerm 𝔸, (∀ a ∈ D₀, π' a = a) ∧ π' • σ = π • σ ∧ π' • q = π • q ∧
      D.map π'.toEmbedding = D.map π.toEmbedding ∧
      Disjoint (B.map π'.toEmbedding) (D.map π.toEmbedding ∪ s ∪ supp (π' • z).1) :=
  proof_exists_more hD₀ hK hπ hd

/-- The names known after a step or a move, renamed, with `s`. -/
theorem more_names {D N s : Finset 𝔸} {π π' : FinPerm 𝔸} {z : Part 𝔸 W Fml}
    (eD : D.map π'.toEmbedding = D.map π.toEmbedding) :
    (D ∪ N ∪ supp z.1).map π'.toEmbedding ∪ s =
      D.map π.toEmbedding ∪ s ∪ N.map π'.toEmbedding ∪ supp (π' • z).1 :=
  proof_more_names eD

/-- **A run with more names known.**  A run beside an environment with names, from a state whose
names are known, is, renamed, a run with the names `s` known besides.  The renaming fixes the
names known at the start. -/
theorem more_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) (s : Finset 𝔸) :
    Sys.Sim (sys M sem E) (sys M sem E) (MoreRel E D₀ s) :=
  proof_more_sim hW hE hsem hN s

/-- From a state whose names are known, a run that ends at a pool and a state of the environment
renamed by a permutation that fixes the names known is a run that ends at them. -/
theorem Ends.rename (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {π : FinPerm 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q}
    (hK : Known E D σ q) (hπ : ∀ a ∈ D, π a = a)
    (h : Ends M sem E D σ q (π • σ') (π • q')) : Ends M sem E D σ q σ' q' :=
  Ends.proof_rename hE hsem hK hπ h

end Sims

/-- **The pool order forgets names.**  What the pool of `c` shows when `D ∪ s` is known, the pool of
`c'` shows; then the same holds when `D` is known, if `D` supports `c` and `c'`. -/
theorem ShowsLeS.forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c')
    (h : ShowsLeS M sem Sp (D ∪ s) c c' p) : ShowsLeS M sem Sp D c c' p :=
  ShowsLeS.proof_forget hW hE hsem hc hc' h

/-- `c ≤ c'` when `D ∪ s` is known gives `c ≤ c'` when `D` is, for trees that `D` supports and that are
safe knowing `D`. -/
theorem LeS.forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D c' p)
    (h : LeS M sem Sp (D ∪ s) c c' p) : LeS M sem Sp D c c' p :=
  ⟨hs, hs', ShowsLeS.forget hW hE hsem hs.supports hs'.supports h.shows⟩

/-- `c ≃ c'` when `D ∪ s` is known gives `c ≃ c'` when `D` is, for trees that are safe knowing `D`. -/
theorem EquivS.forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D c' p)
    (h : EquivS M sem Sp (D ∪ s) c c' p) : EquivS M sem Sp D c c' p :=
  ⟨h.1.forget hW hE hsem hs hs', h.2.forget hW hE hsem hs' hs⟩

end Pool

end SSA
