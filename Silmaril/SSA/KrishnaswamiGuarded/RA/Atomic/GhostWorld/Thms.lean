module

public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostWorld.Defs
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.RA.Atomic.GhostWorld

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostWorld.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ S₁ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Ret k)] [∀ k, Nominal 𝔸 (S₁.Arg k)] [∀ k, Nominal 𝔸 (S₁.Ret k)]
  {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml]

/-- The family with the ghost kinds, read along the inclusion of the actions, is the family. -/
theorem XFam.ghost_comap (E : XFam 𝔸 S₁ Mem Fml) :
    XFam.comap (ghostIncl 𝔸 S₁ El W) (XFam.ghost El W E) = E :=
  XFam.proof_ghost_comap E

/-- **A tree with no ghost node, on the machine with the ghost step.**  Its image along the
inclusion of the actions is safe on the machine with the ghost step, with the clauses of `E` at
the actions, exactly if the tree is safe on the machine with the clauses `E`. -/
theorem rSafeX_ghost_iff (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) (erase : Mem → W)
    (M₀ : Machine 𝔸 S₀ W) {semR : RSem 𝔸 Mem Fml} {E : XFam 𝔸 S₁ Mem Fml} {X : Type}
    [Nominal 𝔸 X] {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸}
    {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S₁).R X} {p : Part 𝔸 Mem Fml} :
    RSafeX (ghostMach El MR erase M₀) semR (XFam.ghost El W E) Q Sp D V
        (Tree.relabel (ghostIncl 𝔸 S₁ El W) ghostIncl_retBij c) p ↔
      RSafeX MR semR E Q Sp D V c p := by
  rw [rSafeX_relabel_iff ghostIncl_retBij ghostIncl_inj, ghostMach_restrict_ghostIncl,
    XFam.ghost_comap]

/-- **A node with a clause, on the machine with the ghost step**: it is safe exactly if its
clause holds of the safety of its subtrees.  The subtrees may have ghost nodes. -/
theorem rSafeX_ghost_extra_iff {MG : Machine 𝔸 ((ghostSig 𝔸 S₁ El W).withView 𝔸) Mem}
    {semR : RSem 𝔸 Mem Fml} {E : XFam 𝔸 S₁ Mem Fml} {X : Type} [Nominal 𝔸 X]
    {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
    {p : Part 𝔸 Mem Fml} {k : S₁.Kind} {v : S₁.Arg k}
    {κ : (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).R ⟨.inl (.inl k), v⟩ →
      Tree (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).R X} {C : XCl 𝔸 S₁ Mem Fml k}
    (hC : E k = some C) :
    RSafeX MG semR (XFam.ghost El W E) Q Sp D V
        (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).Act) κ) p ↔
      Supports (↑D : Set 𝔸)
          (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).Act) κ) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        C.holds v D V p fun D' V' b p' =>
          RSafeX MG semR (XFam.ghost El W E) Q Sp D' V' (κ b) p' :=
  proof_rSafeX_ghost_extra_iff hC

/-! ### The three properties for the laws of names -/

/-- The family with the ghost kinds is equivariant, if the family is. -/
theorem XFam.Equiv.ghost {E : XFam 𝔸 S₁ Mem Fml} (h : XFam.Equiv E) :
    XFam.Equiv (XFam.ghost El W E) :=
  XFam.Equiv.proof_ghost h

omit [∀ k, Nominal 𝔸 (S₁.Ret k)] in
/-- The family with the ghost kinds has the names of the part at its exits, if the family has. -/
theorem XFam.Names.ghost {E : XFam 𝔸 S₁ Mem Fml} (h : XFam.Names E) :
    XFam.Names (XFam.ghost El W E) :=
  XFam.Names.proof_ghost h

/-- The family with the ghost kinds can forget names, if the family can. -/
theorem XFam.Forget.ghost {E : XFam 𝔸 S₁ Mem Fml} (h : XFam.Forget E) :
    XFam.Forget (XFam.ghost El W E) :=
  XFam.Forget.proof_ghost h

/-! ## The node `observe` -/

/-- **The node `observe`, on the machine with the ghost step.**  The family is functional.  From
the memory of the part beside any frame, the state that the ghost step reads has a part in the
family at `x₀`.  What follows at `x₀` is safe with the same part, at the same view, whatever names
are known.  Then the node is safe: a ghost kind has no clause, and the clause of an action of
step 1 holds, since the step does not fault, has the one result `x₀`, and leaves the memory. -/
theorem rSafeX_ghost_observe (hW1 : NomSepAlg.W1 𝔸 W) {MR : Machine 𝔸 (S₁.withView 𝔸) Mem}
    {erase : Mem → W} {M₀ : Machine 𝔸 S₀ W} {semR : RSem 𝔸 Mem Fml} {E : XFam 𝔸 S₁ Mem Fml}
    {X : Type} [Nominal 𝔸 X] {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸}
    {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml} {s : Srt} {𝓟 : Fam 𝔸 (El s) W} {x₀ : El s}
    {κ : (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).R ⟨.inl (.inr (.observe s)), 𝓟⟩ →
      Tree (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).R X}
    (hf : 𝓟.Functional)
    (hsup : Supports (↑D : Set 𝔸)
      (Tree.node (⟨.inl (.inr (.observe s)), 𝓟⟩ : (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hread : ∀ g m, Join p.1 g m → ∃ w₀ q, Join w₀ q (erase m) ∧ q ∈ 𝓟.sat x₀)
    (hκ : ∀ D', D ⊆ D' →
      RSafeX (ghostMach El MR erase M₀) semR (XFam.ghost El W E) Q Sp D' V (κ x₀) p) :
    RSafeX (ghostMach El MR erase M₀) semR (XFam.ghost El W E) Q Sp D V
      (Tree.node (⟨.inl (.inr (.observe s)), 𝓟⟩ : (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).Act) κ)
      p :=
  proof_rSafeX_ghost_observe hW1 hf hsup hV hread hκ

end RAV

end SSA
