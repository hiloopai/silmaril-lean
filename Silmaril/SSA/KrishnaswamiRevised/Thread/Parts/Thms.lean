module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.Parts.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.Parts

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Parts.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {Fml : Type u} [Nominal 𝔸 Fml] (sem : Fml → Set (Part 𝔸 W Fml))
  {X : Type u} [Nominal 𝔸 X]

variable {M sem}

section Basic

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem SafeDFRev.mono {R R' : SafeRelD 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c p, R Q Sp D c p → R' Q Sp D c p) (hF : M.SafeDFRev sem R Q Sp D c p) :
    M.SafeDFRev sem R' Q Sp D c p :=
  SafeDFRev.proof_mono hR hF

theorem SafeDRev.unfold (hs : M.SafeDRev sem Q Sp D c p) : M.SafeDFRev sem (M.SafeDRev sem) Q Sp D c p :=
  SafeDRev.proof_unfold hs

/-- A thread that is safe after one unfolding is safe. -/
theorem SafeDRev.fold (h : M.SafeDFRev sem (M.SafeDRev sem) Q Sp D c p) : M.SafeDRev sem Q Sp D c p :=
  ⟨fun Q Sp D c p => M.SafeDFRev sem (M.SafeDRev sem) Q Sp D c p, h,
    fun _ _ _ _ _ h => h.mono fun _ _ _ _ _ hs => hs.unfold⟩

theorem SafeDRev.supports (hs : M.SafeDRev sem Q Sp D c p) : Supports (↑D : Set 𝔸) c :=
  hs.unfold.sup

/-- A thread that knows more names is safe, for weaker postconditions. -/
theorem SafeDRev.weaken (hs : M.SafeDRev sem Q Sp D c p) (hD : D ⊆ D')
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) :
    M.SafeDRev sem Q' Sp' D' c p :=
  SafeDRev.proof_weaken hs hD hQ hSp

end Basic

/-- A tree that is safe with the split determined is safe with its formulas forgotten, outside the
total mode, at any level and with any lockset. -/
theorem SafeDRev.safeT {tot : Prop} (ht : ¬ tot) (lvl : Fml → ℕ)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hs : M.SafeDRev sem Q Sp D c p)
    (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeT tot sem lvl (fun _ D => Q D) (fun _ D => Sp D) D (Tree.forget c) p m O :=
  SafeDRev.proof_safeT ht lvl hs m O

end Machine

end SSA
