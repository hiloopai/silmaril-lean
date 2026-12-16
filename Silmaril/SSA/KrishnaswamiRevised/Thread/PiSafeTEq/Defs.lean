module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefl.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqFrameRun.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeNames.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeTEq.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X] {Z : Type u} [Nominal 𝔸 Z]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-! ## The ends of the first segments of two equal trees -/

variable {R : TEqRel 𝔸 S W Fml X} {G : Finset 𝔸} {p : Part 𝔸 W Fml}

/-! ## `π`-safety is kept by `≈_T` -/

variable (M sem) in
/-- The predicate on segments `Ψ` is kept by `≈_T` at the first segment: if `c ≈_T c'` at the part
`p`, knowing `De`, and `c'` is `π`-safe with `p`, knowing `D''`, then the first segment of `c` has
`Ψ` at the state of `p`, knowing `D`.  The tree `c` is safe knowing `D`; `D` and `D''` are among
`De`, and the names of `p` are in both.  The postconditions of the equality are the weakest. -/
def KeepsSegRev (Ψ : SegPred M) (gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop) : Prop :=
  ∀ {X : Type u} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D De D'' : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}, D ⊆ De → D'' ⊆ De →
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => Set.univ) D c p → supp p ⊆ D → supp p ⊆ D'' →
    M.TEqRev sem (fun _ => Set.univ) (fun _ => Set.univ) De c c' p →
    M.PiSafeRev sem Ψ gen Q Sp D'' c' p → Ψ (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1

end Machine

end SSA
