module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRFrame

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRFrame.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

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

/-! ## The frame -/

/-- **The frame, for the fifth clause.**  Let `c` and `c'` be safe with `p` and not stop.  If the pool of
`c'` with `p` is stuck where the pool of `c` with `p` is, then so it is with `p · f`. -/
theorem ShowsStuckS.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hs : SafeRetRev M sem D c p) (hs' : SafeRetRev M sem D c' p)
    (h : ShowsStuckS M sem (fun _ => ∅) D c c' p) (hpf : Join p f pf) :
    ShowsStuckS M sem (fun _ => ∅) D c c' pf :=
  ShowsStuckS.proof_frame hW hsem hs hs' h hpf

/-- **(P1), for the order on runs.**  `c ≤ c'` at `p` implies `c ≤ c'` at `p · f`, for two trees that are
safe and do not stop. -/
theorem LeRet.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hs : SafeRetRev M sem D c p) (hs' : SafeRetRev M sem D c' p)
    (h : LeRet M sem D c c' p) (hpf : Join p f pf) : LeRet M sem D c c' pf :=
  LeR.of_leS (fun _ _ _ => subset_rfl) (LeRev.frame hW hsem (h.leS hs hs') hpf)
    (ShowsStuckS.frame hW hsem hs hs' h.stuck hpf)

/-- `c ≃ c'` at `p` implies `c ≃ c'` at `p · f`, on runs. -/
theorem EquivRet.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hs : SafeRetRev M sem D c p) (hs' : SafeRetRev M sem D c' p)
    (h : EquivRet M sem D c c' p) (hpf : Join p f pf) : EquivRet M sem D c c' pf :=
  ⟨LeRet.frame hW hsem hs hs' h.1 hpf, LeRet.frame hW hsem hs' hs h.2 hpf⟩

/-! ## Forgetting names -/

/-- **The fifth clause forgets names.**  If the pool of `c'` is stuck where the pool of `c` is when
`D ∪ s` is known, then so it is when `D` is known, if `D` supports `c` and `c'`. -/
theorem ShowsStuckS.forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c')
    (h : ShowsStuckS M sem Sp (D ∪ s) c c' p) : ShowsStuckS M sem Sp D c c' p :=
  ShowsStuckS.proof_forget hW hE hsem hc hc' h

/-- `c ≤ c'` on runs when `D ∪ s` is known gives `c ≤ c'` on runs when `D` is, for trees that are valid
on runs knowing `D`. -/
theorem LeR.forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D c p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D c' p)
    (h : LeR M sem Sp (D ∪ s) c c' p) : LeR M sem Sp D c c' p :=
  ⟨hv, hv', ShowsLeS.forget hW hE hsem hv.sup hv'.sup h.shows,
    ShowsStuckS.forget hW hE hsem hv.sup hv'.sup h.stuck⟩

/-- `c ≃ c'` on runs when `D ∪ s` is known gives `c ≃ c'` on runs when `D` is. -/
theorem EquivR.forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D c p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D c' p)
    (h : EquivR M sem Sp (D ∪ s) c c' p) : EquivR M sem Sp D c c' p :=
  ⟨LeR.forget hW hE hsem hv hv' h.1, LeR.forget hW hE hsem hv' hv h.2⟩

end Pool

end SSA
