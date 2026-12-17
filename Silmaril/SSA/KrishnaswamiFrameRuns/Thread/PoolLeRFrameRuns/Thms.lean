module

public import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Thread/PoolLeRFrameRuns.lean`
at `8126df13fd7b8f69cf597de1799b8d776816a75c` (17 December 2026).
Silmaril module and namespace adaptation. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/frame-8126df13.md`.
-/

public section

universe u

namespace SSA.Pool.Frame8126df13

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
/-- The observer can take the frame at any fitting start with the joined part. -/
theorem Start.framed_of_fits (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hpf : Join p f pf) (hK : Start E D₁ T t pf o q)
    (hF : Fits sem (Cfg.one T t c pf o) (E.part q)) :
    ∃ gf, Join (E.part q) f gf ∧ Start (E.framed sem t f) D₁ T t p o (q, some gf) ∧
      Fits sem (Cfg.one T t c p o) ((E.framed sem t f).part (q, some gf)) :=
  Proofs.Start.framed_of_fits hW hsem hpf hK hF

/-- The run triple with empty stop post supplies the invariant of the framed observer. -/
theorem ValidRuns.frSound (hW : NomSepAlg.W1 𝔸 W) {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f gf : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) (hD : D ⊆ D₁)
    (hK : Start (E.framed sem t f) D₁ T t p o (q, some gf)) (hSp : StopOk sem (fun _ => ∅) o)
    (hF : Fits sem (Cfg.one T t c p o) ((E.framed sem t f).part (q, some gf))) :
    FrSound M sem E t f D₁ (Cfg.one T t c p o) (q, some gf) :=
  Proofs.ValidRuns.frSound hW hv hD hK hSp hF

section Reach

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {f : Part 𝔸 W Fml}

/-- Move the frame to the observer throughout a finite run. -/
theorem frame_reach_runs {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hs : FrSound M sem E t f D (Cfg.one T t c p o) (q, some gf)) (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u') :
    ∃ v', (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v' ∧
      FrRelR M sem E t f u' v' :=
  Proofs.frame_reach_runs hs hpf hgf h

/-- Replay a finite run with the frame returned to the principal. -/
theorem unframe_reach_runs {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hs : FrSound M sem E t f D (Cfg.one T t c p o) (q, some gf)) (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf)
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v') :
    ∃ u', (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u' ∧ FrRelR M sem E t f u' v' :=
  Proofs.unframe_reach_runs hs hpf hgf h

end Reach

/-- Frame completion, finite observations, divergence and infinitely many marked moves.
The two validity premises can have different return posts. -/
theorem ShowsLeS.frame_runs (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post Post' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p)
    (hv' : ValidRuns M sem Post' (fun _ => ∅) D c' p)
    (h : ShowsLeS M sem (fun _ => ∅) D c c' p) (hpf : Join p f pf) :
    ShowsLeS M sem (fun _ => ∅) D c c' pf :=
  Proofs.ShowsLeS.frame_runs hW hsem hv hv' h hpf

/-- Frame reachable joint deadlock independently of the other four observations. -/
theorem ShowsStuckS.frame_runs (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post Post' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p)
    (hv' : ValidRuns M sem Post' (fun _ => ∅) D c' p)
    (h : ShowsStuckS M sem (fun _ => ∅) D c c' p) (hpf : Join p f pf) :
    ShowsStuckS M sem (fun _ => ∅) D c c' pf :=
  Proofs.ShowsStuckS.frame_runs hW hsem hv hv' h hpf

/-- Frame the order on valid runs, with the same reservation and empty stop post. -/
theorem LeRet.frame_runs (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (h : LeRet M sem D c c' p) (hpf : Join p f pf) : LeRet M sem D c c' pf :=
  Proofs.LeRet.frame_runs hW hsem h hpf

/-- Frame mutual refinement on valid runs. This is the stage 2 frame congruence. -/
theorem EquivRet.frame_runs (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (h : EquivRet M sem D c c' p) (hpf : Join p f pf) : EquivRet M sem D c c' pf :=
  ⟨LeRet.frame_runs hW hsem h.1 hpf, LeRet.frame_runs hW hsem h.2 hpf⟩

end SSA.Pool.Frame8126df13

namespace SSA.SC.Pool

export _root_.SSA.Pool.Frame8126df13 (frame_reach_runs unframe_reach_runs)

namespace Start
export _root_.SSA.Pool.Frame8126df13.Start (framed_of_fits)
end Start

namespace ValidRuns
export _root_.SSA.Pool.Frame8126df13.ValidRuns (frSound)
end ValidRuns

namespace ShowsLeS
export _root_.SSA.Pool.Frame8126df13.ShowsLeS (frame_runs)
end ShowsLeS

namespace ShowsStuckS
export _root_.SSA.Pool.Frame8126df13.ShowsStuckS (frame_runs)
end ShowsStuckS

namespace LeRet
export _root_.SSA.Pool.Frame8126df13.LeRet (frame_runs)
end LeRet

namespace EquivRet
export _root_.SSA.Pool.Frame8126df13.EquivRet (frame_runs)
end EquivRet

end SSA.SC.Pool
