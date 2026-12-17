module

import Silmaril.SSA.KrishnaswamiFrameRuns.Thms
import Silmaril.SSA.RunCong.Frame.Compatibility.Thms
import Silmaril.SSA.RunCong.Interface.Thms
meta import Lean.Elab.Command

/-!
# Both SC frame rules in one environment

Silmaril client of **Neel Krishnaswami**'s *ssa-v2* at
`8126df13fd7b8f69cf597de1799b8d776816a75c`, 17 December 2026.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let owner := fun (n m : Name) => do
    let some i := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "Unexpected owner of {n}"
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/frame-runs-names.tsv"
  unless rows.size == 10 do throwError "Expected nine source declarations"
  let mut seen : NameSet := {}
  for row in rows[1:] do
    let [src, dst, "added", "SSA.SC.Thread.PoolLeRFrameRuns"] := row.splitOn "\t"
      | throwError "Invalid source name mapping"
    let n := dst.toName
    unless (`SSA.SC.Pool).isPrefixOf src.toName &&
        src.toName.replacePrefix `SSA.SC.Pool `SSA.Pool.Frame8126df13 == n &&
        !seen.contains n do throwError "Unexpected target {n}"
    seen := seen.insert n
    let actual ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent src.toName)
    unless actual == n do throwError "Wrong export for {src}"
    let suffix := if n == `SSA.Pool.Frame8126df13.FrRelR then `Defs else `Thms
    owner n (`Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns ++ suffix)
  for n in [`SSA.Pool.LeRet.frame_runs, `SSA.Pool.EquivRet.frame_runs] do
    owner n `Silmaril.SSA.RunCong.Frame.Thms
  owner `SSA.RunCong.Frame.Rel `Silmaril.SSA.RunCong.Frame.Defs
  owner `SSA.Designated.SC.RunCong.frame `Silmaril.SSA.RunCong.Interface.Thms

namespace SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {D : Finset A}
  {c c' : Tree (thrSigF A F S).R X} {p f pf : Part A W F}

-- Mix the two directional proofs at a single reservation.
example (hw : NomSepAlg.W1 A W)
    (hs : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    (h : EquivRet M sem D c c' p) (j : Join p f pf) : EquivRet M sem D c c' pf :=
  ⟨SSA.SC.Pool.LeRet.frame_runs hw hs h.1 j, SSA.Pool.LeRet.frame_runs hw hs h.2 j⟩

-- No comparison of completed runs is needed to transfer deadlock.
example (hw : NomSepAlg.W1 A W)
    (hs : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    {Q Q' : Finset A → Set (X × Part A W F)}
    (v : ValidRuns M sem Q (fun _ => ∅) D c p) (v' : ValidRuns M sem Q' (fun _ => ∅) D c' p)
    (d : ShowsStuckS M sem (fun _ => ∅) D c c' p) (j : Join p f pf) :
    ShowsStuckS M sem (fun _ => ∅) D c c' pf :=
  Frame8126df13.ShowsStuckS.frame_runs hw hs v v' d j

-- Krishnaswami's relation can feed the independent pool transport directly.
example {E : Env A W F X} {t : A} {σ σ' τ τ' : Cfg A S W F X}
    {q : E.Q} {z : E.Q × Option (Part A W F)}
    (l : SSA.SC.Pool.FrRelR M sem E t f (D, σ, q) (D, τ, z))
    (r : SSA.SC.Pool.FrRelR M sem E t f (D, σ', q) (D, τ', z))
    (h : PoolLeR M sem (E.framed sem t f) D τ τ' z) : PoolLeR M sem E D σ σ' q :=
  RunCong.Frame.transport l r h

end SSA.Pool

namespace SSA.Designated.SC
open Nom SSA.Designated.Ref

-- Supply the author's proof to the existing D10 rule.
example {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : SSA.Designated.Ref.Model A B W}
    {T : ThrModel I.toInterpretation N} (hw : NomSepAlg.W1 A W) :
    RunCong.FrameRule T (PoolRelRuns T) :=
  PoolRelRuns.frame_of hw (RunCong.frame8126df13 hw)

end SSA.Designated.SC
