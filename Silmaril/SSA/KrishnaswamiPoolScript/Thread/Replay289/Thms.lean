module

public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolScript.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolScript.Thread.Replay289

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolScript.lean
   Revision 289d585a765bc1737371ed5ef57352dee26cf747. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V289d585a.SC.Pool

open _root_.SSA.Pool _root_.SSA.SC.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Replay

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : _root_.SSA.Pool.Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- The earlier replay theorem fixes the script parameters before choosing an extended history. -/
theorem Script.replay {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    (hkn : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N) {q₀ q : E.Q}
    {h : SHist 𝔸 W Fml X} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (hg : Script.Gen E q₀ h q) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach (D, σ, q) u') :
    ∃ h', Script.Gen E q₀ h' u'.2.2 ∧ h.Pre h' ∧ ((∀ h₁ : SHist 𝔸 W Fml X, h₁.Pre h' → h₁ ∈ H) →
      (sys M sem (Env.script G H)).Reach (D, σ, h) (u'.1, u'.2.1, h')) :=
  Proofs.Script.replay hkn hg hr

end Replay

end SSA.V289d585a.SC.Pool

namespace SSA.V289d585a.Pool.Script
export _root_.SSA.V289d585a.SC.Pool.Script (replay)
end SSA.V289d585a.Pool.Script
