module

public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Frame.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Frame

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4Frame.lean
   Revision cf4d43945702a529c117269f94400e52b738a116. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vcf4d4394.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V79f482db.SC.Pool (IsTake TakeChain)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- **The frame lemma for one take**: a take from the part `g` (an `acquire`, a `destroy`, a `join`,
or the take of a result) is a take from `gf`, of which `g` is a part with the frame `f`, if the pool
fits with `gf`; the frame stays and the pool fits after. -/
theorem Move.take_frame {σ σ' : Cfg 𝔸 S W Fml X} {g g' f gf : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X}
    (hl : IsTake l ∨ ∃ (s : 𝔸) (x : X) (r : Part 𝔸 W Fml) (o : Option Fml), l = .cont s x r o)
    (hm : Move sem σ g l σ' g') (hj : Join g f gf) (hfit : Fits sem σ gf) :
    ∃ gf' : Part 𝔸 W Fml, Join g' f gf' ∧ Move sem σ gf l σ' gf' ∧ Fits sem σ' gf' :=
  Move.proof_take_frame hl hm hj hfit

/-- **The frame lemma for a chain of takes**: a chain from a part `g` of `gf` is a chain of takes from
`gf` with the fit after each take, at any sides; the frame stays. -/
theorem RawChain.frame {σ σ' : Cfg 𝔸 S W Fml X} {g g' f gf : Part 𝔸 W Fml}
    (h : RawChain sem σ g σ' g') (hj : Join g f gf) (hfit : Fits sem σ gf) (PL PT : Finset 𝔸) :
    ∃ (gf' : Part 𝔸 W Fml) (PL' PT' : Finset 𝔸), Join g' f gf' ∧
      TakeChain sem σ gf PL PT σ' gf' PL' PT' ∧ Fits sem σ' gf' :=
  RawChain.proof_frame h hj hfit PL PT

end

end SSA.Vcf4d4394.SC.Pool
