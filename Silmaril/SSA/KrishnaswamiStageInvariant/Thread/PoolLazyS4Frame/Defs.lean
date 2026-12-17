module

public import Silmaril.SSA.KrishnaswamiForwardS4.Thread.PoolLazyS4.Shared.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4Frame.lean
   Revision cf4d43945702a529c117269f94400e52b738a116. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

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

/-- **A chain of takes, with no fit**: each move is an `acquire`, a `destroy` or a `join` by an
environment that has the part `g`, on the table of the pool `σ`.  The pool need not fit with `g`:
`g` may be a part of the part of an environment. -/
inductive RawChain (sem : Fml → Set (Part 𝔸 W Fml)) :
    Cfg 𝔸 S W Fml X → Part 𝔸 W Fml → Cfg 𝔸 S W Fml X → Part 𝔸 W Fml → Prop
  | nil {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} : RawChain sem σ g σ g
  | cons {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g g₁ g₂ : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} :
      IsTake l → Move sem σ g l σ₁ g₁ → RawChain sem σ₁ g₁ σ₂ g₂ → RawChain sem σ g σ₂ g₂

end

end SSA.Vcf4d4394.SC.Pool
