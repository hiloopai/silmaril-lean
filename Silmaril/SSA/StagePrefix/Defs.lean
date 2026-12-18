module

public import Silmaril.SSA.StageLink.Apart.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong2.Thms

/-! Independent proofs for the loop stage proposed by Neel Krishnaswami
in *ssa-v2*, §4.15. See `docs/ssa/ssa-v2/comparisons/stage-prefix.md`. -/

@[expose] public section

universe u

namespace SSA.Pool.StagePrefix

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {E : SSA.Pool.Env 𝔸 W Fml Y}

/-- Before collection pool steps are unrestricted. An observer move must
leave the round outbox domain unchanged. -/
def before (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (H : SSA.Pool.Env 𝔸 W Fml Y) : Sys (Finset 𝔸 × Cfg 𝔸 S W Fml Y × H.Q) :=
  { sys M sem H with
    move := fun x acc y => (sys M sem H).move x acc y ∧ y.2.1.out.dom = x.2.1.out.dom }

/-- A gated lazy round. The observer carries the result type of the loop. -/
abbrev Point (S : ActSig.{u}) (E : SSA.Pool.Env 𝔸 W Fml Y) (A : Type u) :=
  let X := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)
  Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (X ⊕ (X × Part 𝔸 W Fml)) × Bool

/-- The lazy rest layer is still at a start, with no thread or pending binding. -/
def AtStart (v : Point S E A) : Prop :=
  let x := lzOf v.2.2.1
  v.2.2.1 = .inl (LzSt.start S Y x.prod x.env x.seen)

/-- Forget the gate and retain the real rest, part and liberal observer. -/
def beside (v : Point S E A) :
    Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml ×
      LibSt 𝔸 S W Fml Y E.Q :=
  let x := lzOf v.2.2.1
  (v.1, v.2.1, x.pool, x.prod, x.env)

end SSA.Pool.StagePrefix
