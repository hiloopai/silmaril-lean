module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRCong.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolFork.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRFork.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-! ## The pool of one thread at `fork`, until it forks -/

/-- Two states of the pools of one thread `t`, at `c` and at `c'` with the part `p`, beside `E`: the
same table, run tokens, outbox and rest, the same names known, which have `D₀`, and the same state
of `E`.  No run of the first pool comes to a fault, the names of its state are known, and it has no
result.  The thread may stop with a part of `Sp`, by its run token. -/
inductive ForkStR (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D₀ : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (t : 𝔸) (p : Part 𝔸 W Fml) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mk {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
      {rest : Part 𝔸 W Fml} {q : E.Q} :
      D₀ ⊆ D → Known E D (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q →
      Sound M sem E (D, (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X), q) →
      out.dom = ∅ → StopOk sem Sp (tk.val t) →
      ForkStR M sem E Sp D₀ c c' t p (D, ⟨T, FMap.single t (c, p), tk, out, rest⟩, q)
        (D, ⟨T, FMap.single t (c', p), tk, out, rest⟩, q)

end Pool

end SSA
