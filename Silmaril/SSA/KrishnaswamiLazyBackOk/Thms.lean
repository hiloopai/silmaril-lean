module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Defs
public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackOk.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLazyBackOk.Comparison

/-! Neel Krishnaswami's conditional backward simulation at 292a0645.
`SSA.V292a0645.SC.Pool.back_inf` selects a binding list for every related start. -/

public section
universe u

/-! ## Independent comparison with the earlier observer -/

namespace SSA.V292a0645.SC.Pool.Comparison

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (stripTok)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {G B N : Finset 𝔸} {hid : E.Q → Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z} {mark : Bool}

/-- The revised rest layer admits exactly the older moves that satisfy both guards.
For an outgoing thread step the guard transfers across the two related node labels. -/
theorem rest_iff :
    (Env.rest M sem E G hid Rs F).move x B N l mark y ↔
      (SSA.V2a3fbcd1.SC.Pool.Env.rest M sem E G hid Rs F).move x B N l mark y ∧
      N ⊆ y.seen ∧ (∀ a p, l = .node (.stop a p) → stripTok x.priv p = p) :=
  proof_rest_iff

end SSA.V292a0645.SC.Pool.Comparison
