module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazy.Defs

/-! Independent Silmaril comparison of Neel Krishnaswami's two SC rest layers.
See NOTICES/KrishnaswamiSSA. -/

public section
universe u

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
theorem proof_rest_iff :
    (Env.rest M sem E G hid Rs F).move x B N l mark y ↔
      (SSA.V2a3fbcd1.SC.Pool.Env.rest M sem E G hid Rs F).move x B N l mark y ∧
      N ⊆ y.seen ∧ (∀ a p, l = .node (.stop a p) → stripTok x.priv p = p) := by
  constructor
  · rintro ⟨act, hx, hy, seen, stop⟩
    refine ⟨⟨?_, hx, hy⟩, seen, stop⟩
    rcases act with ⟨step, test, hidden⟩ | tail
    · refine .inl ⟨?_, test, hidden⟩
      cases step with
      | out rel st made release _ prod => exact .out rel st made release prod
      | own kind st na j₁ j₂ prod shown supp => exact .own kind st na j₁ j₂ prod shown supp
      | resume hp ho run supp prod => exact .resume hp ho run supp prod
    · exact .inr tail
  · rintro ⟨⟨act, hx, hy⟩, seen, stop⟩
    refine ⟨?_, hx, hy, seen, stop⟩
    rcases act with ⟨step, test, hidden⟩ | tail
    · refine .inl ⟨?_, test, hidden⟩
      cases step with
      | out rel st made release prod =>
        refine .out rel st made release ?_ prod
        intro a p he
        rw [he] at rel
        cases rel
        exact stop a p rfl
      | own kind st na j₁ j₂ prod shown supp => exact .own kind st na j₁ j₂ prod shown supp
      | resume hp ho run supp prod => exact .resume hp ho run supp prod
    · exact .inr tail

end SSA.V292a0645.SC.Pool.Comparison
