module

public import Silmaril.SSA.StageForward.Defs
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyS4Inv.Defs
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms
import Silmaril.Proofs.SSA.StageForward.Entry.Rebuild

/-! The same singleton or a lagging pending result.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-entry.md`. -/

public section

universe u

namespace SSA.Pool.StageForward.Entry.Proofs

open Nom SepAlg
open SSA.V15c66f83.SC.Pool (cfg0)
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {tk : Option Fml}
  {E : Env 𝔸 W Fml Y} {q : E.Q}

open SSA.Ve2a996fe.SC.Pool (BkGh)
open SSA.SC.Pool (LibSt)
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open SSA.Vf590ad4c.SC.Pool (FwdAtW)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸}
  {Rs : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τ : A → X} {own : W → Finset 𝔸}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

open SSA.SC.Pool.Env (liberal)
open SSA.Vf590ad4c.SC.Pool (S4Inv)

variable {o : LibSt 𝔸 S W Fml Y E.Q} {fz : Y ⊕ X → Y}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {J₀ : Set (A × Part 𝔸 W Fml)}

open SSA.V79f482db.SC.Pool (StageOk)
variable {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : RestSt S E}
  {r r' : RealSt S E A} {l : LazySt S E X}
  {g : Part 𝔸 W Fml} {σ : Cfg 𝔸 S W Fml (Y ⊕ A)}

/-- At a concrete stage, any weak endpoint at the same real state, or
one pending return later, satisfies the split stage invariant. -/
theorem stage (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) (named : E.Named G)
    (ok : StageOk M sem (Machine.namesPost J₀) sd G c b τ D σ g o)
    (part : g = (liberal M sem E (fun _ => False)).part o)
    (kr : Known (goOn M sem E (fun _ => False) (Tree.go c)) D σ (cfg0 S Y, g, o))
    (after : FwdAtW M sem E own G (StageLink.Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
      (Sum.map id τ) (Tree.go c) θ pre gh x r' l)
    (next : r' = (D, σ, (cfg0 S Y, g, o)) ∨ (r'.2.1.out ≠ FMap.empty ∧
      (sys M sem (goOn M sem E (fun _ => False) (Tree.go c))).step (D, σ, (cfg0 S Y, g, o)) r')) :
    S4Inv M sem E own G (StageLink.Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
      (StageLink.Jr G (Machine.namesPost J₀)) (Machine.namesPost J₀) c b τ sd θ pre x r' l := by
  subst g
  obtain ⟨T, t, a, p, tk, rfl, mem, sup, _, _, conf⟩ := ok.one
  have ha : Supports (↑D : Set 𝔸) a := fun π hp =>
    Tree.ret_inj ((Tree.smul_ret π a).symm.trans (sup π hp))
  have stay : r'.2.2.1 = cfg0 S Y ∧ r'.2.2.2.2 = o ∧ r'.2.1.toTbl = T := by
    rcases next with rfl | ⟨pending, step⟩
    · exact ⟨rfl, rfl, rfl⟩
    cases step with
    | mk _ st _ =>
      refine ⟨rfl, rfl, ?_⟩
      cases st <;> first | rfl | exact (pending rfl).elim
  have idle : x.pool = cfg0 S Y := by
    rcases after.phase with ⟨_, _, _, eq, _⟩ | ⟨busy, _⟩
    · rw [eq]; rfl
    · rw [stay.1] at busy
      exact (busy rfl).elim
  have hidden (i : 𝔸) (hi : θ i ∈ x.env.free) : i ∈ o.free := by
    rw [after.env, stay.2.1] at hi
    change θ.toEmbedding i ∈ o.free.map θ.toEmbedding at hi
    exact (Finset.mem_map' _).mp hi
  exact rebuild h ok.sdG hJ named ha mem ok.gD conf idle hidden kr.start ok.fit next stay.2.2

end SSA.Pool.StageForward.Entry.Proofs
