module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.StageOccupied.Carry.Thms
import Silmaril.SSA.StageOccupied.Preserve.Thms
import Silmaril.SSA.StageOccupied.Code.Thms

/-! The visible round of Neel Krishnaswami's lazy observer. -/

public section

universe u

namespace SSA.Pool.StageOccupied.Proofs

open Nom SepAlg
open SSA.Vf590ad4c.SC.Pool (FwdAtW FwdAt FwdMoveTo)
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {B N : Finset 𝔸}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}

variable {p p' : Cfg 𝔸 S W Fml Z} {t : 𝔸} {g : Part 𝔸 W Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
theorem bareStep (bare : Bare p) (codes : Codes p) (edge : Step M sem p g t B N p') :
    Bare p' ∧ Codes p' := by
  have noTh {a v} (e : p.toTbl.th.val a = some v) : False := by rw [bare.1] at e; cases e
  have noLk {k v} (e : p.toTbl.lk.val k = some v) : False := by rw [bare.1] at e; cases e
  cases edge with
  | base e _ _ _ _ =>
    refine ⟨bare, fun s c r v => ?_⟩
    change (p.pool.insert _ _).val s = _ at v
    by_cases eq : s = t
    · subst s
      rw [FMap.val_insert_self] at v
      cases v
      exact (codes _ _ _ e).unfold.2.2 _
    · rw [FMap.val_insert_of_ne _ eq _] at v
      exact codes _ _ _ v
  | ret _ =>
    refine ⟨bare, fun s c r v => ?_⟩
    change (p.pool.erase t).val s = _ at v
    by_cases eq : s = t
    · subst s; rw [FMap.val_erase_self] at v; cases v
    · rw [FMap.val_erase_of_ne _ eq] at v
      exact codes _ _ _ v
  | fork e _ _ _ _ _ _ _ _ => exact ((codes _ _ _ e).unfold.1 rfl).elim
  | newlock e _ => exact ((codes _ _ _ e).unfold.2.1 rfl).elim
  | stop _ tok _ _ | stopRest _ tok _ _ _ => rw [bare.2] at tok; cases tok
  | join _ act | detach _ act =>
    cases act
    exact (noTh (by assumption)).elim
  | acquire _ act | release _ act | destroy _ act =>
    cases act
    exact (noLk (by assumption)).elim

variable {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem fragment_step (h : Fragment l) (edge : (sys M sem (Env.lazyOf M sem E G Rs F)).step l v) :
    Fragment v := by
  cases edge with | mk _ st _ =>
  obtain ⟨bare, codes⟩ := bareStep h.1.1 h.2 st
  exact ⟨⟨bare, h.1.2⟩, codes⟩

theorem fragment_move (no : NoNode E) (h : Fragment l)
    (edge : (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc v) : Fragment v := by
  refine ⟨preserve no h.1 edge, ?_⟩
  cases edge with | mk _ _ mv _ _ =>
  cases mv <;> exact h.2

theorem fragment_reach (no : NoNode E) (h : Fragment l)
    (path : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach l v) : Fragment v := by
  induction path with
  | refl => exact h
  | tail _ edge ih =>
    rcases edge with step|⟨_, mark⟩
    · exact fragment_step ih step
    · exact fragment_move no ih mark

end SSA.Pool.StageOccupied.Proofs
