module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.StageOccupied.Carry.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyS4Inv.Defs
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyS4Inv.Defs

/-! Preservation of the fragment along Neel Krishnaswami's lazy system. -/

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
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {D B N : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
  {lb : MvLbl 𝔸 W Fml Zr} {z : Part 𝔸 W Fml}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}

variable {p p' : Cfg 𝔸 S W Fml Z} {lab : MvLbl 𝔸 W Fml Z} {g g' : Part 𝔸 W Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] in
private theorem noToken (bare : Bare p) (mv : Move sem p g lab p' g') :
    ∀ a v r o, lab = .cont a v r o → o = none := by
  intro a v r o eq
  subst lab
  cases mv with | cont => rw [bare.2]; rfl

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] in
private theorem bareMove (bare : Bare p) (mv : Move sem p g lab p' g') (made : lab.made = ∅) :
    Bare p' := by
  cases mv with
  | quiet => exact bare
  | cont =>
    refine ⟨bare.1, ?_⟩
    change p.tok.erase _ = _
    rw [bare.2]
    exact FMap.ext_val (by funext i; simp only [FMap.val_erase, FMap.val_empty, ite_self])
  | node act _ =>
    have noTh {a v} (e : p.toTbl.th.val a = some v) : False := by rw [bare.1] at e; cases e
    have noLk {k v} (e : p.toTbl.lk.val k = some v) : False := by rw [bare.1] at e; cases e
    cases act with
    | gone => exact bare
    | stop _ _ _ _ e _ => exact (noTh e).elim
    | fork => exact ((Finset.singleton_ne_empty _) made).elim
    | node _ t =>
      cases t with
      | fork | newlock => exact ((Finset.singleton_ne_empty _) made).elim
      | stop | join | detach => exact (noTh (by assumption)).elim
      | acquire | release | destroy => exact (noLk (by assumption)).elim

variable {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem preserve (no : NoNode E) (start : Local l)
    (edge : (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc v) : Local v := by
  cases edge with | mk _ side mv _ _ =>
  obtain ⟨ok, made⟩ := carry no start.2 (noToken start.1 mv) side
  exact ⟨bareMove start.1 mv made, ok⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
theorem target (h : Bare p) : LocalTarget θ p lb := by
  have th := congrArg Tbl.th h.1
  have lk := congrArg Tbl.lk h.1
  constructor
  · intro k _ _; rw [lk]; rfl
  · intro a _ _; rw [th]; rfl

private theorem noFreeCopy (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (nil : l.2.1.toTbl = Tbl.nil) {k : 𝔸} (mem : k ∈ x.pool.lk.dom \ x.priv)
    (free : ∀ e, x.pool.lk.val k = some e → e.2.isHeld = false) : False := by
  rcases h.phase with ⟨_, _, _, start, _⟩|⟨_, _, inv⟩
  · rw [start] at mem
    exact Finset.notMem_empty k (Finset.mem_sdiff.mp mem).1
  obtain ⟨live, priv⟩ := Finset.mem_sdiff.mp mem
  obtain ⟨⟨φ, a⟩, entry⟩ := FMap.mem_dom_iff.mp live
  cases a with
  | held => cases free _ entry
  | free r =>
    have bad := inv.cpLk _ _ _ entry priv
    change l.2.1.toTbl.lk.val k = _ at bad
    rw [nil] at bad; cases bad

theorem copy (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (nil : l.2.1.toTbl = Tbl.nil) : CopyKept θ pre x σ σ' :=
  ⟨fun _ mem free => (noFreeCopy h nil mem free).elim,
    fun _ mem => ((Finset.mem_sdiff.mp mem).2 (h.thPriv (Finset.mem_sdiff.mp mem).1)).elim⟩

theorem excluded (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (nil : l.2.1.toTbl = Tbl.nil) :
    SSA.V96c4f21a.SC.Pool.NoExp sem l.2.1 ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) x :=
  fun _ _ _ _ _ _ mem free => (noFreeCopy h nil mem free).elim

end SSA.Pool.StageOccupied.Proofs
