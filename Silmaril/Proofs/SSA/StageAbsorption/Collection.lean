module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Thms

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageAbsorption

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {o : LibSt 𝔸 S W Fml Y E.Q}
  {D₀ D G sn : Finset 𝔸} {g p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {z : Z}
  {σ σ' : Cfg 𝔸 S W Fml Z} {v : Cfg 𝔸 S W Fml Y}

namespace Proofs

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem install (c : Tree (thrSigF 𝔸 Fml S).R Y) {Q : Type u} (a : Q) :
    (((LzSt.start S Y g a sn).pool.setThr t c p).putTok t tk) = Cfg.one Tbl.nil t c p tk := by
  let v := (LzSt.start S Y g a sn).pool.setThr t c p
  have ht : (v.putTok t tk).tok = tokOne t tk := by
    apply FMap.ext_val
    funext b
    by_cases h : b = t
    · subst b
      rw [Cfg.putTok_tok_self, tokOne_val_self]
    · rw [Cfg.putTok_tok_of_ne _ h, tokOne_val_of_ne h]
      rfl
  have thr : v.pool = FMap.single t (c, p) := FMap.ext_val rfl
  cases tk <;>
    change Cfg.mk Tbl.nil v.pool _ FMap.empty emp = _ <;>
    rw [thr] <;> exact congrArg (fun tok => Cfg.mk Tbl.nil (FMap.single t (c, p)) tok FMap.empty emp) ht

omit [Nominal 𝔸 Z] in
theorem split_collect {g' : Part 𝔸 W Fml}
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E F) d
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (mv : Move sem σ g (.cont t z p tk) σ' g') (empty : σ'.out = FMap.empty) :
    D₀ ⊆ D ∧ ∃ ρ : Cfg 𝔸 S W Fml Y,
      PRel (Cont d) NoRes σ' ρ ∧ Split v ρ (Cfg.one Tbl.nil t (d z) p tk) := by
  obtain ⟨τ, r, hu, hp, hj, -⟩ := before
  cases hj with
  | mk sp side fit sub ids =>
    cases mv with
    | cont out _ _ =>
      have ht := FMap.mem_dom_of_eq_some out
      obtain ⟨w, a, hval, -, ret, hout⟩ := hu.pend t ht
      rw [out] at hval
      cases hval
      obtain ⟨u, value, heq⟩ := hp.thr ret
      change u = Tree.bind (Tree.ret z) d at heq
      rw [Tree.ret_bind] at heq
      rw [heq] at value
      have hout : r.out.val t = none := hp.out.none_left hout
      have shift := sp.shift value hout
      rw [hp.tok, hu.tok, install] at shift
      have rem := hu.resume ht
      change σ.out.erase t = FMap.empty at empty
      have nul : σ.out.dom.erase t = ∅ := by rw [← FMap.dom_erase, empty]; rfl
      rw [nul] at rem
      have after := (hp.dropThr t).dropTok t
      rw [rem.eq_of_empty] at after
      exact ⟨sub, _, after, shift⟩

variable {B N : Finset 𝔸}
  {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

theorem collected
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x) :
    LzSt.shown x = x.prod ∧ ∃ u, R z p u ∧ x.pool = Cfg.one Tbl.nil t u p tk := by
  obtain ⟨-, u, hu, he, -, -, priv, -⟩ := LzThr.cont_start cont
  have h := he.trans (install (g := g) (sn := sn) u o)
  refine ⟨?_, u, hu, h⟩
  unfold LzSt.shown
  rw [priv, h, show (Cfg.one Tbl.nil t u p tk).lk = FMap.empty from rfl, FMap.dom_empty,
    Finset.empty_sdiff, Finset.filter_empty, SSA.SC.Pool.markHeld_empty, SSA.SC.Pool.stripTok_empty]

theorem matched {whole : Part 𝔸 W Fml}
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E F) d
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fit' : Fits sem σ' (LzSt.shown x)) (empty : σ'.out = FMap.empty) :
    let L := SSA.SC.Pool.Env.liberal M sem E F
    let first := ((LzSt.start S Y g o sn).pool, g, o)
    let next := (Cfg.one Tbl.nil t (d z) p tk, LzSt.shown x, o)
    let D' := D ∪ supp (𝔸 := 𝔸) whole.1
    RsThr M sem L d first ∅ ∅ (.cont t z p tk) next ∧
      (W3r M sem L d).b (D, σ, first) (D', σ', next) ∧
      BRel sem L d (D', σ', next) (D₀, v, o) := by
  intro L first next D'
  obtain ⟨sub, ρ, read, split⟩ := split_collect before mv empty
  obtain ⟨_, _, _, _, join, ids⟩ := before
  cases join with
  | mk _ _ fits _ _ =>
    obtain ⟨shown, u, _, hx⟩ := collected cont
    obtain ⟨-, -, -, -, -, -, -, -, -, -, prod, -⟩ := LzThr.cont_start cont
    rw [hx, ← shown] at prod
    let pool := Cfg.one Tbl.nil t (d z) p tk
    have same : PRel (fun _ _ => True) NoRes (Cfg.one Tbl.nil t u p tk) pool :=
      ⟨rfl, rfl, MRel.single t ⟨True.intro, rfl⟩, MRel.empty, rfl⟩
    have side : BigJoin (pool.part (L.part o)) pool.slots (LzSt.shown x) := by
      rw [same.part_eq, same.slots_eq]
      exact prod
    have step : RsThr M sem L d first ∅ ∅ (.cont t z p tk) next := by
      unfold first next
      rw [← install (g := g) (sn := sn) (d z) o]
      exact .resume (Finset.notMem_empty _) (Finset.notMem_empty _) (by rw [install]; exact side)
    have bound : t ∈ D := by
      cases mv with
      | cont out _ _ => exact ids (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some out))
    have hi : pool.pool.dom ∪ pool.out.dom ⊆ D' := by
      change {t} ∪ ∅ ⊆ D'
      rw [Finset.union_empty, Finset.singleton_subset_iff]
      exact Finset.mem_union_left _ bound
    refine ⟨step, ?_, σ', ρ, ?_, read, JRel.mk split side fits (sub.trans Finset.subset_union_left) hi, ?_⟩
    · have move : (W3r M sem L d).b (D, σ, first) (D ∪ ∅ ∪ supp (𝔸 := 𝔸) whole.1, σ', next) :=
        EMove.mk fit step mv fit' (Finset.disjoint_empty_left _)
      rwa [Finset.union_empty] at move
    · rw [empty, FMap.dom_empty]
      exact Unret.refl _
    · rw [empty, FMap.dom_empty, Finset.union_empty, mv.pool_eq]
      exact (Finset.subset_union_left.trans ids).trans Finset.subset_union_left

theorem matched_move {whole : Part 𝔸 W Fml} {acc : Bool}
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E F) d
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (fit : FitsAt sem σ g whole)
    (event : (Env.lazyOf M sem E G R F).move (.inl (LzSt.start S Y g o sn)) B N
      (.cont t z p tk) acc (.inl x))
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fit' : Fits sem σ' (LzSt.shown x)) (empty : σ'.out = FMap.empty) :
    let L := SSA.SC.Pool.Env.liberal M sem E F
    let A := L.resume M sem d (fun y => F y.env)
    let first := ((LzSt.start S Y g o sn).pool, g, o)
    let next := (Cfg.one Tbl.nil t (d z) p tk, LzSt.shown x, o)
    let D' := D ∪ supp (𝔸 := 𝔸) whole.1
    A.move first ∅ ∅ (.cont t z p tk) acc next ∧
      (sys M sem A).move (D, σ, first) acc (D', σ', next) ∧
      BRel sem L d (D', σ', next) (D₀, v, o) := by
  intro L A first next D'
  rcases event.1 with ⟨cont, accOk, _⟩ | ⟨pub, _⟩ | ⟨_, no, _⟩
  · obtain ⟨step, -, post⟩ := matched before fit cont mv fit' empty
    have mark : A.move first ∅ ∅ (.cont t z p tk) acc next := .inl ⟨step, accOk⟩
    have move : (sys M sem A).move (D, σ, first) acc (D ∪ ∅ ∪ supp (𝔸 := 𝔸) whole.1, σ', next) :=
      EMove.mk fit mark mv fit' (Finset.disjoint_empty_left _)
    rw [Finset.union_empty] at move
    exact ⟨mark, move, post⟩
  · cases pub
  · exact (LRel.not_cont no).elim

end Proofs
end SSA.Pool.StageAbsorption
