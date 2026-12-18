module

public import Silmaril.SSA.StageAbsorption.Defs
public import Silmaril.SSA.StageAbsorption.Partition.Thms
import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageAbsorption

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {o q : LibSt 𝔸 S W Fml Y E.Q}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {ρ : Cfg 𝔸 S W Fml Y}

namespace Proofs

open SSA.V15c66f83.SC.Pool (cfg_ext)

variable {bs : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

theorem BackAt.read (h : BackAt M sem E F d bs D σ x q) (bound : x.bound = [])
    (read : PRel (Cont d) NoRes σ ρ) :
    BackLib id (bs.map Prod.snd).toFinset ∅ D ρ x.env (E.part x.env.env) q := by
  obtain ⟨v, hp, pre, eq, -, -, -, lib, -⟩ := h
  rw [bound, List.append_nil] at eq
  rw [← eq, read_unique hp read] at lib
  exact lib

theorem BackAt.children (h : BackAt M sem E F d bs D σ x q) (a : 𝔸) :
    q.pool.pool.val a = (x.env.pool.pool.val a).orElse fun _ =>
      (σ.pool.val a).map fun e => (Tree.bind e.1 d, e.2) := by
  obtain ⟨v, hp, _, -, -, -, -, lib, -⟩ := h
  rw [lib.pool]
  cases he : σ.pool.val a with
  | none => rw [hp.pool.none_left he]; rfl
  | some e =>
    obtain ⟨c, p⟩ := e
    obtain ⟨_, hv, rfl⟩ := hp.thr he
    rw [hv]
    simp only [Option.map_some, id_eq, Tree.bind_ret]

theorem BackAt.unique (bound : x.bound = [])
    (h : BackAt M sem E F d bs D σ x o) (k : BackAt M sem E F d bs D σ x q) : o = q := by
  obtain ⟨ρ, hp, -⟩ := show ∃ ρ, PRel (Cont d) NoRes σ ρ ∧ _ from h
  have a := BackAt.read h bound hp
  have b := BackAt.read k bound hp
  have lk := FMap.ext_val (funext (fun i => (a.lk i).trans (b.lk i).symm))
  have th := FMap.ext_val (funext (fun i => (a.th i).trans (b.th i).symm))
  have tbl : o.pool.toTbl = q.pool.toTbl := by
    show Tbl.mk _ _ = Tbl.mk _ _
    rw [Tbl.mk.injEq]
    exact ⟨lk, th⟩
  have pool : o.pool = q.pool := cfg_ext tbl
    (FMap.ext_val (funext (fun i => (a.pool i).trans (b.pool i).symm)))
    (FMap.ext_val (funext (fun i => (a.tok i).trans (b.tok i).symm)))
    (a.out.trans b.out.symm) (join_func a.rest b.rest)
  have prod := a.prod
  rw [pool] at prod
  have free := Finset.Subset.antisymm
    (a.free.2.1.trans (Finset.union_subset b.free.1 b.free.2.2))
    (b.free.2.1.trans (Finset.union_subset a.free.1 a.free.2.2))
  show LibSt.mk _ _ _ _ _ = LibSt.mk _ _ _ _ _
  rw [LibSt.mk.injEq]
  exact ⟨pool, prod.func b.prod, a.env.trans b.env.symm, free, a.priv.trans b.priv.symm⟩

-- Away from the child trees the released backward relation reads only
-- the table, the run tokens and the rest slot of the round.
theorem BackAt.value_iff (fz : Z → Y) (read : PRel (Cont d) NoRes σ ρ)
    (agree : ∀ a c p, σ.pool.val a = some (c, p) →
      Tree.bind c d = Tree.bind c (fun z => Tree.ret (fz z))) :
    BackAt M sem E F d bs D σ x q ↔
      LzBackT M sem E F fz bs ⟨∅⟩ D σ (LzSt.shown x) x (D ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x.pool).withTbl σ.toTbl) q := by
  have pool (a : 𝔸) : (ρ.pool.val a).map (fun e => (Tree.bind e.1 fun y => Tree.ret (id y), e.2)) =
      (σ.pool.val a).map fun e => (Tree.bind e.1 fun z => Tree.ret (fz z), e.2) := by
    cases he : σ.pool.val a with
    | none => rw [read.pool.none_left he]; rfl
    | some e =>
      obtain ⟨c, p⟩ := e
      obtain ⟨_, hv, rfl⟩ := read.thr he
      rw [hv]
      simp only [Option.map_some, id_eq, Tree.bind_ret, agree _ _ _ he]
  have terms (U : Finset 𝔸) : BackLib id U ∅ D ρ x.env (E.part x.env.env) q ↔
      BackLib fz U ∅ D σ x.env (E.part x.env.env) q := by
    constructor
    · rintro ⟨a, b, c, e, f, j, w, l, r, k⟩
      simp only [pool, read.tok, read.rest, read.tbl] at a b e f j
      exact ⟨a, b, c, e, f, j, w, l, r, k⟩
    · rintro ⟨a, b, c, e, f, j, w, l, r, k⟩
      simp only [← pool, ← read.tok, ← read.rest, ← read.tbl] at a b e f j
      exact ⟨a, b, c, e, f, j, w, l, r, k⟩
  have pools (π : FinPerm 𝔸) (τ : Cfg 𝔸 S W Fml Y) :
      BackPool π ρ x τ ↔ BackPool π σ x τ := by
    constructor
    · rintro ⟨a, b, c, e⟩
      rw [read.tbl] at e
      exact ⟨a, b, c, e⟩
    · rintro ⟨a, b, c, e⟩
      rw [← read.tbl] at e
      exact ⟨a, b, c, e⟩
  have tables (π : FinPerm 𝔸) (τ : Cfg 𝔸 S W Fml Y) :
      BackTbl π ∅ ρ x τ ↔ BackTbl π ∅ σ x τ := by
    constructor
    · rintro ⟨a, b⟩
      rw [read.tbl] at a b
      exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      rw [← read.tbl] at a b
      exact ⟨a, b⟩
  constructor
  · rintro ⟨ρ', hp, b, eq, prop, hpool, tbl, obs, rest⟩
    rw [read_unique hp read] at hpool tbl obs
    exact ⟨b, eq, prop, (pools _ _).mp hpool, (tables _ _).mp tbl, (terms _).mp obs, rest⟩
  · rintro ⟨b, eq, prop, hpool, tbl, obs, rest⟩
    exact ⟨ρ, read, b, eq, prop, (pools _ _).mpr hpool, (tables _ _).mpr tbl, (terms _).mpr obs, rest⟩

theorem BackAt.matches_iff (h : BackAt M sem E F d bs D σ x q) (fz : Z → Y)
    (apart : Disjoint σ.pool.dom x.env.pool.pool.dom) :
    LzBackT M sem E F fz bs ⟨∅⟩ D σ (LzSt.shown x) x (D ∪ (bs.map Prod.snd).toFinset)
      ((bdPerm bs • x.pool).withTbl σ.toTbl) q ↔
      ∀ a c p, σ.pool.val a = some (c, p) → Tree.bind c d = Tree.bind c (fun z => Tree.ret (fz z)) := by
  constructor
  · rintro ⟨_, -, -, -, -, obs, -⟩ a c p val
    have old := FMap.not_mem_dom_iff.mp (Finset.disjoint_left.mp apart (FMap.mem_dom_of_eq_some val))
    have eq := (BackAt.children h a).symm.trans (obs.pool a)
    rw [old, val] at eq
    exact congrArg Prod.fst (Option.some.inj eq)
  · intro agree
    obtain ⟨_, read, -⟩ := show ∃ ρ, PRel (Cont d) NoRes σ ρ ∧ _ from h
    exact (BackAt.value_iff fz read agree).mp h

end Proofs
end SSA.Pool.StageAbsorption
