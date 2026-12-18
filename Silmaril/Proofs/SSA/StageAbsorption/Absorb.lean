module

public import Silmaril.SSA.StageAbsorption.Start.Thms
public import Silmaril.SSA.StageAbsorption.Join.Thms
public import Silmaril.SSA.StageAbsorption.Reader.Thms

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageAbsorption

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {o : LibSt 𝔸 S W Fml Y E.Q}
  {D₀ D G sn : Finset 𝔸} {g p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {z : Z}
  {σ σ' : Cfg 𝔸 S W Fml Z} {v m : Cfg 𝔸 S W Fml Y}

namespace Proofs

variable {B N : Finset 𝔸} {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {whole : Part 𝔸 W Fml}
  {π : FinPerm 𝔸} {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {own : W → Finset 𝔸}

variable {bs : List (𝔸 × 𝔸)}

theorem renamed
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (label : (MvLbl.cont t z p tk : MvLbl 𝔸 W Fml Z).given ⊆ D)
    (fresh : Disjoint B D) (pr : PrAt bs x) :
    ∃ u, R z p u ∧ ∀ T : Tbl 𝔸 W Fml,
      (bdPerm bs • x.pool).withTbl T = Cfg.one T t (bdPerm bs • u) p tk := by
  obtain ⟨-, u, good, pool⟩ := collected cont
  obtain ⟨-, -, -, -, -, wait, -, bound, -, seen, -⟩ := LzThr.cont_start cont
  obtain ⟨pre, eq, prop⟩ := pr
  rw [bound, List.append_nil] at eq
  subst pre
  let V := (MvLbl.cont t z p tk : MvLbl 𝔸 W Fml Z).given
  have fix : ∀ a ∈ V, bdPerm bs a = a := by
    intro a ha
    apply prop.fix
    · rw [seen]; exact Finset.mem_union_right _ ha
    · rw [wait]; exact Finset.disjoint_left.mp fresh.symm (label ha)
  have names : V = {t} ∪ (supp z ∪ (supp p ∪ supp tk)) := rfl
  have key := fix t (by simp [names])
  have part : bdPerm bs • p = p := smul_eq_of_fixes_supp fun a ha => fix a (by simp [names, ha])
  have token : bdPerm bs • tk = tk := smul_eq_of_fixes_supp fun a ha => fix a (by simp [names, ha])
  refine ⟨u, good, fun T => ?_⟩
  rw [pool, Cfg.smul_one, key, part, token]
  rfl

theorem absorb
    (back : BackHyp M sem E (id : Y → Y) own G)
    (mark : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (pre : PreStart M sem E G R F D σ g o sn)
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E F) d
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (old : LibJoinF M sem E G π (D₀, v, o) s m)
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fit' : Fits sem σ' (LzSt.shown x)) (empty : σ'.out = FMap.empty)
    (fresh : Disjoint B D) (pr : PrAt bs x) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let U := (bs.map Prod.snd).toFinset
    let K := D₁ ∪ U
    let target := (bdPerm bs • x.pool).withTbl σ'.toTbl
    ∃ q : LibSt 𝔸 S W Fml Y E.Q, BackAt M sem E F d bs D₁ σ' x q ∧
      Known (SSA.SC.Pool.Env.liberal M sem E F) K target q ∧ LibOk E G q ∧
      q.free = o.free ∪ (U \ D₁) ∧ ∀ V : Finset 𝔸, K ⊆ V →
        LibJoinF M sem E G π (V, Cfg.one σ'.toTbl t (d z) p tk, q) s m := by
  intro D₁ U K target
  obtain ⟨sub, ρ, read, sp⟩ := split_collect before mv empty
  have entry := start back mark pre fit cont mv fit' fresh read sp old sub
  obtain ⟨-, -, -, -, env, -, -, bound, -⟩ := LzThr.cont_start cont
  have noneOut : ρ.out = FMap.empty := FMap.eq_empty_of_dom (read.out.dom_eq.trans read.out_empty)
  have clear : Disjoint ρ.pool.dom x.env.pool.out.dom := by
    rw [env, read.pool.dom_eq, mv.pool_eq]
    exact (StageAbsorption.apart before old.base).preOut
  obtain ⟨q, rel, known, free, ok⟩ := BackStart.target_ok back mark entry noneOut clear pr
  rw [read.tbl] at rel known
  have receipt : BackAt M sem E F d bs D₁ σ' x q := ⟨ρ, read, rel⟩
  have lib := receipt.read bound read
  rw [env] at lib free
  refine ⟨q, receipt, known, ok, free, fun V ext => ?_⟩
  obtain ⟨u, -, key⟩ := renamed cont (mv.given_subset pre.known.pool) fresh pr
  obtain ⟨_, -, -, -, -, -, -, -, fits⟩ := rel
  rw [key] at fits
  have tbl := sp.tbl.symm.trans read.tbl
  have first : Fits sem (Cfg.one v.toTbl t (d z) p tk) ((SSA.SC.Pool.Env.liberal M sem E F).part q) := by
    rw [tbl]
    exact fits_one_iff.mp fits
  have past : D₀ ⊆ D₁ := (sub.trans Finset.subset_union_left).trans Finset.subset_union_left
  rw [← tbl]
  exact regroup old sp noneOut lib ok (known.mono ext).state first past
    ((past.trans Finset.subset_union_left).trans ext)

end Proofs
end SSA.Pool.StageAbsorption
