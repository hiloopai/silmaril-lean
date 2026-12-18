module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Thms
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
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D K : Finset 𝔸}
  {p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml}
  {σ : Cfg 𝔸 S W Fml Z} {v ρ m : Cfg 𝔸 S W Fml Y}

namespace Proofs

open SSA.V15c66f83.SC.Pool (cfg_ext)
open SSA.V2e3b0cdc.SC.Pool (LibMg)

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] in
theorem read_unique (left : PRel (Cont d) NoRes σ ρ) (right : PRel (Cont d) NoRes σ v) : ρ = v := by
  refine cfg_ext (left.tbl.trans right.tbl.symm) ?_ (left.tok.trans right.tok.symm) ?_
    (left.rest.trans right.rest.symm)
  · apply FMap.ext_val
    funext a
    cases h : σ.pool.val a with
    | none => rw [left.pool.none_left h, right.pool.none_left h]
    | some e =>
      obtain ⟨u, p⟩ := e
      obtain ⟨_, hl, rfl⟩ := left.thr h
      obtain ⟨_, hr, rfl⟩ := right.thr h
      rw [hl, hr]
  · rw [FMap.eq_empty_of_dom (left.out.dom_eq.trans left.out_empty),
      FMap.eq_empty_of_dom (right.out.dom_eq.trans right.out_empty)]

omit [Infinite 𝔸] in
private theorem erase_single {β : Type u} {m r s : FMap 𝔸 β} (mix : Mix m r s)
    (left : r.val t = none) (right : ∀ b, b ≠ t → s.val b = none) :
    r = m.erase t ∧ s.val t = m.val t := by
  constructor
  · apply FMap.ext_val
    funext a
    by_cases h : a = t
    · subst a
      rw [FMap.val_erase_self, left]
    rw [FMap.val_erase_of_ne _ h]
    rcases mix a with ⟨eq, _⟩ | ⟨eq, clear⟩
    · exact eq.symm
    · rw [eq, clear, right a h]
  rcases mix t with ⟨eq, clear⟩ | ⟨eq, _⟩
  · rw [eq, clear, left]
  · exact eq.symm

variable {c : Tree (thrSigF 𝔸 Fml S).R Y}

theorem supports_split (sp : Split v ρ (Cfg.one Tbl.nil t c p tk)) (hv : Supports (↑K : Set 𝔸) v) :
    Supports (↑K : Set 𝔸) ρ ∧ Supports (↑K : Set 𝔸) (Cfg.one v.toTbl t c p tk) := by
  have here : (Cfg.one Tbl.nil t c p tk).pool.val t = some (c, p) := FMap.val_single_self _ _
  have value := sp.pool.right here
  have hpool : Supports (↑K : Set 𝔸) v.pool := fun π hπ => congrArg Cfg.pool (hv π hπ)
  have key : t ∈ K := FMap.dom_subset_of_supports hpool (FMap.mem_dom_of_eq_some value)
  have pair := FMap.supports_val hpool value
  obtain ⟨pool, _⟩ := erase_single sp.pool (sp.pool.left_none here)
    (fun _ h => FMap.val_single_of_ne h _)
  obtain ⟨tok, token⟩ := erase_single sp.tok
    (sp.tokL t (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some here)))
    (fun _ h => tokOne_val_of_ne h _)
  have rem : ρ = (v.dropThr t).dropTok t :=
    cfg_ext sp.tbl pool tok (sp.out.func (Mix.empty_right ρ.out)).symm
      (join_func (join_emp _) sp.rest)
  have ht : tk = v.tok.val t := (tokOne_val_self t tk).symm.trans token
  refine ⟨?_, ?_⟩
  · intro π hπ
    rw [rem, Cfg.smul_dropTok, Cfg.smul_dropThr, hv π hπ, hπ t key]
  intro π hπ
  have tbl : π • v.toTbl = v.toTbl := congrArg Cfg.toTbl (hv π hπ)
  have hc : π • c = c := congrArg Prod.fst (pair π hπ)
  have hp : π • p = p := congrArg Prod.snd (pair π hπ)
  have htk : π • tk = tk := by rw [ht, Cfg.smul_tok_val, hv π hπ, hπ t key]
  rw [Cfg.smul_one, hπ t key, tbl, hc, hp, htk]

-- Reassociate a disjoint union. The map on the right is the old map
-- extended with the entries of the former left side that are being absorbed.
omit [Infinite 𝔸] [DecidableEq 𝔸] in
private theorem absorb_mix {β : Type u} {m v r s o q : FMap 𝔸 β}
    (outer : Mix m v o) (inner : Mix v r s)
    (read : ∀ a, q.val a = (o.val a).orElse fun _ => r.val a) :
    Mix m s q ∧ Mix q o r := by
  have whereAt : ∀ a, (m.val a = s.val a ∧ q.val a = none ∨ m.val a = q.val a ∧ s.val a = none)
      ∧ (q.val a = o.val a ∧ r.val a = none ∨ q.val a = r.val a ∧ o.val a = none) := by
    intro a
    rcases outer a with ⟨all, old⟩ | ⟨all, vacant⟩
    · have here : q.val a = r.val a := by rw [read, old]; rfl
      rcases inner a with ⟨eq, clear⟩ | ⟨eq, clear⟩
      · exact ⟨.inr ⟨(all.trans eq).trans here.symm, clear⟩, .inr ⟨here, old⟩⟩
      · exact ⟨.inl ⟨all.trans eq, here.trans clear⟩, .inr ⟨here, old⟩⟩
    · obtain ⟨hl, hr⟩ := inner.none_iff.mp vacant
      have here : q.val a = o.val a := by rw [read, hl]; cases o.val a <;> rfl
      exact ⟨.inr ⟨all.trans here.symm, hr⟩, .inl ⟨here, hl⟩⟩
  exact ⟨fun a => (whereAt a).1, fun a => (whereAt a).2⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem merge {U : Finset 𝔸} {Q : Type u} {a b : LibSt 𝔸 S W Fml Y Q} {gE : Part 𝔸 W Fml}
    (sp : Split v ρ (Cfg.one Tbl.nil t c p tk)) (empty : ρ.out = FMap.empty)
    (old : LibMg v a m) (read : BackLib id U ∅ D ρ a gE b) :
    LibMg (Cfg.one v.toTbl t c p tk) b m ∧
      Mix b.pool.pool a.pool.pool ρ.pool ∧ Mix b.pool.tok a.pool.tok ρ.tok := by
  have readPool : ∀ i, b.pool.pool.val i = (a.pool.pool.val i).orElse fun _ => ρ.pool.val i := by
    intro i
    rw [read.pool]
    have eq : (ρ.pool.val i).map (fun e => (Tree.bind e.1 fun x => Tree.ret (id x), e.2)) =
        ρ.pool.val i := by
      cases ρ.pool.val i with
      | none => rfl
      | some e => change some (Tree.bind e.1 Tree.ret, e.2) = some e; rw [Tree.bind_ret]
    rw [eq]
  obtain ⟨pool, mPool⟩ := absorb_mix old.pool sp.pool readPool
  obtain ⟨tok, mTok⟩ := absorb_mix old.tok sp.tok read.tok
  have priv : b.priv = a.priv := read.priv.trans (Finset.union_empty _)
  have out : v.out = FMap.empty := (sp.out.func (Mix.empty_right ρ.out)).trans empty
  have rest : v.rest = ρ.rest := join_func sp.rest (join_emp _)
  have hrest : m.rest = b.pool.rest := by
    have h := old.rest
    rw [rest] at h
    exact join_func (join_comm h) read.rest
  refine ⟨⟨pool, tok, ?_, ?_, ?_, ?_⟩, mPool, mTok⟩
  · rw [read.out]
    change Mix m.out FMap.empty a.pool.out
    rw [← out]
    exact old.out
  · rw [hrest]
    exact join_comm (join_emp _)
  · intro i
    rw [old.lk, priv, read.lk, ite_eq_right (Finset.notMem_empty _)]
    rfl
  · intro i
    rw [old.th, priv, read.th, ite_eq_right (Finset.notMem_empty _)]
    rfl

end Proofs
end SSA.Pool.StageAbsorption
