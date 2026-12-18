module

public import Silmaril.SSA.StageReader.Defs
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms
public import Silmaril.SSA.Krishnaswami.Tree.DaggerUnique.Thms

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml X Z : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {A : Env 𝔸 W Fml X} {d : X → Tree (thrSigF 𝔸 Fml S).R Z}
  {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × A.Q} {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × A.Q}
  {t : 𝔸} {p : Part 𝔸 W Fml}

namespace Proofs

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem read_exists_iff (σ : Cfg 𝔸 S W Fml X) (d : X → Tree (thrSigF 𝔸 Fml S).R Z) :
    (∃! ρ, PRel (Cont d) NoRes σ ρ) ↔ σ.out = FMap.empty := by
  constructor
  · rintro ⟨_, read, _⟩
    exact FMap.eq_empty_of_dom read.out_empty
  intro emp
  let bind := fun e : Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml => (Tree.bind e.1 d, e.2)
  let ρ : Cfg 𝔸 S W Fml Z := ⟨σ.toTbl, σ.pool.mapVal bind, σ.tok, FMap.empty, σ.rest⟩
  have read : PRel (Cont d) NoRes σ ρ := by
    refine ⟨rfl, rfl, ?_, ?_, rfl⟩
    · exact (MRel.mapVal_left bind σ.pool fun _ => ⟨rfl, rfl⟩).flip
    · rw [emp]
      exact MRel.empty
  exact ⟨ρ, read, fun _ h => read.cont_func h⟩

theorem EmptySuffix.no_ret (h : EmptySuffix M sem A u) (fit : Fits sem u.2.1 (A.part u.2.2))
    (x : X) : u.2.1.pool.val t ≠ some (Tree.ret x, p) := by
  rcases u with ⟨D, σ, q⟩
  obtain ⟨w, fit⟩ := fit
  intro val
  have st : (sys M sem A).step (D, σ, q)
      (D ∪ ∅ ∪ supp (𝔸 := 𝔸) w.1, (σ.dropThr t).putOut t x p, q) :=
    EStep.mk fit (.ret val) (Finset.disjoint_empty_left _)
  have emp := h _ (Relation.ReflTransGen.single (.inl st))
  have out := congrArg (fun o : FMap 𝔸 (X × Part 𝔸 W Fml) => o.val t) emp
  change (((σ.dropThr t).out.insert t (x, p)).val t) = none at out
  rw [FMap.val_insert_self] at out
  cases out

theorem Reading.head (h : Reading M sem A d u v)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {b : Tree (thrSigF 𝔸 Fml S).R Z}
    (left : u.2.1.pool.val t = some (c, p)) (right : v.2.1.pool.val t = some (b, p)) :
    (c = ⊥ ∧ b = ⊥) ∨ Head (Cont d) NoRes c b := by
  obtain ⟨_, val, eq⟩ := h.pool.thr left
  rw [right] at val
  cases val
  change b = Tree.bind c d at eq
  subst b
  by_cases bot : c = ⊥
  · exact .inl ⟨bot, by rw [bot, Tree.bot_bind]⟩
  refine .inr (head_cont d bot fun x ret => ?_)
  exact EmptySuffix.no_ret h.empty h.fit x (ret ▸ left)

theorem Reading.bot_iff (h : Reading M sem A d u v) : u.2.1.AtBot ↔ v.2.1.AtBot := by
  constructor
  · rintro ⟨a, r, val⟩
    obtain ⟨_, hv, rfl⟩ := h.pool.thr val
    rw [Tree.bot_bind] at hv
    exact ⟨a, r, hv⟩
  · rintro ⟨a, r, val⟩
    obtain ⟨c, hc, eq⟩ := h.pool.thr' val
    rcases Tree.bind_eq_bot eq.symm with bot | ⟨z, ret, _⟩
    · exact ⟨a, r, bot ▸ hc⟩
    · exact (EmptySuffix.no_ret h.empty h.fit z (ret ▸ hc)).elim

theorem Reading.safe_iff (h : Reading M sem A d u v) : SafeActs M u.2.1 ↔ SafeActs M v.2.1 := by
  constructor
  · intro safe a k arg κ r val
    obtain ⟨c, hc, _⟩ := h.pool.thr' val
    rcases Reading.head h hc val with ⟨_, bot⟩ | head
    · exact (Tree.bot_ne_node _ _ bot.symm).elim
    · obtain ⟨κ', rfl, _⟩ := head.flip.node_inv
      exact safe _ _ _ κ' _ hc
  · intro safe a k arg κ r val
    obtain ⟨c, hc, _⟩ := h.pool.thr val
    rcases Reading.head h val hc with ⟨bot, _⟩ | head
    · exact (Tree.bot_ne_node _ _ bot.symm).elim
    · obtain ⟨κ', rfl, _⟩ := head.node_inv
      exact safe _ _ _ κ' _ hc

end Proofs
end SSA.Pool.StageReader
