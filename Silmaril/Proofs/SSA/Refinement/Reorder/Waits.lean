module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms

/-! New joint-deadlock argument for Neel Krishnaswami's SC pool. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable {a t : 𝔸} {Q : Fml} {σ τ : Cfg 𝔸 S W Fml X} {pp pp' pq ps : Part 𝔸 W Fml}
  {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}

open LocalOutcomes

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem node_same (h : FJThr a t Q cs ct ca pp pp' pq ps σ τ)
    (w : W) (α : (thrSigF 𝔸 Fml S).Act) :
    NodeWaits M σ w α ↔ NodeWaits M (τ.stopThr a Q pq) w α := by
  have locks : (τ.stopThr a Q pq).lk = σ.lk := by
    have e := congrArg Tbl.lk h.fj.tbl
    exact e
  have threads (b : 𝔸) : (∃ R, σ.th.val b = some (R, .running)) ↔
      ∃ R, (τ.stopThr a Q pq).th.val b = some (R, .running) := by
    by_cases e : b = a
    · subst b
      rw [h.fj.na, show (τ.stopThr a Q pq).th.val a = some (Q, .stopped pq) from FMap.val_insert_self ..]
      simp
    · have eq : (τ.stopThr a Q pq).th.val b = σ.th.val b :=
        (FMap.val_insert_of_ne _ e _).trans (by rw [h.fj.tbl]; exact FMap.val_insert_of_ne _ e _)
      rw [eq]
  cases α with
  | mk k arg =>
    cases k with
    | inl k => rfl
    | inr k =>
      cases k <;> try rfl
      · exact threads arg
      · simp only [NodeWaits, locks]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem waits_stopped {Y : Type u} {x : Tree (thrSigF 𝔸 Fml S).R Y}
    {k k' : Y → Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (x.bind k) (x.bind k') ca pp pp' pq ps σ τ) (nr : ∀ v, x ≠ Tree.ret v)
    (w : W) :
    (∀ i c p, σ.pool.val i = some (c, p) → LocalOutcomes.Waits M σ w c) ↔
      ∀ i c p, (τ.stopThr a Q pq).pool.val i = some (c, p) →
        LocalOutcomes.Waits M (τ.stopThr a Q pq) w c := by
  let ρ := τ.stopThr a Q pq
  have other (c : Tree (thrSigF 𝔸 Fml S).R X) :
      LocalOutcomes.Waits M σ w c ↔ LocalOutcomes.Waits M ρ w c := by
    unfold LocalOutcomes.Waits
    simp only [ρ, node_same h w]
  have parent : LocalOutcomes.Waits M σ w (x.bind k) ↔ LocalOutcomes.Waits M ρ w (x.bind k') := by
    rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
    · rw [Tree.bot_bind, Tree.bot_bind]
      exact other _
    · exact (nr _ rfl).elim
    · rw [Tree.bind_node, Tree.bind_node, waits_node, waits_node]
      exact node_same h w _
  have ht : ρ.pool.val t = some (x.bind k', pp') := (FMap.val_erase_of_ne _ h.ne.symm).trans h.thr_t
  have same {i} (ne : i ≠ t) : ρ.pool.val i = σ.pool.val i := by
    by_cases e : i = a
    · subst i
      exact (FMap.val_erase_self _ _).trans h.fj.no_a.symm
    exact (FMap.val_erase_of_ne _ e).trans (h.fj.thr i ne e)
  constructor
  · intro all i c p val
    by_cases eq : i = t
    · subst i
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (val.symm.trans ht))
      exact parent.mp (all t _ _ h.thr_s)
    exact (other c).mp (all i c p ((same eq).symm.trans val))
  · intro all i c p val
    by_cases eq : i = t
    · subst i
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (val.symm.trans h.thr_s))
      exact parent.mpr (all t _ _ ht)
    exact (other c).mpr (all i c p ((same eq).trans val))

end SSA.Refinement.Reorder.Proofs
