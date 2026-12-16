module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnstop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnstop.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Lift

variable {a : 𝔸} {Q : Fml} {ca : Tree (thrSigF 𝔸 Fml S).R X} {pq : Part 𝔸 W Fml}
  {ρ ρ' τ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml} {B N : Finset 𝔸}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_restop {l : MvLbl 𝔸 W Fml X} {τ' : Cfg 𝔸 S W Fml X} (hm : Move sem τ g l τ' g')
    (hU : Unst a Q ca pq ρ τ) (hg : g.2.1.val a = none) (htok : ∃ y, Join (runTok W a Q) g y) :
    ∃ ρ', Move sem ρ g l ρ' g' ∧ Unst a Q ca pq ρ' τ' := by
  cases hm with
  | quiet e => exact ⟨ρ, .quiet e, hU⟩
  | @node _ l₀ T' hact hn =>
    have hnh : ∀ {b : 𝔸} {Q' : Fml} {p₀ : Part 𝔸 W Fml}, Join p₀ (hdl W b Q') g → b ≠ a := by
      rintro b Q' p₀ hj rfl
      have h1 : g.2.1.val b = some ⟨Q'⟩ := hdl_sub ⟨p₀, hj⟩
      rw [hg] at h1
      cases h1
    have hl : l₀.thrOf ≠ some a := by
      cases hact with
      | fork b Q' ha' hj =>
        intro e
        obtain rfl : b = a := Option.some.inj e
        obtain ⟨hth, -⟩ := ha'.fork_inv
        rw [hU.2.2.1] at hth
        cases hth
      | stop b Q' pq' hj hth ha' =>
        intro e
        obtain rfl : b = a := Option.some.inj e
        obtain ⟨y, hy⟩ := htok
        have h1 := not_mem_of_join_runTok (join_comm hy)
        rw [runTok_sub ⟨_, hj⟩] at h1
        cases h1
      | gone b Q' pq' hj hth hpq' =>
        intro e
        obtain rfl : b = a := Option.some.inj e
        rw [hU.2.2.1] at hth
        cases hth
      | node hl ha' =>
        cases ha' with
        | fork b Q' hb hj => exact hl.elim
        | stop b Q' pq' hb hpq' hj => exact hl.elim
        | join b Q' pq' hj hb hj' => exact fun e => hnh hj (Option.some.inj e)
        | detach b Q' e' hj hQ' hb he => exact fun e => hnh hj (Option.some.inj e)
        | newlock => exact fun e => nomatch e
        | acquire => exact fun e => nomatch e
        | release => exact fun e => nomatch e
        | destroy => exact fun e => nomatch e
    obtain ⟨hact', hea⟩ := hact.thSet hl (some (Q, .stopped pq))
    have hρT : ρ.toTbl = τ.toTbl.thSet a (some (Q, .stopped pq)) := by
      rw [hU.1]
      rfl
    rw [← hρT] at hact'
    have hU' : Unst a Q ca pq (ρ.withTbl (T'.thSet a (some (Q, .stopped pq)))) (τ.withTbl T') := by
      have h1 := hU.withTbl (T := T'.thSet a (some (Q, .stopped pq)))
        (by rw [hU.th]; exact FMap.val_insert_self _ _ _)
      have e : (T'.thSet a (some (Q, .stopped pq))).thSet a (some (Q, .running)) = T' := by
        show (T'.thIns a (Q, .stopped pq)).thIns a (Q, .running) = T'
        rw [Tbl.thIns_thIns, Tbl.thIns_self (hea.trans hU.2.2.1)]
      rwa [e] at h1
    refine ⟨_, Move.node (σ := ρ) hact' (Finset.disjoint_left.2 fun b hb hb' => ?_), hU'⟩
    refine Finset.disjoint_left.1 hn hb ?_
    rcases Finset.mem_union.1 hb' with h1 | h1
    · have hba : b ≠ a := fun e => by
        rw [e, FMap.mem_dom_iff, hU.no_thr] at h1
        obtain ⟨_, h2⟩ := h1
        cases h2
      exact Finset.mem_union_left _ ((hU.mem_pool hba).2 h1)
    · exact Finset.mem_union_right _ (by rw [hU.out]; exact h1)
  | @cont _ t' x₀ p₀ p₁ ho hr hj =>
    have hta : t' ≠ a := fun e => by
      rw [e, hU.2.2.2.2] at ho
      cases ho
    have e := hU.tok hta
    rw [e]
    exact ⟨_, Move.cont (σ := ρ) (by rw [← hU.out]; exact ho)
      (by
        show Join p₀ (optTok W t' (ρ.tok.val t')) p₁
        rw [← e]
        exact hr) hj,
      (hU.dropOut t').dropTok hta⟩

end Lift

end Pool

end SSA
