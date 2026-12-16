module

public import Silmaril.SSA.Refinement.RunValidity.Defs

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, decision 67.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.RunValidity

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {Sp : Finset A → Set (Part A W F)} {s D : Finset A} {q q' : E.Q} {t i : A}
  {T : Tbl A W F} {o a : Option F} {p r : Part A W F} {x : X}
  {c c' : Tree (thrSigF A F S).R X} {Post : Finset A → Set (X × Part A W F)}

namespace Proofs

variable {u v : State S E} {σ : Pool.Cfg A S W F X} {g : Part A W F}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem fits (hf : Fits sem u.2.1 (E.part u.2.2)) (h : (sys M sem E).Reach u v) :
    Fits sem v.2.1 (E.part v.2.2) := by
  cases h with
  | refl => exact hf
  | tail _ h =>
    rcases h with hs | ⟨_, hm⟩
    · cases hs with | mk hf hs _ => exact hs.fits ⟨_, hf⟩
    · cases hm with | mk _ _ _ hf _ => exact hf

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem fault_iff (hf : Fits sem σ g) :
    ¬ LocalOutcomes.LocalFault M sem D σ ↔ ¬ Fault M sem σ g ∧ Outbox.Local M D σ := by
  rw [LocalOutcomes.localFault_iff hf]
  constructor
  · intro h
    exact ⟨fun hh => h (.inl hh), fun i k v κ p hi =>
      LocalOutcomes.not_actionFault_iff.mp (fun ha => h (.inr ⟨i, k, v, κ, p, hi, ha⟩))⟩
  · rintro ⟨hf, hl⟩ (h | ⟨i, k, v, κ, p, hi, ha⟩)
    · exact hf h
    · exact LocalOutcomes.not_actionFault_iff.mpr (hl i k v κ p hi) ha

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem fires (hf : Fits sem σ (E.part q)) (hn : ¬ LocalOutcomes.LocalFault M sem D σ)
    {κ} (ht : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, r)) :
    ∃ v, StopStep M sem E t r (D, σ, q) v := by
  obtain ⟨z, hz⟩ := hf
  have he := LocalOutcomes.canStep_iff hz ht (fun h => hn ⟨t, _, r, ht, h⟩) (D ∪ supp z.1)
  obtain ⟨B, N, σ', hs, hd⟩ := he.mpr ⟨(Tree.bot_ne_node _ _).symm,
    fun hw => LocalOutcomes.waits_node.mp hw⟩
  exact ⟨_, .mk ht hz hs hd⟩

-- Adapted from Neel Krishnaswami's Step.stop_inv in PoolLawForkJoin.
-- The table may also be absent, so retain the stopRest branch.
local macro "not_stop " h:ident ht:ident : tactic =>
  `(tactic| first
    | exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (($h).symm.trans $ht))).1).elim
    | cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (($h).symm.trans $ht))).1)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem deposit {σ τ : Pool.Cfg A S W F X} {K : Finset A}
    (h : StopStep M sem E t r (D, σ, q) (K, τ, q')) :
    q' = q ∧ ∃ Q, σ.tok.val t = some Q ∧ r ∈ sem Q ∧
      ((σ.th.val t = some (Q, .running) ∧
        τ = ((σ.withTbl (σ.toTbl.thIns t (Q, .stopped r))).dropThr t).dropTok t) ∨
       (σ.th.val t = none ∧ ∃ r', Join r σ.rest r' ∧ τ = ((σ.dropThr t).setRest r').dropTok t)) := by
  cases h with
  | mk ht _ step _ =>
    cases step with
    | stop h tok th hp =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans ht))
      exact ⟨rfl, _, tok, hp, .inl ⟨th, rfl⟩⟩
    | stopRest h tok hp th hj =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans ht))
      exact ⟨rfl, _, tok, hp, .inr ⟨th, _, hj, rfl⟩⟩
    | ret h => not_stop h ht
    | base h _ _ _ _ => not_stop h ht
    | fork h _ _ _ _ _ _ _ _ => not_stop h ht
    | join h _ => not_stop h ht
    | detach h _ => not_stop h ht
    | newlock h _ => not_stop h ht
    | acquire h _ => not_stop h ht
    | release h _ => not_stop h ht
    | destroy h _ => not_stop h ht

theorem of_outbox (h : Outbox.Valid M sem Post Sp s c p) : ValidRuns M sem Post Sp s c p := by
  refine ⟨h.supports, h.returns, ?_⟩
  rintro E inst D q t T o hd he ho hf ⟨K, σ, q'⟩ hr
  obtain ⟨hn, hl, hb⟩ := h.prefixes E D q t T o hd he ho hf _ _ _ hr
  refine ⟨(fault_iff (fits hf hr)).mpr ⟨hn, hl⟩, ?_⟩
  rintro r y ⟨L, τ, q''⟩ step tail
  cases step with
  | mk ht hz hs hd =>
    exact Outbox.stop_after hb ⟨_, hz⟩ ht ((Sys.Reach.step (S := sys M sem E) (EStep.mk hz hs hd)).trans tail)

theorem fixed_stop {Q : Set (Part A W F)} (h : ValidRuns M sem Post (fun _ => Q) s c p) :
    Outbox.Valid M sem Post (fun _ => Q) s c p := by
  refine ⟨h.supports, h.returns, ?_⟩
  intro E inst D q t T o hd he ho hf K σ q' hr
  obtain ⟨hn, hb⟩ := h.prefixes E D q t T o hd he ho hf _ hr
  have fit := fits hf hr
  obtain ⟨hf', hl⟩ := (fault_iff fit).mp hn
  refine ⟨hf', hl, fun κ r ht _ _ => ?_⟩
  obtain ⟨y, hy⟩ := fires fit hn ht
  exact hb r y y hy (.refl y)

end Proofs
end SSA.Refinement.RunValidity
