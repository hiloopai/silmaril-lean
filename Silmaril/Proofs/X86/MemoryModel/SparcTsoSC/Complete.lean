module

public import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Basic
public import Mathlib.Data.Fintype.Card

/-!
# SC bridge: every TSO-consistent linear extension is an SC trace

For a finite program order `P` and a strict total order `T` on its events that
extends `<_P` and is TSO-consistent from a total heap, the events listed in
`T`-order form an SC trace (one thread identifier per event is supplied) whose
position order is `T`, and that trace has an SC heap execution.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC.Proofs

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.X86.MemoryModel.SparcTsoSC

universe u v w

variable {Tid : Type v} {Addr Val : Type u}

/-- The SC event of a program-order action; buffer writes (never in a program order)
are sent to stores. -/
def actEvent (t : Tid) : Act Addr Val → Silmaril.Memory.Event Tid Addr Val
  | .write x v => .store t x v
  | .read x v => .load t x v
  | .skip => .fence t
  | .bufWrite x v => .store t x v

theorem eventAct_actEvent (t : Tid) {a : Act Addr Val} (ha : a.IsPo) :
    eventAct (actEvent t a) = a := by
  cases a <;> first | rfl | exact ha.elim

section Rank

variable {E : Type w} [Fintype E] (T : E → E → Prop) [DecidableRel T]

/-- The number of `T`-predecessors. -/
def rank (a : E) : ℕ := (Finset.univ.filter (T · a)).card

variable {T}

theorem rank_lt_rank (irrefl : ∀ a, ¬ T a a) (trans : ∀ {a b c}, T a b → T b c → T a c)
    {a b : E} (hab : T a b) : rank T a < rank T b := by
  apply Finset.card_lt_card
  refine ⟨fun c hc => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact trans hc hab
  · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; exact irrefl a this

theorem rank_lt_card (irrefl : ∀ a, ¬ T a a) (a : E) : rank T a < Fintype.card E := by
  apply Finset.card_lt_card
  refine ⟨Finset.subset_univ _, fun hsub => ?_⟩
  have := hsub (Finset.mem_univ a)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; exact irrefl a this

theorem rank_lt_iff (irrefl : ∀ a, ¬ T a a) (trans : ∀ {a b c}, T a b → T b c → T a c)
    (total : ∀ a b, a ≠ b → T a b ∨ T b a) {a b : E} : rank T a < rank T b ↔ T a b := by
  refine ⟨fun hr => ?_, rank_lt_rank irrefl trans⟩
  by_cases hab : a = b
  · subst hab; omega
  · rcases total a b hab with h | h
    · exact h
    · have := rank_lt_rank irrefl trans h; omega

/-- Positions in `T`-order. -/
noncomputable def rankEquiv (irrefl : ∀ a, ¬ T a a) (trans : ∀ {a b c}, T a b → T b c → T a c)
    (total : ∀ a b, a ≠ b → T a b ∨ T b a) : E ≃ Fin (Fintype.card E) :=
  Equiv.ofBijective (fun a => ⟨rank T a, rank_lt_card irrefl a⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => ?_, by simp⟩
    by_contra hne
    have hr : rank T a = rank T b := congrArg Fin.val hab
    rcases total a b hne with h | h
    · have := rank_lt_rank irrefl trans h; omega
    · have := rank_lt_rank irrefl trans h; omega

end Rank

variable [DecidableEq Addr]

/-- Completeness of the bridge for finite program orders. -/
theorem exists_execution_of_tsoConsistent {P : Pomset.{w} (Act Addr Val)} [Finite P.E]
    (hpo : ∀ e, (P.label e).IsPo) (tid : P.E → Tid)
    {T : P.E → P.E → Prop} (total : ∀ a b, a ≠ b → T a b ∨ T b a)
    (ext : ∀ a b, P.lt a b → T a b) {h : Addr → Val}
    (hc : TsoConsistent P T (fun x => some (h x))) :
    ∃ (es : List (Silmaril.Memory.Event Tid Addr Val)) (L : SCLinearization P es),
      (∀ a b, L.order a b ↔ T a b) ∧
        ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h' := by
  classical
  have := Fintype.ofFinite P.E
  let g := rankEquiv (T := T) hc.irrefl hc.trans total
  have key : ∀ k, rank T (g.symm k) = k.val := fun k => congrArg Fin.val (g.apply_symm_apply k)
  let es : List (Silmaril.Memory.Event Tid Addr Val) :=
    List.ofFn fun i => actEvent (tid (g.symm i)) (P.label (g.symm i))
  let L : SCLinearization P es :=
    { enum := (finCongr (List.length_ofFn)).trans g.symm
      label_enum := fun i => by
        simp only [es, List.get_eq_getElem, List.getElem_ofFn, Equiv.trans_apply]
        exact (eventAct_actEvent _ (hpo _)).symm
      extends_po := fun i j hij => by
        have hr := rank_lt_rank hc.irrefl hc.trans (ext _ _ hij)
        rw [Equiv.trans_apply, Equiv.trans_apply, key, key] at hr
        rw [Fin.lt_def]; exact hr }
  have hord : ∀ a b, L.order a b ↔ T a b := fun a b => by
    rw [SCLinearization.order, Fin.lt_def]
    exact rank_lt_iff hc.irrefl hc.trans total
  have hT : L.order = T := funext fun a => funext fun b => propext (hord a b)
  refine ⟨es, L, hord, execution_iff_readsLatest.mpr (readsLatest_of_tsoConsistent L ?_)⟩
  rw [hT]; exact hc

end Silmaril.X86.MemoryModel.SparcTsoSC.Proofs
