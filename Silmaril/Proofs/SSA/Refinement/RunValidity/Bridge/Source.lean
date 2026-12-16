module

public import Silmaril.SSA.Refinement.RunValidity.Bridge.Defs
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.Refinement.LocalOutcomes.Compatibility.Thms
import Silmaril.Proofs.SSA.Refinement.RunValidity.Bridge.Names

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, decision 67.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.RunValidity.Bridge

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

theorem of_outbox (h : Outbox.Valid M sem Post Sp s c p) :
    Pool.ValidRuns M sem Post Sp s c p := by
  refine ⟨h.supports, ?_⟩
  intro E inst D q t T o hd he ho hf K σ q' hr
  obtain ⟨hn, hl, hb⟩ := h.prefixes E D q t T o hd he ho hf _ _ _ hr
  exact ⟨fun ha => (noFault_iff (along hr hf).2).mpr ⟨hn, hl⟩ (LocalOutcomes.lfault_iff.mp ha),
    h.returns E D q t T o hd he ho hf _ _ _ hr,
    fun κ r ht => hb κ r ht K (Finset.Subset.refl _)⟩

/-- Replay the run to *before* the stop. Learn the suffix's final
knowledge there, while the deposited part is still live. -/
theorem to_event (h : Pool.ValidRuns M sem Post Sp s c p) :
    RunValidity.ValidRuns M sem Post Sp s c p := by
  refine ⟨h.sup, fun E _ D q t T o hd he ho hf K σ q' hr =>
    (h.runs E D q t T o hd he ho hf K σ q' hr).out, ?_⟩
  rintro E inst D q t T o hd he ho hf ⟨K, σ, q'⟩ hr
  have hok := h.runs E D q t T o hd he ho hf _ _ _ hr
  refine ⟨fun hn => hok.nofault (LocalOutcomes.lfault_iff.mpr hn), ?_⟩
  rintro r y ⟨L, τ, q''⟩ stop suffix
  cases stop with
  | mk ht hz step _ =>
    have sub := (along suffix (step.fits ⟨_, hz⟩)).1
    have hK : K ⊆ L := (Finset.subset_union_left.trans Finset.subset_union_left).trans sub
    have hm := enlarge (M := M) hz hK (Finset.subset_union_right.trans sub)
    have run := (lift hr).trans (Sys.Reach.move hm)
    exact (h.runs (extend E) D q t T o hd (start he) ho hf _ _ _ run).stop _ _ ht

theorem to_outbox (hm : Monotone Sp) (h : Pool.ValidRuns M sem Post Sp s c p) :
    Outbox.Valid M sem Post Sp s c p := by
  refine ⟨h.sup, (to_event h).returns, ?_⟩
  intro E inst D q t T o hd he ho hf K σ q' hr
  have hok := h.runs E D q t T o hd he ho hf _ _ _ hr
  have hn := (noFault_iff (along hr hf).2).mp (fun ha => hok.nofault (LocalOutcomes.lfault_iff.mpr ha))
  exact ⟨hn.1, hn.2, fun κ r ht _ hK => hm hK (hok.stop κ r ht)⟩

end Proofs
end SSA.Refinement.RunValidity.Bridge
