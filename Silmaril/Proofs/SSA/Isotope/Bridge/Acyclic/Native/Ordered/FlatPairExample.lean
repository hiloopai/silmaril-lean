module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatPairExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatReach.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.PairReply.Example.Thms
public import Silmaril.Semantics.NondeterministicTrace.Thms

/-! # Proofs: a reachable-ranked flat table destructuring an effectful pair reply -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatPairExample

open FlatLetCase
open LetCase.LocallyNameless (Derivation)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestPairReplyExample (Sig r Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig trun kctx_iff_runs)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

set_option backward.isDefEq.respectTransparency false

theorem checked_proof (l : Lv) (sw : Bool) : entryCheck (graph l sw) = true := by
  cases l <;> cases sw <;> decide

theorem global_rejects_proof (l : Lv) (sw : Bool) :
    Positional.Rank.check (localTargets (graph l sw)) = false := by
  cases l <;> cases sw <;> decide

theorem ranked0 (l : Lv) (sw : Bool) : ((ranks (graph l sw)).get 0).isSome = true := by
  cases l <;> cases sw <;> decide

theorem row_zero (l : Lv) (sw : Bool) (h) : (compileRankedAt (witness l sw) 0 h).toLetCase.1 = .inl (.bv 0) := by
  rw [compileRankedAt.eq_def]
  rfl

/-- The reachable compiler emits `flatTerm`. -/
theorem term_proof (l : Lv) (sw : Bool) :
    (compileReachable (witness l sw) (checked_proof l sw)).toLetCase.1 = flatTerm l sw := by
  cases sw
  · have e : (compileReachable (witness l false) (checked_proof l false)).toLetCase.1 =
        .let₂ (.op (r l) (.bv 0)) (.case (.op TSig.test (.bv 1))
          (.let₁ (.bv 1) ((compileRankedAt (witness l false) 0 (ranked0 l false)).toLetCase.1.rename
            (Fin.cases 0 (fun j => j.succ.succ.succ.succ))))
          (.let₁ (.bv 2) ((compileRankedAt (witness l false) 0 (ranked0 l false)).toLetCase.1.rename
            (Fin.cases 0 (fun j => j.succ.succ.succ.succ))))) := rfl
    rw [e, row_zero]
    rfl
  · have e : (compileReachable (witness l true) (checked_proof l true)).toLetCase.1 =
        .let₂ (.op (r l) (.bv 0)) (.case (.op TSig.test (.bv 1))
          (.let₁ (.bv 2) ((compileRankedAt (witness l true) 0 (ranked0 l true)).toLetCase.1.rename
            (Fin.cases 0 (fun j => j.succ.succ.succ.succ))))
          (.let₁ (.bv 1) ((compileRankedAt (witness l true) 0 (ranked0 l true)).toLetCase.1.rename
            (Fin.cases 0 (fun j => j.succ.succ.succ.succ))))) := rfl
    rw [e, row_zero]
    rfl

/-- The flat table's runs are the runs of `pick` (or `swapped`), tagged at the
single exit. -/
theorem run_proof (l : Lv) (sw : Bool) (δ) (ρ) :
    trun δ (dFlat l sw) ρ = trun δ (.inl (B := .empty) (dPick l sw)) ρ := by
  cases sw <;>
    simp only [trun, dFlat, dPick, Derivation.denote, LawfulMonad.pure_bind, LawfulMonad.bind_assoc,
      ] <;>
    refine congrArg (_ >>= ·) (funext fun ab => congrArg (_ >>= ·) (funext fun e => ?_)) <;>
    split <;> simp only [LawfulMonad.pure_bind] <;> rfl

section Map

universe u

variable {W T X Y : Type u} [Monoid W]

theorem mem_pure_iff (y : Y) (r : Except T Y) (v : W) :
    (r, v) ∈ Tagged.outcomes (pure y : Tagged W T Y) ↔ r = .ok y ∧ v = 1 := by
  change (r, v) = (Except.ok y, 1) ↔ _
  exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

theorem mem_map_iff (f : X → Y) (p : Tagged W T X) (r : Except T Y) (w : W) :
    (r, w) ∈ Tagged.outcomes (f <$> p) ↔
      (∃ t, r = .error t ∧ (.error t, w) ∈ p.outcomes) ∨ ∃ a, r = .ok (f a) ∧ (.ok a, w) ∈ p.outcomes := by
  rw [map_eq_bind_pure_comp, Tagged.mem_bind]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨a, u, v, ha, hv, huv⟩
    rw [Function.comp_apply, mem_pure_iff] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨a, rfl, by rw [← huv, mul_one]; exact ha⟩
  · rintro ⟨a, rfl, ha⟩
    exact ⟨a, w, 1, ha, (mem_pure_iff _ _ _).mpr ⟨rfl, rfl⟩, mul_one w⟩

/-- Mapping by an injective function preserves and reflects outcome inclusion. -/
theorem map_subset_iff (f : X → Y) (hf : Function.Injective f) (p q : Tagged W T X) :
    Tagged.outcomes (f <$> p) ⊆ Tagged.outcomes (f <$> q) ↔ Tagged.outcomes p ⊆ Tagged.outcomes q := by
  constructor
  · rintro h ⟨e, w⟩ hm
    cases e with
    | error t =>
      rcases (mem_map_iff f q _ _).mp (h ((mem_map_iff f p _ _).mpr (.inl ⟨t, rfl, hm⟩))) with
        ⟨t', e, hq⟩ | ⟨a, e, _⟩
      · cases e; exact hq
      · cases e
    | ok a =>
      rcases (mem_map_iff f q _ _).mp (h ((mem_map_iff f p _ _).mpr (.inr ⟨a, rfl, hm⟩))) with
        ⟨t', e, _⟩ | ⟨a', e, hq⟩
      · cases e
      · cases hf (Except.ok.inj e)
        exact hq
  · rintro h ⟨e, w⟩ hm
    rcases (mem_map_iff f p _ _).mp hm with ⟨t, rfl, hp⟩ | ⟨a, rfl, hp⟩
    · exact (mem_map_iff f q _ _).mpr (.inl ⟨t, rfl, h hp⟩)
    · exact (mem_map_iff f q _ _).mpr (.inr ⟨a, rfl, h hp⟩)

end Map

open LetCase.LocallyNameless (Refinement)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestPairReplyExample (pick swapped pick_iff swapped_not)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => Ty.product N N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (LetCase.Ordered.caseTheory T) Δa

theorem pick_term (l : Lv) : pickTerm l false = (pick l).term true := rfl
theorem swapped_term (l : Lv) : pickTerm l true = (swapped l).term true := rfl

/-- Native ordered replay between two such flat tables is LetCase refinement of
the corresponding `pick`/`swapped` terms: the flat runs are their runs, tagged
by the injective exit packing. -/
theorem exitLe_iff_pick_proof (l l' : Lv) (sw sw' : Bool) :
    ExitLe Δa exits (graph l sw).erase (graph l' sw').erase ↔ Ref (pickTerm l sw) (pickTerm l' sw') N := by
  have h1 := FlatLetCase.exitLe_iff_refine (witness l sw) (checked_proof l sw) (witness l' sw')
    (checked_proof l' sw')
  rw [term_proof, term_proof] at h1
  have f_inj : Function.Injective (fun a => (Semantics.CoproductModel.coprodEquiv N Ty.empty).symm (Sum.inl a) :
      LetCase.Structural.Finite.Stop.PureAtom.CVal Unit Sig N → _) :=
    (Equiv.injective _).comp Sum.inl_injective
  have runs : (∀ δ ρ, Tagged.outcomes (trun δ (dFlat l sw) ρ) ⊆ Tagged.outcomes (trun δ (dFlat l' sw') ρ)) ↔
      ∀ δ ρ, Tagged.outcomes (trun δ (dPick l sw) ρ) ⊆ Tagged.outcomes (trun δ (dPick l' sw') ρ) := by
    simp only [run_proof]
    exact forall₂_congr fun δ ρ => map_subset_iff _ f_inj _ _
  exact h1.trans ((kctx_iff_runs (dFlat l sw) (dFlat l' sw')).trans
    (runs.trans (kctx_iff_runs (dPick l sw) (dPick l' sw')).symm))

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.FlatPairExample
