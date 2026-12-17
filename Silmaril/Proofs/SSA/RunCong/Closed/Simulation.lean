module

public import Silmaril.SSA.RunCong.Closed.Defs
public import Silmaril.SSA.Refinement.SchedulerAdequacy.Thms

public section

namespace SSA.Pool.RunCong.Closed.Proofs

open Nom SepAlg
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {s D : Finset A} {w : W} {t : A}
  {c d : Tree (thrSigF A F S).R X} {p g : Part A W F} {τ : Tok A F}

open Refinement.ClosedOutcomes

variable {st st' : St A S X} {σ σ' : Cfg A S W F X} {B D' : Finset A} {w' : W}

theorem iff_related : RelRuns M sem Q t g D st w σ ↔ Related M sem Q t g D st w σ := by
  constructor
  · intro h
    refine ⟨h.corr, h.whole, fun path => ?_, h.runs⟩
    have hv := h.valid.reach ((reach_still_iff (u' := PUnit.unit)).mpr ⟨_, path⟩)
    exact ⟨hv.here.2, hv.here.1.sup⟩
  · intro h
    refine ⟨h.corr, h.whole, ?_, h.runs⟩
    rintro ⟨K, ρ, ⟨⟩⟩ hr
    obtain ⟨B, path⟩ := reach_still_iff.mp hr
    obtain ⟨ok, sup⟩ := h.future path
    obtain ⟨_, _, h', _, _⟩ := Related.run_back path st w h
    exact ⟨⟨⟨_, h'.whole.choose_spec⟩, ok.nofault, sup⟩, ok⟩

theorem init (hv : Valid M sem (Env.still X g) Q (fun _ => ∅) t (D, Cfg.closed t c p, .unit))
    (fit : FitsAt sem (Cfg.closed t c p) g (w, τ)) (ids : τ.2.2.dom ⊆ D) (ht : t ∈ D) :
    RelRuns M sem Q t g D (St.init c.forget) w (Cfg.closed t c p) := by
  have hc := hv.here.1.sup t c p (FMap.val_single_self _ _)
  refine ⟨Related.init_corr hc ht, ⟨τ, fit⟩, hv, fun τ' hf => ?_⟩
  obtain rfl : τ' = τ := (Prod.mk.inj (hf.prod.func fit.prod)).2
  exact ids

end SSA.Pool.RunCong.Closed.Proofs
