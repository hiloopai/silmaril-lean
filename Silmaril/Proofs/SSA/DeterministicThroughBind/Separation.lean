module

public import Silmaril.SSA.DeterministicThroughBind.Defs
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
import Silmaril.Proofs.SSA.DeterministicThroughBind.Safety
import Silmaril.SSA.Refinement.OpenLock.Whole.Thms

/-! The constant true divergence test is insensitive to renaming. Use the
standard still observer from Neel Krishnaswami's model. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.DeterministicThroughBind.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {D K : Finset A} {t ℓ : A} {T : Tbl A W F} {o : Option F} {p : Part A W F}
  {c : Tree (thrSigF A F S).R X} {σ : Cfg A S W F X}

theorem no_div {u : Finset A × Cfg A S W F X × E.Q}
    (quiet : ∀ B N l acc q', ¬ E.move q B N l acc q') (empty : σ.pool.dom = ∅)
    (h : ShLeB387 M sem E D u (K, σ, q)) : ¬ (sys M sem E).Div u := by
  intro hd
  obtain ⟨_, reach, _, div⟩ := h.fin (fun _ => True) true
    ⟨fun _ _ _ => .inr (fun _ => trivial), fun _ _ _ _ _ => trivial⟩
    ⟨u, .refl u, trivial, fun _ => hd⟩
  have none : ∀ v, ¬ (sys M sem E).step (K, σ, q) v := by
    intro v st
    cases st with
    | mk _ step _ => exact Finset.notMem_empty _ (empty ▸ step.mem_pool)
  rcases reach.cases_head with rfl | ⟨v, step | ⟨_, move⟩, _⟩
  · rcases (div rfl).unfold with ⟨_, _, bot⟩ | ⟨v, st, _⟩
    · exact Finset.notMem_empty _ (empty ▸ FMap.mem_dom_of_eq_some bot)
    · exact none v st
  · exact none v step
  · cases move with | mk _ env _ _ => exact quiet _ _ _ _ _ env

end SSA.DeterministicThroughBind.Proofs

namespace SSA.DeterministicThroughBind.Lock.Proofs

open Nom SepAlg Pool Refinement.OpenLock
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {ℓ t : A} {x : X} {D : Finset A} {p : Resource A}

local notation "mach" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "R" => Standard.emptyInv A

theorem whole_support (hl : ℓ ∈ D) : supp (whole ℓ) ⊆ D :=
  supports_iff_supp.mp (supports_cell hl (supports_iff_supp.mp (fun _ _ => rfl)))

theorem start (hl : ℓ ∈ D) (ht : t ∈ D) :
    Start (Pool.Env.still X (emp : Resource A)) D (heldTbl ℓ R) t (whole ℓ) none PUnit.unit := by
  have hR : supp R ⊆ D := supports_iff_supp.mp (fun _ _ => rfl)
  exact ⟨Pool.Env.still_named (by rw [supp_emp]; exact Finset.empty_subset _), ht, (start_held (X := X) (W := Heap A) hl ht hR).tbl,
    whole_support hl, fun _ h => (nomatch h), fun _ _ => rfl⟩

omit [Nominal A X] in
theorem fits (ℓ t : A) (c : Code A X) :
    FitsAt sem (Cfg.one (heldTbl ℓ R) t c (whole ℓ) none) emp (whole ℓ) :=
  Whole.repartition (fitsAt_held (Std.precise R) c) (halves ℓ) (join_emp _)

end SSA.DeterministicThroughBind.Lock.Proofs
