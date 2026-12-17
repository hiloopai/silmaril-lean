module

import Silmaril.SSA.BasePreservation.ObservedHeaps.Thms
import Silmaril.SSA.BasePreservation.ObservationRelay.Example.Thms

/-! Public clients for Neel Krishnaswami's standard heap and base S2. -/

open SSA SSA.Ref SSA.Std SSA.BaseStructure Standard SSA.BasePreservation Escape
open SSA.HeapTypicality SSA.SepAlg

variable {Γ Δ : Ctx sig} (σ : Subst Γ Δ) {p : Parameters.Code ℕ Γ} {d n : ℕ}

-- Construct both missing premises. No visibility test or external witness.
example (path : Observed.Path p.A d n p.c) (ordinary : ∀ γ, p.P.sat γ ⊆ Observed.safe p.c γ)
    (post : LocalPost n p.c p.P (freshExit p.Q)) :
    ∃ t, Proven (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one) t (p.P.substS σ) Fx.nbOnly) ∧
      Proven (.eqReg (.arr p.A .top .one) (p.c.subst σ) t (p.P.substS σ)) :=
  ⟨_, Observed.strong σ path p.exactPre post, Observed.compare σ path ordinary⟩

-- There is a zero footprint at the alias only.
example : Heap.single 3 (.num 0) ∈ (ObservedHeaps.offer ℕ []).sat ((((), 3), 3), 3) :=
  (ObservedHeaps.offer_iff (N := ℕ) (Γ := []) () 3 3 3 _).mpr ⟨rfl, .inr ⟨rfl, rfl⟩⟩

example :
    let u := ObservedHeaps.code ℕ
    IsolatedCell.Remaining u ∧ ProducerTest.Escaping u ∧
      ¬ ObservationRelay.Ready u (ObservationRelay.relay false u.c) ∧
      ¬ On (specs ℕ) (effects ℕ) (fun r => r ≠ .opFresh) (ProtectedNames.trial u) ∧
      Proven (ProducerTest.fresh u) :=
  ⟨ObservedHeaps.remaining ℕ, ObservedHeaps.escaping ℕ, ObservedHeaps.stopped ℕ, ObservedHeaps.needs_fresh ℕ,
    Observed.fresh (p := ObservedHeaps.code ℕ) ObservedHeaps.path
      (by rintro γ _ rfl; exact ObservedHeaps.safe_empty γ) (ObservedHeaps.trial ℕ)⟩

example (m : Mode) (φ : Fx) :
    ¬ Proven (.reg m (.arr Coarse.Data (freshExit ((Weakening.result ℕ).substS (Subst.ofRen Ren.wk).lift.lift)) .one)
      ((ObservedHeaps.program ℕ []).wk (A := Addr)) .emp φ) :=
  ObservedHeaps.no_direct 0 rfl

-- Distinguish a rejected *input* from a rejected *result*. Here the guard
-- is disabled on the alias. A different proof still compares the whole terms.
open ObservationRelay Nom
example (x : ℕ) : emp ∉ Observed.safe (FreshReply.program ℕ) ((), x) := by
  rintro ⟨_, _, _, g, rfl, k, j⟩
  obtain rfl := join_func (join_comm j) (join_emp g)
  have h := k x (fun _ => by rw [supp_unit]; exact Finset.disjoint_empty_right _) _ rfl _ (join_emp _)
  obtain ⟨_, _, _, ⟨_, fr⟩, _⟩ := h
  change Disjoint (supp (𝔸 := ℕ) x) (supp (𝔸 := ℕ) (((), x) : (model ℕ).env [Addr])) at fr
  rw [supp_prod, supp_name, Finset.disjoint_singleton_left] at fr
  exact fr (Finset.mem_union_right _ (Finset.mem_singleton_self _))

example : Proven (.eqReg (.arr .unit .top .one) (FreshReply.program ℕ)
    (StagedObservation.stage true (FreshReply.program ℕ)) .emp) :=
  FreshReply.whole ℕ

variable {l k : sig.LTy} {L : LTyR (model ℕ) Γ l} {M V : LTyR (model ℕ) Γ k}
  {s t : RTm (model ℕ) Γ l (.lab k)} {B : sig.Ty} {U : LTyR (model ℕ) (B :: Γ) k}

example (a : Observed.Checked (.eqLab L s t M)) (b : Observed.Checked (.eqLab L s t V)) :
    Proven (.eqLab L s t (M.meet V)) := Observed.meet a b

example (a : Observed.Checked (.eqLab L.wk s.wk t.wk U)) :
    Proven (.eqLab L s t U.ex) := Observed.ex a

#print axioms SSA.HeapTypicality.Observed.equation
#print axioms SSA.HeapTypicality.Observed.ex
#print axioms SSA.BasePreservation.ObservedHeaps.comparison
#print axioms SSA.BasePreservation.ObservedHeaps.needs_fresh
