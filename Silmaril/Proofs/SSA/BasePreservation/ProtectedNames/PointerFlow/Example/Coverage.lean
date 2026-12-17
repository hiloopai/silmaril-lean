module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.PointerFlow.Example.Pair
public import Silmaril.SSA.BasePreservation.ObservationRelay.Thms
public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Example.Thms

/-! As in the observation-relay example, disjoint edits retain
the label of the stoup binding. Staging cannot remove its inhale. -/

public section
namespace SSA.BasePreservation.PointerFlow.Example.Proofs
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {i : sig.CTy}

private theorem embedded (t : LTm sig Γ l i) :
    ProtectedNames.Check false (Conservativity.Sequential.embed (model N) t) := by
  induction t <;> simp_all [ProtectedNames.Check, Conservativity.Sequential.embed]

private theorem retained {r t : RTm (model N) [] (.arr Addr) .reg}
    (e : ChangeExits.Edit r t) (h : r = program N []) :
    ∃ u, t = .slet (.lam (echo N [])) u := by
  subst r
  cases e with
  | same | slet => exact ⟨_, rfl⟩
  | contract a => cases a with | value _ g => exact False.elim g
  | expand a =>
    obtain ⟨v, _, eq⟩ := a.toContract.reflect
    have f := embedded (N := N) v
    rw [eq] at f
    exact (outside f.1.2.1).elim

theorem outside_relay {t : RTm (model N) [] (.arr Addr) .reg}
    (e : ChangeExits.Edit (code N).c t) (cross : Bool) :
    ¬ ObservationRelay.Ready (code N) (ObservationRelay.relay cross t) := by
  obtain ⟨u, rfl⟩ := retained e rfl
  rintro (h | ⟨h, _⟩) <;> exact outside h.1.2.1

theorem remaining : IsolatedCell.Remaining (code N) := by
  have no (b : Bool) (t : RTm (model N) [] (.arr Addr) .reg) (e : ChangeExits.Edit (code N).c t) :
      ¬ ProtectedNames.Check b t := by
    obtain ⟨u, rfl⟩ := retained e rfl
    exact fun h => outside h.1.2.1
  exact ⟨no true, .inr ⟨fun γ _ => Visibility.Example.visible N γ, no false⟩⟩

theorem escaping : ProducerTest.Escaping (code N) := by
  refine ⟨⟨(), emp, rfl⟩, ?_⟩
  intro γ _ y v w _ h
  have eq := h.1
  change v = (model N).val (Γ := [Addr]) (.var .z) (γ, y) at eq
  rw [Model.val_var] at eq
  change v = y at eq
  subst v
  change y ∈ supp (𝔸 := N) (y, w)
  rw [supp_prod, supp_name]
  exact Finset.mem_union_left _ (Finset.mem_singleton_self _)

end SSA.BasePreservation.PointerFlow.Example.Proofs
