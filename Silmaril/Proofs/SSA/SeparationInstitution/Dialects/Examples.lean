module

public import Silmaril.SSA.SeparationInstitution.Dialects.Examples.Defs

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution.Dialects.Examples

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref _root_.SSA.SepAlg
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.Typed
open Silmaril.SSA.SeparationInstitution Silmaril.SSA.SeparationInstitution.Dialects
open Silmaril.SSA.SeparationInstitution.Dialects.Examples Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Examples
open scoped ProdAlg

variable (b : Base) (p : Option RacePolicy)

theorem choose_contract :
    Contract b p lower choose (fun γ => entry ((obsA T inputs ⊤ ∅).sat γ)) (post (returns Nat inputs)) :=
  compiled_region (fun r : Rgn Std.sig inputs exits => r.tr.emb T) choose (choose_valid Nat)

private theorem done (γ : I.env inputs) : (lower choose γ).Done (exitTag γ) := by
  constructor
  · have e : (choose.tr.emb T).den γ = Tree.ret (exitTag γ) := by
      rw [choose_den]
      rcases γ with ⟨_, _ | _⟩ <;> rfl
    exact (Tree.fs_val (Tree.forget_supports ((choose.tr.emb T).supports_den γ))).trans
      ((congrArg Tree.forget e).trans (Tree.forget_ret _))
  · intro a z h
    cases h

theorem finish (γ : I.env inputs) (g : Store) :
    let σ := lower choose γ
    let es := [Event.sync 0 Sync.finish]
    ∃ s', σ.Done (exitTag γ) ∧ Schedule (fun _ => false) σ g es σ g ∧
      b.observe p (start g) es s' ∧ Guarantee σ g g (post (returns Nat inputs) γ) (fun _ => false) es σ g s' := by
  let σ := lower choose γ
  let es : List (Event Slot) := [.sync 0 .finish]
  have hd := done γ
  have hs : Schedule (fun _ => false) σ g es σ g :=
    .cons (.finish (St.tree_main σ) (Or.inl ⟨_, hd.1⟩)) .nil
  have hc : ∃ c, (start g).control.step 0 .finish = .ok c := by
    simp [start, World.initial, Control.step, Control.initial, Thread.live]
  obtain ⟨c, hc⟩ := hc
  have path : (sc Slot).Path (start g) es {start g with control := c} :=
    .visible (SCStep.sync hc) (.nil _)
  let owners : Owners := fun _ => .thread 0
  have cert : Owns owners es owners := .sync (fun _ => Or.inl rfl) .nil
  have obs := b.of_sc p path
  exact ⟨_, hd, hs, obs, (choose_contract b p).owned (i := γ) ⟨rfl, rfl⟩ (join_comm (join_emp g))
    (decode_start g) cert hs obs⟩

end Silmaril.Proofs.SSA.SeparationInstitution.Dialects.Examples
