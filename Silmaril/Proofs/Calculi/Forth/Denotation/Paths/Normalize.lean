module

public import Silmaril.Calculi.Forth.Denotation.Tree.Thms
public import Silmaril.Calculi.Forth.Effects.Thms
public import Silmaril.Proofs.Calculi.Forth.Denotation.Paths.Observe

/-!
# Recovering the silent prefix before a return or request

The fixpoint equation alone leaves the value of a silent loop unconstrained.
For a defined root, partial iteration in `ITree.out_iterate` gives a finite
derivation that we can follow back to the machine.
-/

@[expose] public section
namespace Silmaril.Calculi.Forth.Denotation.Proofs
open Effects Elgot

variable {A N P W : Type} {rules : Rules A N P} {c d : Config A N P W}

theorem allows {spec : PrimSpec A P W} {s : Dispatch A N P W} {r : Result A N P W}
    (hd : dispatch rules c = s) : Step rules spec c r ↔ s.Allows spec r := by
  rw [step_dispatch_iff, hd]

abbrev Silent (rules : Rules A N P) :=
  Relation.ReflTransGen (fun c d : Config A N P W => dispatch rules c = .step (.inr d))

theorem Silent.tree (h : Silent rules c d) : tree rules c = tree rules d := by
  induction h with
  | refl => rfl
  | tail _ hd ih => exact ih.trans (tree_step hd)

def Ready (rules : Rules A N P) (c : Config A N P W) : Prop :=
  (∃ v, dispatch rules c = .step (.inl v)) ∨ ∃ p rest, dispatch rules c = .request p rest

private theorem readyOrNext (rules : Rules A N P) (c : Config A N P W) :
    Ready rules c ∨ ∃ d, dispatch rules c = .step (.inr d) := by
  cases hd : dispatch rules c with
  | request p rest => exact .inl (.inr ⟨p, rest, hd⟩)
  | step r =>
    cases r with
    | inl v => exact .inl (.inl ⟨v, hd⟩)
    | inr d => exact .inr ⟨d, rfl⟩

private theorem silentLayer (hd : dispatch rules c = .step (.inr d)) :
    ITree.normalizeStep (stepM rules request) (stepM rules request c) =
      Part.some (.inr (stepM rules request d)) := by
  have he : stepM rules request c = ITree.ret (.inr d) := by rw [stepM, hd]; rfl
  simp [ITree.normalizeStep, he]

private theorem normalizes {t u}
    (hr : Elgot.Part.Runs (ITree.normalizeStep (stepM rules (request (W := W)))) t u)
    (ht : t = stepM rules request c) : ∃ d, Silent rules c d ∧ Ready rules d := by
  induction hr generalizing c with
  | done he =>
    rcases readyOrNext rules c with hv | ⟨d, hd⟩
    · exact ⟨c, .refl, hv⟩
    · simp [ht, silentLayer hd] at he
  | more he _ ih =>
    rcases readyOrNext rules c with hv | ⟨d, hd⟩
    · exact ⟨c, .refl, hv⟩
    · simp only [ht, silentLayer hd, Part.mem_some_iff, Sum.inr.injEq] at he
      obtain ⟨e, path, hv⟩ := ih he
      exact ⟨e, path.head hd, hv⟩

theorem front (h : tree rules c ≠ ITree.diverge) :
    ∃ d, Silent rules c d ∧ Ready rules d := by
  have he : ITree.out (tree rules c) ≠ Part.none := fun he =>
    h ((ITree.out_eq_none_iff _).mp he)
  obtain ⟨u, hu⟩ := Part.ne_none_iff.mp he
  change ITree.out (iter (stepM rules request) c) = _ at hu
  rw [ITree.out_iterate] at hu
  exact normalizes ((Elgot.Part.mem_iter_iff _ _ u).mp (by rw [hu]; simp)) rfl

theorem requestPrefix {p : P} {st : Store A W} {k}
    (he : tree rules c = ITree.vis (.prim p st) k) :
    ∃ d rest, Silent rules c d ∧ dispatch rules d = .request p rest ∧
      rest.store = st ∧ (fun a => residual rules (resume rest a)) = k := by
  obtain ⟨d, path, hv⟩ := front (he ▸ ITree.vis_ne_diverge _ _)
  rw [path.tree] at he
  rcases hv with ⟨v, hd⟩ | ⟨q, rest, hd⟩
  · exact (ITree.ret_ne_vis _ _ _ ((tree_step hd).symm.trans he)).elim
  · obtain ⟨rfl, hs, hk⟩ := sameRequest ((tree_request hd).symm.trans he)
    exact ⟨d, rest, path, hd, hs, hk⟩

end Silmaril.Calculi.Forth.Denotation.Proofs
