module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Write

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

private theorem aloneExit {g w m : WStore A V} {z : X}
    (e : (raW A V).Exits c w B z m) (j : Join h g w) (s : ¬ (raW A V).Faults c h) :
    ∃ l, Join l g m ∧ (raW A V).Exits c h B z l := by
  induction e generalizing h with
  | ret => exact ⟨h, j, .ret ..⟩
  | step st _ ih =>
    obtain ⟨k, jk, _, sk⟩ := raW_persInv.frame ⟨acts_true _, s⟩ j st
    obtain ⟨l, jl, el⟩ := ih jk sk
    exact ⟨l, jl, .step (raW_persInv.step_alone ⟨acts_true _, s⟩ j st jk) el⟩

private theorem aloneDiv {g w : WStore A V}
    (dv : (raW A V).Diverges c w) (j : Join h g w) (s : ¬ (raW A V).Faults c h) :
    (raW A V).Diverges c h := by
  refine ⟨fun c h => ∃ w, Join h g w ∧ ¬ (raW A V).Faults c h ∧ (raW A V).Diverges c w,
    ⟨w, j, s, dv⟩, ?_⟩
  rintro _ _ ⟨_, j, s, d⟩
  rcases d.unfold with bot | ⟨B, c', w', st, tail⟩
  · exact .inl bot
  obtain ⟨k, jk, _, sk⟩ := raW_persInv.frame ⟨acts_true _, s⟩ j st
  exact .inr ⟨B, c', k, raW_persInv.step_alone ⟨acts_true _, s⟩ j st jk, w', jk, sk, tail⟩

variable {P : Set (WStore A V)} {Q R : Set (X × WStore A V)} {s t : Finset A}

/-- Transport a separation triple from replays on owned parts. The postcondition
may abstract the log. No visibility restriction on the external fixed frame. -/
theorem replay_triple (r : ∀ h ∈ P, Replay c h d h)
    (hq : Supports (↑s : Set A) Q) (hr : Supports (↑t : Set A) R)
    (post : ∀ C z l m, Tracks C l.val m.val → (z, m) ∈ Q → (z, l) ∈ R)
    (spec : (raW A V).Triple d P Q) : (raW A V).Triple c P R := by
  apply Triple.intro raW_equivariant hr s
  intro h hp g w j
  have replay := r h hp
  have safe : ¬ (raW A V).Faults c h := fun f => (spec h hp _ _ (join_emp h)).1 (replay.faults f)
  refine ⟨raW_persInv.not_faults ⟨acts_true _, safe⟩ j, ?_⟩
  intro B z u e dis
  obtain ⟨l, jl, el⟩ := aloneExit e j safe
  obtain ⟨C, m, em, tr⟩ := replay.exits el
  have ds : Disjoint B (supp (𝔸 := A) (emp : WStore A V) ∪ s) := by
    rw [NomSepAlg.supp_emp, Finset.empty_union]
    exact dis.mono_right Finset.subset_union_right
  obtain ⟨m', jm, qm⟩ := spec.exits hq hp (join_emp h) em ds
  rw [join_cancel jm (join_emp m)] at qm
  exact ⟨l, jl, post C z l m tr qm⟩

/-- Local replay also transports total correctness, including non-divergence. -/
theorem replay_total (r : ∀ h ∈ P, Replay c h d h)
    (hq : Supports (↑s : Set A) Q) (hr : Supports (↑t : Set A) R)
    (post : ∀ C z l m, Tracks C l.val m.val → (z, m) ∈ Q → (z, l) ∈ R)
    (spec : (raW A V).TripleTotal d P Q) : (raW A V).TripleTotal c P R := by
  have tr := replay_triple r hq hr post spec.1
  refine ⟨tr, fun h hp g w j => ⟨?_, ?_⟩⟩
  · intro dv
    have own := aloneDiv dv j (tr h hp _ _ (join_emp h)).1
    exact (spec.2 h hp _ _ (join_emp h)).1 ((r h hp).diverges own)
  · rintro ⟨_, _, a, _, _, _, blocked⟩
    exact raW_not_blocked a _ blocked

end Silmaril.Proofs.SSA.RAMovingFrame
