module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Triple
import Silmaril.Proofs.SSA.RAMovingFrame.Outcomes

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

variable {shift : Bool} {P : Set (WStore A V)} {Q : Set (X × WStore A V)} {s : Finset A}

/-- The exact specification triple gives the implementation triple with the
least postcondition closed under the chosen history comparison. -/
theorem logRefAt_triple (ref : ∀ h ∈ P, LogRefAt shift c d h)
    (hq : Supports (↑s : Set A) Q) (tr : (raW A V).Triple d P Q) :
    (raW A V).Triple c P (upLogs shift Q) := by
  apply Triple.intro raW_equivariant (supports_upLogs hq) s
  intro h hp g w j
  obtain ⟨safe, ex, _⟩ := (ref h hp).resolve_left (tr h hp _ _ (join_emp h)).1
  refine ⟨raW_persInv.not_faults ⟨acts_true _, safe⟩ j, ?_⟩
  intro B z m run dis
  obtain ⟨l, jl, r⟩ := aloneExit run j safe
  obtain ⟨p, ⟨_, _, _, spec, eq⟩, rel⟩ := ex _ ⟨B, z, l, r, rfl⟩
  obtain ⟨k, ek, order⟩ := logOrder_rep rel
  obtain ⟨B', z', k', e', eq', d'⟩ := spec.exists_rep_disjoint raW_equivariant s
  obtain ⟨k'', jk, post⟩ := tr.exits hq hp (join_emp h) e' (by simpa [NomSepAlg.supp_emp] using d')
  rw [join_cancel jk (join_emp k')] at post
  obtain ⟨π, pair, fix, _⟩ := Res.exists_perm_of_mk_eq ((eq.trans eq').symm.trans ek) s d'
    (dis.mono_right Finset.subset_union_right)
  refine ⟨l, jl, k, order, ?_⟩
  change (z, k) ∈ Q
  rw [← pair, ← hq π (fun a ha => fix a ha)]
  exact Set.smul_mem_smul_set post

/-- No blocking is possible in raW. Non-divergence transfers under the same closure. -/
theorem logRefAt_total (ref : ∀ h ∈ P, LogRefAt shift c d h)
    (hq : Supports (↑s : Set A) Q) (tr : (raW A V).TripleTotal d P Q) :
    (raW A V).TripleTotal c P (upLogs shift Q) := by
  refine ⟨logRefAt_triple ref hq tr.1, fun h hp g w j => ⟨?_, ?_⟩⟩
  · obtain ⟨safe, _, div⟩ := (ref h hp).resolve_left (tr.1 h hp _ _ (join_emp h)).1
    exact fun r => (tr.2 h hp _ _ (join_emp h)).1 (div (aloneDiv r j safe))
  · rintro ⟨_, _, a, _, _, _, blocked⟩
    exact raW_not_blocked a _ blocked

end Silmaril.Proofs.SSA.RAMovingFrame
