module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Outcomes
import Silmaril.Proofs.SSA.RAMovingFrame.Replay

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

variable {Y : Type} [Nominal A Y] {f g : X → Tree (raSig A V).R Y}
  {s t : Finset A} {shift : Bool}

/-- Restore the private-name scope after sequencing. -/
theorem logOrder_nu (B : Finset A) {o p : Res A (X × WStore A V)}
    (m : LogOrder shift o p) : LogOrder shift (Res.nu B o) (Res.nu B p) := by
  obtain ⟨N, z, h, k, rfl, rfl, e⟩ := m
  rw [Res.nu_mk, Res.nu_mk]
  exact ⟨_, z, h, k, rfl, rfl, e⟩

private theorem representative {z : X} (r : LogRefAt shift c d h)
    (sd : ¬ (raW A V).Faults d h) (ex : (raW A V).Exits c h B z k) (D : Finset A) :
    ∃ m B' z' l, Logs shift k m ∧ (raW A V).Exits d h B' z' l ∧
      Res.mk B (z, m) = Res.mk B' (z', l) ∧ Disjoint B' D := by
  obtain ⟨p, ⟨_, _, _, run, eq⟩, lo⟩ := (r.resolve_left sd).2.1 _ ⟨B, z, k, ex, rfl⟩
  obtain ⟨m, em, cm⟩ := logOrder_rep lo
  obtain ⟨B', z', l, e, he, dis⟩ := run.exists_rep_disjoint raW_equivariant D
  exact ⟨m, B', z', l, cm, e, em.symm.trans (eq.trans he), dis⟩

/-- A common continuation may use any RA actions, including allocation. -/
theorem logRefAt_bind_left (hc : Supports (↑s : Set A) c) (hf : FunSupports (↑t : Set A) f)
    (r : LogRefAt shift c d h) : LogRefAt shift (Tree.bind c f) (Tree.bind d f) h := by
  by_cases fault : (raW A V).Faults (Tree.bind d f) h
  · exact .inl fault
  have sd := not_faults_of_bind raW_equivariant hf fault
  obtain ⟨sc, _, dv⟩ := r.resolve_left sd
  right
  refine ⟨?_, ?_, ?_⟩
  · intro err
    rcases Halts.of_bind raW_equivariant raW_equivariant.fault hc err t with
      bad | ⟨B, z, k, e, dis, bad⟩
    · exact sc bad
    obtain ⟨m, B', z', l, ⟨C, _, tr⟩, e', eq, dis'⟩ := representative r sd e t
    have bad' := Halts.transport raW_equivariant raW_equivariant.fault hf eq dis dis'
      (tracks_faults tr bad)
    exact fault (Halts.bind_right hf e' dis' bad')
  · rintro _ ⟨_, _, _, run, rfl⟩
    obtain ⟨B, z, k, N, y, u, e, tail, dis, he⟩ := run.of_bind raW_equivariant hc t
    obtain ⟨m, B', z', l, ⟨C, plain, tr⟩, e', eq, dis'⟩ := representative r sd e t
    obtain ⟨u', tail', fin⟩ := tracks_exits tr tail
    obtain ⟨_, _, _, follow, he'⟩ := tail'.transport raW_equivariant raW_noInvent hf eq
      (dis.mono_left Finset.subset_union_left) dis'
    exact ⟨_, ⟨_, _, _, e'.bind hf dis' follow, he'⟩, B ∪ N, y, u, u', he, rfl, C, plain, fin⟩
  · intro rdiv
    rcases rdiv.of_bind raW_equivariant hc t with left | ⟨B, z, k, e, dis, tail⟩
    · exact (dv left).bind_left raW_equivariant hf
    obtain ⟨m, B', z', l, ⟨C, _, tr⟩, e', eq, dis'⟩ := representative r sd e t
    exact Diverges.bind_right hf e' dis'
      ((tracks_diverges tr tail).transport raW_equivariant hf eq dis dis')

/-- Changing the continuation requires refinement only at exits of the prefix. -/
theorem logRefAt_bind_right (hc : Supports (↑s : Set A) c) (hg : FunSupports (↑t : Set A) g)
    (next : ∀ B z k, (raW A V).Exits c h B z k → LogRefAt shift (f z) (g z) k) :
    LogRefAt shift (Tree.bind c f) (Tree.bind c g) h := by
  by_cases fault : (raW A V).Faults (Tree.bind c g) h
  · exact .inl fault
  have sc := not_faults_of_bind raW_equivariant hg fault
  have sg {B z k} (e : (raW A V).Exits c h B z k) (dis : Disjoint B t) :
      ¬ (raW A V).Faults (g z) k :=
    fun bad => fault (Halts.bind_right hg e dis bad)
  refine .inr ⟨?_, ?_, ?_⟩
  · intro err
    rcases Halts.of_bind raW_equivariant raW_equivariant.fault hc err t with
      bad | ⟨B, z, k, e, dis, bad⟩
    · exact sc bad
    exact ((next _ _ _ e).resolve_left (sg e dis)).1 bad
  · rintro _ ⟨_, _, _, run, rfl⟩
    obtain ⟨B, z, k, N, y, u, e, tail, dis, he⟩ := run.of_bind raW_equivariant hc t
    have dis' := dis.mono_left Finset.subset_union_left
    obtain ⟨_, ⟨N', y', u', follow, rfl⟩, lo⟩ :=
      ((next _ _ _ e).resolve_left (sg e dis')).2.1 _ ⟨N, y, u, tail, rfl⟩
    refine ⟨_, ⟨_, _, _, e.bind hg dis' follow, rfl⟩, ?_⟩
    rw [he, ← Res.nu_mk, ← Res.nu_mk]
    exact logOrder_nu B lo
  · intro rdiv
    rcases rdiv.of_bind raW_equivariant hc t with left | ⟨B, z, k, e, dis, tail⟩
    · exact left.bind_left raW_equivariant hg
    exact Diverges.bind_right hg e dis (((next _ _ _ e).resolve_left (sg e dis)).2.2 tail)

end Silmaril.Proofs.SSA.RAMovingFrame
