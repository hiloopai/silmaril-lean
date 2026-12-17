module

public import Silmaril.SSA.SameToken.Iteration.Defs
public import Silmaril.SSA.SameToken.Example.Thms
public import Silmaril.SSA.UniformTotal.Example.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRLaws.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.SameToken.Iteration.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open SameToken.Example (T K input region probe post)
open TotalBounds.Example (Bit decrease)
open scoped Pointwise ProdAlg

noncomputable section

private abbrev tag (x : (model ℕ).lab K) : T.Tr ((model ℕ).lab (.prod K J)) :=
  Tree.ret (.inl x)

private theorem body_den (γ : (model ℕ).env Γ) (e : (model ℕ).lab J) :
    body.den γ e = Tree.bind (probe γ.2 γ.1.2) tag := by
  change Tree.bind ((region.wk (A := .unit)).den (γ, e)) tag = _
  rw [CTm.den_wk]
  exact congrArg (fun r => Tree.bind r tag) (SameToken.Example.region_den γ.2 γ.1.2)

/-- The actual fixed point does the read once and calls the identity handler. -/
theorem loop_den (γ : (model ℕ).env Γ) (e : (model ℕ).lab J) :
    loop.den γ e = probe γ.2 γ.1.2 := by
  change Tree.bind (Tree.dagger (body.den γ) e) Tree.ret = _
  rw [Tree.bind_ret, Tree.dagger_fix, body_den, Tree.bind_assoc]
  simp only [tag, Tree.ret_bind, Sum.elim_inl, Tree.bind_ret]

/-- Hiding the ghost admits exactly the two alternative whole locks. -/
theorem hidden (γ : (model ℕ).env Γ) (e : (model ℕ).lab J) :
    entry.ex.at γ e = {input γ.2 γ.1.2 zero (.num 0)} ∪ {input γ.2 γ.1.2 zero (.num 1)} := by
  ext q
  constructor
  · rintro ⟨n | n, h⟩
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact ⟨.inl (), h⟩
    · exact ⟨.inr (), h⟩

private theorem round_le (γ : (model ℕ).env Γ) (n : T.parts.ty Bit) (e : (model ℕ).lab J)
    {D : Finset ℕ} (hq : supp (input γ.2 γ.1.2 zero (.num (index n))).1 ⊆ D) :
    LeRet (model ℕ).Mt T.sem D ((body.wkG (A := Bit)).den (γ, n) e)
      (tag (.num (index n))) (input γ.2 γ.1.2 zero (.num (index n))).1 := by
  rw [CTm.den_wkG, body_den]
  obtain ⟨hl, ha⟩ := SameToken.Example.names hq
  have h := (SameToken.Example.probe_eq (i := index n) (o := zero) hl ha).1
  have pers : ∀ a, (model ℕ).Mt.PersAct a := Model.mt_persAct SSA.Std.localActD16 Heap.w1
  have ht : FunSupports (↑D : Set ℕ) tag := fun π _ _ => Tree.smul_ret π _
  have hv := ValidRuns.bind Heap.w1 pers mt_equivariant mt_noInvent T.sem_smul
    (Post := fun _ => Set.univ) ht subset_rfl h.valid (fun _ _ _ _ hz _ =>
      ValidRuns.ret (Machine.supports_ret_inl.mpr hz) (fun _ _ => trivial))
  exact (EquivRet.bind_of_ret Heap.w1 pers mt_equivariant mt_noInvent T.sem_smul ht subset_rfl h hv).1

/-- The semantic total premise for the ghost-weakened round. -/
theorem body_total : Lab roundPost body.wkG entry := by
  rintro ⟨γ, n⟩ e
  refine ⟨tag (.num (index n)), fun q hq D _ hp => ?_⟩
  obtain rfl : q = input γ.2 γ.1.2 zero (.num (index n)) := hq
  exact bound_return (round_le γ n e hp) rfl

/-- The semantic total premise for the exit handler. -/
theorem handler_total : Lab result handler result := by
  intro γ e
  refine ⟨Tree.ret e, fun q hq D hs _ => ?_⟩
  exact bound_return (LeR.refl (ValidRuns.ret (Machine.supports_ret_of_supp
    (Finset.subset_union_right.trans hs)) (fun _ _ => trivial))) hq

/-- The round has full run effects, including the exit-label test. -/
theorem body_effect : V4b3f8f5b.SC.CEffLabR roundPost body.wkG entry := by
  rintro π ⟨γ, n⟩ e has q hq D _ hp
  obtain rfl : q = input γ.2 γ.1.2 zero (.num (index n)) := hq
  refine V4b3f8f5b.SC.EffAtR.of_le Heap.w1 (round_le γ n e hp) ?_
  apply V4b3f8f5b.SC.EffAtR.ret (L := roundPost) (e := .inl (.num (index n))) _ has
  exact supports_iff_supp.mp (fun _ _ => rfl)

/-- The handler has the run effects of its entry. -/
theorem handler_effect : V4b3f8f5b.SC.CEffLabR result handler result := by
  exact V4b3f8f5b.SC.CEffLabR.stoup result

/-- The loop keeps its run effects even after hiding the ghost. -/
theorem loop_effect : V4b3f8f5b.SC.CEffLabR result loop entry.ex := by
  intro π γ e has q hq D _ hp
  obtain ⟨n, rfl : q = input γ.2 γ.1.2 zero (.num (index n))⟩ := hq
  obtain ⟨hl, ha⟩ := SameToken.Example.names hp
  rw [loop_den]
  refine V4b3f8f5b.SC.EffAtR.of_le Heap.w1 (SameToken.Example.probe_eq hl ha).1 ?_
  apply V4b3f8f5b.SC.EffAtR.ret (L := result) (e := .num (index n)) _ has
  exact supports_iff_supp.mp (fun _ _ => rfl)

/-- The loop has pointwise witnesses but fails uniform totality at every
environment and argument, even with the same exact token. -/
theorem loop_separation (γ : (model ℕ).env Γ) (e : (model ℕ).lab J) :
    let s := supp γ ∪ supp e
    Pointwise (T := T) (result.at γ) s (loop.den γ e) (entry.ex.at γ e) ∧
      ¬ Uniform (T := T) (result.at γ) s (loop.den γ e) (entry.ex.at γ e) := by
  intro s
  rw [loop_den, hidden]
  exact (SameToken.Example.counterexample Nat.zero_ne_one (Obs.allows_self 0 ∅) γ.2 γ.1.2 s).2.2

/-- The uniform reading of the total loop rule fails on compatible holdings. -/
theorem not_loop : ¬ Lab result loop entry.ex := by
  exact fun h => (loop_separation (((), 1), 2) ()).2 (h (((), 1), 2) ())

end
end SSA.Pool.SameToken.Iteration.Proofs
