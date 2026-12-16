module

public import Silmaril.SSA.ResourceLaws.Rules.Thms
public import Silmaril.SSA.ImplementationMaps.Names.Thms

/-! The final clauses of (I5) and (I7) for Neel Krishnaswami's
standard machine. The freshness flag is distinct from framed locality.
See NOTICES/KrishnaswamiSSA and theory §§0.5, 5.4. -/

public section

namespace SSA.ResourceLaws.Proofs

open Nom SepAlg Ref SSA.Std ImplementationMaps LocalOutcomes

variable {N : Type} [DecidableEq N] [Infinite N]

/-- Standard allocation binds the returned key. -/
theorem allocates (v : Val N) : Allocates (mach N) ⟨SEOp.alloc, v⟩ id := by
  intro w O hs o ho
  rw [SSA.Std.step_alloc] at hs
  rw [← Option.some.inj hs] at ho
  obtain ⟨a, _, _, h⟩ := ho
  exact ⟨a, w.set a v, h⟩

/-- Restriction of a returned key cannot be represented by an empty
binder, even on the empty input. -/
theorem alloc_binds (v : Val N) : ¬ Unbound (mach N) ⟨SEOp.alloc, v⟩ := by
  intro h
  let w : Heap N := emp
  obtain ⟨a, hv⟩ := (supp (𝔸 := N) w ∪ supp v).exists_notMem
  have hx := h w _ (SSA.Std.step_alloc v w) (Res.mk {a} (a, w.set a v))
    ⟨a, fun t => hv (Finset.mem_union_left _ t), fun t => hv (Finset.mem_union_right _ t), rfl⟩
  obtain ⟨y, u, e⟩ := hx
  have bad := (Res.eq_of_mk_eq_mk_empty e).2
  change Disjoint {a} (supp (𝔸 := N) ((a, w.set a v) : N × Heap N)) at bad
  rw [supp_prod, supp_name] at bad
  exact Finset.disjoint_left.mp bad (Finset.mem_singleton_self _)
    (Finset.mem_union_left _ (Finset.mem_singleton_self _))

/-- Exactly the nonfresh standard primitives have unbound outcomes. -/
theorem standard_unbound (f : SEOp) (v : (model N).ty (sig.esrc f)) :
    Unbound (mach N) ⟨f, v⟩ ↔ ¬ (specs N).fresh f := by
  constructor
  · intro h hf
    change f = .alloc at hf
    subst f
    exact alloc_binds v h
  · intro h w O hs o ho
    cases f with
    | alloc => exact (h rfl).elim
    | read =>
      obtain ⟨a, k⟩ := SSA.Std.read_ne_none (hs.trans_ne (Option.some_ne_none _))
      rw [SSA.Std.step_read, k, Option.map_some] at hs
      rw [← Option.some.inj hs] at ho
      exact ⟨a, w, ho⟩
    | write =>
      obtain ⟨l, a⟩ := v
      have k := SSA.Std.write_ne_none (hs.trans_ne (Option.some_ne_none _))
      rw [SSA.Std.step_write, ite_eq_left k] at hs
      rw [← Option.some.inj hs] at ho
      exact ⟨.unit, w.set l a, ho⟩
    | free =>
      have k := SSA.Std.free_ne_none (hs.trans_ne (Option.some_ne_none _))
      rw [SSA.Std.step_free, ite_eq_left k] at hs
      rw [← Option.some.inj hs] at ho
      exact ⟨.unit, w.erase v, ho⟩
    | ch =>
      rw [SSA.Std.step_ch] at hs
      rw [← Option.some.inj hs] at ho
      rcases ho with h | h
      · exact ⟨.inl .unit, w, h⟩
      · exact ⟨.inr .unit, w, h⟩

/-- With arbitrary freshness flags, specification validity and I9 alone
cannot enforce the last clause of I5. Keep the machine and pre/post
conditions fixed, and drop only the declaration of freshness. -/
theorem freshness_independent (N : Type) [DecidableEq N] [Infinite N] :
    ∃ sg : Specs (model N), sg.sp = (specs N).sp ∧
      (∀ f, (sg.sp f).Valid (sg.fresh f)) ∧ I9 sg ∧ ¬ sg.fresh SEOp.alloc ∧
      ∀ v : Val N, ¬ Unbound (mach N) ⟨SEOp.alloc, v⟩ := by
  let sg : Specs (model N) := { specs N with fresh := fun _ => False }
  have hv : ∀ f, (sg.sp f).Valid (sg.fresh f) :=
    fun f => valid_imp (specs_valid f) False.elim
  exact ⟨sg, rfl, hv, standard_i9 hv, id, alloc_binds⟩

end SSA.ResourceLaws.Proofs
