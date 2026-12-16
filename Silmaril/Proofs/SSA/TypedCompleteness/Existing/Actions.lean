module

public import Silmaril.SSA.TypedCompleteness.Existing.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.Composition
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Existing.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
variable {f : SEOp} {a : (model N).ty (sig.esrc f)} {b : (model N).ty (sig.etrg f)}
  {w u : Heap N}

theorem act_exits (hs : (mach N).step ⟨f, a⟩ w = some {Res.mk ∅ (b, u)}) :
    (model N).M.Exits ((model N).act f a) w ∅ b u :=
  Machine.exits_op_iff.mpr ⟨_, hs, Set.mem_singleton _, Finset.empty_subset _,
    Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩

omit [Infinite N] in
private theorem kept {x : N} {h g : Heap N} (hj : Join h g w)
    (hx : x ∈ w.dom) (hd : Disjoint {x} g.dom) : x ∈ h.dom := by
  rw [Heap.join_dom hj, Finset.mem_union] at hx
  exact hx.resolve_right (Finset.disjoint_left.mp hd (Finset.mem_singleton_self x))

theorem covered_act (hf : f ≠ .ch ∧ f ≠ .alloc) : Covered 1 ((model N).act f a) := by
  intro w hs
  have hne : (mach N).step ⟨f, a⟩ w ≠ none := fun e => hs (Machine.faults_op_iff.mpr e)
  cases f with
  | ch => exact (hf.1 rfl).elim
  | alloc => exact (hf.2 rfl).elim
  | read =>
    obtain ⟨v, hv⟩ := SSA.Std.read_ne_none hne
    change N at a
    refine ⟨{a}, v, w, by simp, ?_⟩
    intro h g hj hd
    have ha := kept hj ((w.hdom a).mpr (by rw [hv]; exact Option.some_ne_none _)) hd
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp ((h.hdom a).mp ha)
    obtain rfl := Option.some.inj ((Heap.join_val hj hx).symm.trans hv)
    exact ⟨h, act_exits (by rw [SSA.Std.step_read, hx]; rfl), hj⟩
  | write =>
    obtain ⟨x, v⟩ := a
    refine ⟨{x}, .unit, w.set x v, by simp, ?_⟩
    intro h g hj hd
    have hx := kept hj (SSA.Std.write_ne_none hne) hd
    exact ⟨_, act_exits (by rw [SSA.Std.step_write, ite_eq_left hx]; rfl),
      Heap.join_set hj (Finset.disjoint_left.mp hd (Finset.mem_singleton_self _)) v⟩
  | free =>
    change N at a
    refine ⟨{a}, .unit, w.erase a, by simp, ?_⟩
    intro h g hj hd
    have ha := kept hj (SSA.Std.free_ne_none hne) hd
    exact ⟨_, act_exits (by rw [SSA.Std.step_free, ite_eq_left ha]; rfl), Heap.join_erase hj ha⟩

-- Invert an actual transition into the premises of the action typing rule.
theorem act_spec (hf : f ≠ .ch ∧ f ≠ .alloc) (hx : (model N).M.Exits ((model N).act f a) w ∅ b u) :
    ∃ e h h' g, h ∈ ((specs N).sp f).pre a e ∧ Join h g w ∧
      h' ∈ ((specs N).sp f).post a e b ∧ Join h' g u := by
  obtain ⟨O, hs, hm, hb, _⟩ := Machine.exits_op_iff.mp hx
  have hn : (mach N).step ⟨f, a⟩ w ≠ none := by
    change (mach N).step ⟨f, a⟩ w = some O at hs
    rw [hs]
    exact Option.some_ne_none _
  cases f with
  | ch => exact (hf.1 rfl).elim
  | alloc => exact (hf.2 rfl).elim
  | read =>
    obtain ⟨v, hv⟩ := SSA.Std.read_ne_none hn
    obtain ⟨_, rfl, rfl⟩ := SSA.Std.read_mem hv hs hm hb
    have h := join_comm (join_erase_single hv)
    exact ⟨_, _, _, _, rfl, h, ⟨rfl, rfl⟩, h⟩
  | write =>
    obtain ⟨x, v⟩ := a
    have hh := SSA.Std.write_ne_none hn
    obtain ⟨_, rfl⟩ := SSA.Std.write_mem hh hs hm hb
    obtain ⟨old, he⟩ := Option.ne_none_iff_exists'.mp ((w.hdom x).mp hh)
    have hj := join_erase_single he
    have hj' := Heap.join_set (join_comm hj) (of_join_single hj).2.1 v
    rw [set_single] at hj'
    exact ⟨.unit, _, _, _, ⟨old, rfl⟩, join_comm hj, rfl, hj'⟩
  | free =>
    have hh := SSA.Std.free_ne_none hn
    obtain ⟨_, rfl⟩ := SSA.Std.free_mem hh hs hm hb
    obtain ⟨old, he⟩ := Option.ne_none_iff_exists'.mp ((w.hdom a).mp hh)
    exact ⟨.unit, _, _, _, ⟨old, rfl⟩, join_comm (join_erase_single he), rfl, join_comm (join_emp _)⟩

theorem post_unique (hf : f ≠ .ch ∧ f ≠ .alloc) {e : (model N).ty ((specs N).sp f).G}
    {b' : (model N).ty (sig.etrg f)} {h h' : Heap N}
    (h₁ : h ∈ ((specs N).sp f).post a e b) (h₂ : h' ∈ ((specs N).sp f).post a e b') :
    b = b' ∧ h = h' := by
  cases f with
  | ch => exact (hf.1 rfl).elim
  | alloc => exact (hf.2 rfl).elim
  | read => exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  | write | free => exact ⟨rfl, Eq.trans h₁ (Eq.symm h₂)⟩

end SSA.TypedCompleteness.Existing.Proofs
