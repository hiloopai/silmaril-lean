module

public import Silmaril.SSA.ImplementationReset.Defs
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/-! The public result of a read survives every private reset in Krishnaswami’s heap. -/

public section

namespace SSA.Ref.ImplementationReset.Proofs

open Nom SepAlg SSA.Std RepresentationHavoc RepresentationHavoc.Cache

noncomputable section

private def env : M.env inputs := (((), (0 : ℕ)), (1 : ℕ))
private def heap (n : ℕ) : Heap ℕ := (Heap.single 0 (.num 0)).set 1 (.num n)

private theorem separate (n : ℕ) : Join (Heap.single 0 (.num 0)) (Heap.single 1 (.num n)) (heap n) :=
  Heap.join_single (by rw [Heap.single_dom, Finset.mem_singleton]; decide) _

private def fixed (n : ℕ) : LTyR M inputs result :=
  .arr _ ((pt data zero).wk.and (Assn.eqTop (.pop (SPOp.num n) .unit))) Fx.none

private theorem num_val (n : ℕ) : M.val (.pop (SPOp.num n) .unit) env = .num n := by
  simp [Model.val, M, SSA.Std.model, SSA.Std.pop]

private theorem data_val : M.val data env = 0 := by simp [data, Model.val_var, Model.var, env]
private theorem slot_val : M.val slot env = 1 := by simp [slot, Model.val_var, Model.var, env]

private theorem good (n : ℕ) : Heap.single 0 (.num 0) ∈ (pt data zero).sat env ∧
    Heap.single 1 (.num n) ∈ (ptAny slot).sat env := by
  change Heap.single 0 (.num 0) = Heap.single (M.val data env) (M.val zero env) ∧
    ∃ v, Heap.single 1 (.num n) = Heap.single (M.val slot env) v
  rw [data_val, zero, num_val, slot_val]
  exact ⟨rfl, .num n, rfl⟩

private theorem reset_value (n : ℕ) :
    ∃ O, M.M.out (reset.den env (.num n)) (heap n) = some O ∧ O.Nonempty ∧
      ∀ o ∈ O, ∃ B w, o = some (Res.mk (𝔸 := ℕ) B ((Val.num n : Val ℕ), w)) := by
  have ty := (eta_total (I := M) equivariant noInvent Heap.w1 SSA.Std.w2
    (fixed n) (layout slot) (layout_precise slot) env (.num n)).1
  have prem : heap n ∈ ((represented (fixed n) (layout slot)).set Fx.none).at env (.num n) := by
    exact ⟨_, _, ⟨(good n).1, (num_val n).symm⟩, (good n).2, separate n⟩
  obtain ⟨nf, post⟩ := ty.1 _ prem _ _ (join_emp _)
  obtain ⟨nd, nb⟩ := ty.2 _ prem _ _ (join_emp _)
  obtain ⟨B, x, w, e⟩ := Machine.exists_exit (Machine.withGhost_noInvent noInvent Heap.w1)
    ((reset.funSupports_den env).apply (.num n)) nf nb nd
  rw [reset, Machine.out, ite_eq_right nf]
  refine ⟨_, rfl, ⟨_, Or.inl ⟨B, x, w, e, rfl⟩⟩, ?_⟩
  rintro o (⟨b, y, h, exit, rfl⟩ | ⟨div, _⟩)
  · obtain ⟨b', y', h', w', eq, _, _, _, _, _, ⟨_, hy⟩, _, _⟩ := post _ _ _ exit
    change y' = M.val (.pop (SPOp.num n) .unit) env at hy
    rw [num_val] at hy
    exact ⟨b', w', congrArg some (hy ▸ eq)⟩
  · exact (nd div).elim

private theorem reset_distinguishes :
    M.M.out (reset.den env (.num 0)) (heap 0) ≠ M.M.out (reset.den env (.num 1)) (heap 1) := by
  intro eq
  obtain ⟨s, hs, ⟨o, ho⟩, h₀⟩ := reset_value 0
  obtain ⟨t, ht, _, h₁⟩ := reset_value 1
  have same := Option.some.inj (hs.symm.trans (eq.trans ht))
  obtain ⟨A, u, e₀⟩ := h₀ o ho
  obtain ⟨B, v, e₁⟩ := h₁ o (same ▸ ho)
  obtain ⟨π, hπ, _⟩ := Res.mk_eq_mk.mp (Option.some.inj (e₀.symm.trans e₁))
  have bad : (Val.num 0 : Val ℕ) = .num 1 := congrArg Prod.fst hπ
  cases bad

private theorem data_read : Returns M ((load data).den env) (heap 1) (.num 0) (heap 1) := by
  have eq := (Cache.source (𝔸 := ℕ) data zero).2.2 env _ (good 1).1 _ _ (separate 1)
  change M.M.out _ _ = M.M.out (Tree.ret (M.val zero env)) _ at eq
  rw [zero, num_val] at eq
  exact (Machine.outIs_ret _ _).of_out_eq eq

private theorem cache_read (n : ℕ) : Returns M (reader.den env (.num 0)) (heap n) (.num n) (heap n) := by
  let v : Value inputs := .pop (SPOp.num n) .unit
  have hp : Heap.single 1 (.num n) ∈ (pt slot v).sat env := by
    change _ = Heap.single (M.val slot env) (M.val v env)
    rw [slot_val, show M.val v env = _ from num_val n]
  have eq := (Cache.source (𝔸 := ℕ) slot v).2.2 env _ hp _ _ (join_comm (separate n))
  change M.M.out _ _ = M.M.out (Tree.ret (M.val v env)) _ at eq
  rw [show M.val v env = _ from num_val n] at eq
  change Returns M (((load slot).wk (A := (.base .val : sig.Ty))).den (env, Val.num 0)) _ _ _
  rw [RTm.den_wk]
  exact (Machine.outIs_ret _ _).of_out_eq eq

private theorem cache_write : Returns M ((refresh slot).den env (.num 0)) (heap 1) (.num 0) (heap 0) := by
  change Returns M (Tree.bind (M.act SEOp.write (M.val (.pair slot.wk (.var .z)) (env, Val.num 0)))
    (fun a => Tree.ret (M.val (Γ := .unit :: .base .val :: inputs) (.var (.s .z)) ((env, .num 0), a)))) _ _ _
  simp only [Model.val, Model.var, Tm.wk, Model.val_ren, M.renEnv_wk, slot_val]
  apply (Machine.outIs_ret _ _).of_out_eq
  refine Machine.out_op_bind_uniq (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) (sd := ∅)
    (a := (⟨.inl SEOp.write, (1, Val.num 0)⟩ : M.sig.Act)) (x := PUnit.unit)
    (d := fun _ => Tree.ret (Val.num 0)) (fun π _ _ => by rw [Tree.smul_ret]; rfl) ?_
  change (mach ℕ).step ⟨SEOp.write, (1, .num 0)⟩ (heap 1) = _
  have mem : 1 ∈ (heap 1).dom := Heap.mem_dom_of_eq_some (of_join_single (separate 1)).1
  rw [SSA.Std.step_write, ite_eq_left mem, heap, SSA.Std.set_set]
  rfl

private theorem cache_left : Returns M (left.den env) (heap 1) (.num 0) (heap 0) :=
  cache_write.of_out_eq (returns_bind (I := M) equivariant noInvent Heap.w1
    ((load data).supports_den env) ((refresh slot).funSupports_den env) data_read)

private theorem cache_right : Returns M (right.den env) (heap 1) (.num 0) (heap 1) := by
  change Returns M (Tree.ret (M.val zero env)) _ _ _
  rw [zero, num_val]
  exact Machine.outIs_ret _ _

private theorem read_then_reset {r : Reg} {n : ℕ}
    (hr : Returns M (r.den env) (heap 1) (.num 0) (heap n)) :
    M.M.out (((RTm.slet reader r).ssubst reset).den env) (heap 1) =
      M.M.out (reset.den env (.num n)) (heap n) := by
  have read : Returns M ((RTm.slet reader r).den env) (heap 1) (.num n) (heap n) :=
    (cache_read n).of_out_eq (returns_bind (I := M) equivariant noInvent Heap.w1
      (r.supports_den env) (reader.funSupports_den env) hr)
  rw [RTm.den_ssubst]
  exact returns_bind (I := M) equivariant noInvent Heap.w1
    ((RTm.slet reader r).supports_den env) (reset.funSupports_den env) read

theorem distinguished : ¬ AgreeReg ((RTm.slet reader left).ssubst reset)
    ((RTm.slet reader right).ssubst reset) start := by
  intro h
  have e := h env (heap 1) ⟨_, _, (good 1).1, (good 1).2, separate 1⟩ _ _ (join_emp _)
  exact reset_distinguishes ((read_then_reset cache_left).symm.trans (e.trans (read_then_reset cache_right)))

end
end SSA.Ref.ImplementationReset.Proofs
