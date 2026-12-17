module

public import Silmaril.Proofs.SSA.BasePreservation.InlineModel.RegionEquations
public import Silmaril.SSA.BasePreservation.JointExits.Example.Thms

/-! # The inline program and its specification force incompatible record values

Original results for Neel Krishnaswami’s *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/inline-independence.md`. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.InlineModel
open Nom Ref SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape JointExits
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {A B : sig.Ty} {l k : sig.LTy} {T : sig.CTy}
local notation "Md" => model N

namespace Proofs

variable {m : Mode} {ε δ : Fx} {L : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {r s : RTm (model N) Γ l .reg} {a : Keys Γ} {i : Option ℕ}
  {K : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}

variable {z d : N}

open ObservedBlock.Example
theorem marked (k : ℕ) (γ : (Md).env Params) (hz : z ∉ supp γ) (hd : d ∈ supp γ) :
    Mark γ.2 z d (.observe Addr (footprint N k) (dispose N (Addr :: Params))) γ := by
  have hot := inline_exposes k γ z hz
  unfold inlined at hot
  cases hot with
  | alloc S g =>
    refine ⟨S, fun b hb => ?_⟩
    cases g b hb with
    | obs ex =>
      refine .obs ex fun x => Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro p ⟨_, _, hd'⟩
      change Disjoint (supp d) (supp γ) at hd'
      rw [supp_name, Finset.disjoint_singleton_left] at hd'
      exact hd' hd

theorem Keys.cell_value {γ : (Md).env Γ} {X : Type} {Q : Set (X × Heap N)}
    {h : Heap N} {x : X} {n : ℕ} (v : (x, h) ∈ starPost Q ((a.cells (some n)).sat γ)) :
    h.val (a.read γ).2.2 = some (.num n) := by
  obtain ⟨_, _, _, ⟨y, u, p⟩, j⟩ := v
  obtain rfl := Option.some.inj (u.resolve_left (by simp))
  exact Heap.join_val (join_comm j) (Heap.join_val p (Std.single_val_self _ _))

theorem distinguish {M : LTyR Md Γ l} (a : Keys Γ)
    (h : ValidReg .tot (L.star (a.cells (some 1))) r (P.star (a.cells (some 0))) ε)
    (k : ValidReg .part (M.star (a.cells (some 0))) s (P.star (a.cells (some 0))) δ)
    {γ : (Md).env Γ} (p : ((P.star (a.cells (some 0))).sat γ).Nonempty) :
    ¬ AgreeReg r s (P.star (a.cells none)) := by
  intro e
  have eq := e.conseq (P' := P.star (a.cells (some 0)))
    (fun γ _ ⟨x, y, p, q, j⟩ => ⟨x, y, p, a.loose _ γ q, j⟩)
  have g := (k γ).triple.of_agree (eq γ).symm
  obtain ⟨w, hw⟩ := p
  have u := (h γ).1
  have nf := (u.1 _ hw _ _ (join_emp w)).1
  obtain ⟨nd, nb⟩ := u.2 _ hw _ _ (join_emp w)
  obtain ⟨_, _, _, run⟩ := Machine.exists_exit (Machine.withGhost_noInvent Std.noInvent Heap.w1)
    (r.supports_den γ) nf nb nd
  obtain ⟨_, x, _, run, _, hd⟩ := run.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant)
    (supp (emp : Heap N) ∪ supp γ)
  obtain ⟨_, j, v⟩ := u.1.exits ((L.star _).supports_post γ) hw (join_emp w) run hd
  obtain ⟨_, j', v'⟩ := g.exits ((M.star _).supports_post γ) hw (join_emp w) run hd
  obtain rfl := join_cancel j j'
  rw [LTyR.post_star] at v v'
  have c := (Keys.cell_value v).symm.trans (Keys.cell_value v')
  cases c

def keys : Keys (Addr :: Params) := ⟨.var (.s .z), .var .z, .var (.s (.s .z))⟩

def entry (N : Type) [DecidableEq N] [Infinite N] : Assn (model N) (Addr :: Params) :=
  (input N).wk.and .fresh

def tail (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    RTm (model N) (Addr :: Params) (.arr .unit) .reg :=
  .observe Addr (footprint N k) (dispose N (Addr :: Params))

theorem keys_val (γ : (Md).env Params) (x : N) :
    keys.read (N := N) (γ, x) = (γ.2, x, γ.1.2) := by
  simp only [Keys.read, keys, Model.val_var]; rfl

theorem hit (k : ℕ) (δ : (Md).env (Addr :: Params)) {h : Heap N} (v : h ∈ (entry N).sat δ) :
    keys.Hit ((tail N k).ren Ren.wk.lift) δ := by
  obtain ⟨γ, z⟩ := δ
  have hz := v.2
  change Disjoint (supp (𝔸 := N) (z : N)) (supp γ) at hz
  rw [supp_name, Finset.disjoint_singleton_left] at hz
  have hd := Keys.visible γ (.var (.s .z))
  rw [Model.val_var] at hd
  unfold Keys.Hit
  rw [keys_val, ← subst_ofRen, ← Subst.lift_ofRen, Mark.subst, Model.substEnv_ofRen, Model.renEnv_wk]
  exact marked _ γ hz hd

theorem instrument_inline (k : ℕ) :
    instrument keys (inlined N k).c.wk =
      logKey (keys.pick ((tail N k).ren Ren.wk.lift)) (inlined N k).c.wk := by
  rfl

theorem instrument_spec (k : ℕ) :
    instrument keys (RTm.specTm (input N) (output N k)).wk = (RTm.specTm (input N) (output N k)).wk := by
  rfl

theorem changed (k : ℕ) :
    ValidReg .tot (((LTyR.arr (inlined N k).A (freshExit (inlined N k).Q) .one).wk).star (keys.cells (some 1)))
      (instrument keys (inlined N k).c.wk) ((entry N).star (keys.cells (some 0))) (Fx.detNb.both .nbOnly) := by
  have h := ValidReg.frame Heap.w1 (valid (inline_trial N k)) (keys.cells (some 1))
  rw [instrument_inline]
  apply log_update h
  intro γ u _ _ n hu _ _ _ b w hb j
  rw [ite_eq_left (hit k γ hu)] at hb
  exact ⟨u, b, hu, hb, j⟩

theorem inhabited_entry : ∃ γ, (((entry N).star (keys.cells (some 0))).sat γ).Nonempty := by
  obtain ⟨d⟩ := Infinite.nonempty N
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset ({d} : Finset N)
  let γ : (Md).env Params := (((), d), q)
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  have hqz := Keys.visible γ (.var .z)
  have hdz := Keys.visible γ (.var (.s .z))
  rw [Model.val_var] at hqz hdz
  have p : z ≠ d := fun e => hz (e.symm ▸ hdz)
  have r : z ≠ q := fun e => hz (e.symm ▸ hqz)
  let f := Heap.single d (.num 0)
  let g := f.set z (.num 1)
  have j : Join f (Heap.single z (.num 1)) g := Heap.join_single (by simp [f, p]) _
  have u : q ∉ g.dom := by rw [Heap.join_dom j]; simpa [f, Ne.symm r] using hq
  refine ⟨(γ, z), _, _, g, ⟨?_, ?_⟩, ?_, join_comm (Heap.join_single u (.num 0))⟩
  · change _ = Heap.single ((Md).val (.var .z) γ) ((Md).val (numT 0) γ)
    rw [Model.val_var, val_numT]; rfl
  · change Disjoint (supp z) (supp γ)
    rwa [supp_name, Finset.disjoint_singleton_left]
  · rw [Keys.mem_cells, keys_val]
    exact ⟨0, Or.inr rfl, j⟩

theorem rejects (k : ℕ) {K M : LTyR Md (Addr :: Params) (.arr .unit)}
    {u : RTm Md (Addr :: Params) (.arr .unit) .reg} {H : Assn Md (Addr :: Params)}
    (p : (entry N).Entails H) (d : ValidReg .part M u H ε) (e : instrument keys u = u) :
    ¬ Interpreted (.eqReg K (inlined N k).c.wk u H) := by
  intro h
  obtain ⟨γ, a⟩ := inhabited_entry (N := N)
  have eq := (h keys).2.2
  rw [e] at eq
  have v := ValidReg.frame Heap.w1 (d.conseq p) (keys.cells (some 0))
  exact distinguish keys (changed k) v a
    (eq.conseq (fun γ _ ⟨x, y, b, c, j⟩ => ⟨x, y, p γ b, c, j⟩))

theorem not_at (k : ℕ) (K : LTyR Md (Addr :: Params) (.arr .unit)) :
    ¬ Proven (.eqReg K (inlined N k).c.wk (RTm.specTm (input N) (output N k)).wk
      ((input N).wk.and .fresh)) :=
  fun h => rejects k (fun _ _ v => v) (valid h).2.1 (instrument_spec k) (sound h)

theorem endpoints (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    let L : LTyR (model N) Params (.arr .unit) := .arr .unit .top .one
    Proven (wk Addr (.reg .tot L (inlined N k).c (input N) Fx.nbOnly)) ∧
    Proven (wk Addr (.reg .part L (RTm.specTm (input N) (output N k)) (input N) Fx.none)) := by
  have h := ProtectedNames.trial_iff.mp (inline_trial N k)
  have e := (ProducerTest.fresh_iff (p := code N k)
    (ProtectedNames.original (trial N k))).mpr (comparison N k)
  refine ⟨.narrowReg h (.arr (fun _ _ _ => trivial) (Fx.le_refl _)), ?_⟩
  exact (Endpoints.region (S := specs N) (fun _ _ _ _ h => h) e).2

end Proofs

end SSA.BasePreservation.InlineModel
