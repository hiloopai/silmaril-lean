module

public import Silmaril.SSA.RALockRegistry.Creation.Defs

/-! Live and destroyed registrations at a freshly bound name.
Neel Krishnaswami, Threads §§2–4. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockRegistry.Proofs

open Nom SepAlg RAModelBridge
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {root ℓ : A} {R : Std.Fml A}
  {h g : Heap A} {m : Memory A} {D B : Finset A}

private theorem smul_finish (destroy : Bool) (ℓ : A) (π : FinPerm A) :
    π • finishLock destroy ℓ = finishLock destroy (π ℓ) := by
  cases destroy
  · exact Tree.smul_ret _ _
  · unfold finishLock
    simp only [↓reduceIte]
    erw [Tree.smul_node_mk (S := thrSigF A (Std.Fml A) (RAModelBridge.Sig A))]
    simp only [Tree.smul_ret]
    rfl

private theorem finish_support (destroy : Bool) (hl : ℓ ∈ D) :
    Supports (↑D : Set A) (finishLock destroy ℓ) := fun π hπ => by
  rw [smul_finish, hπ ℓ hl]

/-- The syntax is supported by the names of the formula alone. -/
theorem create_support (destroy : Bool) (hR : supp R ⊆ D) :
    Supports (↑D : Set A) (create R destroy) := by
  intro π hπ
  have he : π • R = R := smul_eq_of_fixes_supp (fun a ha => hπ a (hR ha))
  unfold create
  erw [Tree.smul_node_mk (S := thrSigF A (Std.Fml A) (RAModelBridge.Sig A))]
  change Tree.node (R := (thrSigF A (Std.Fml A) (RAModelBridge.Sig A)).R) ⟨.inr .newlock, π • R⟩
    (fun l => π • finishLock destroy (π⁻¹ l)) = _
  rw [he]
  congr 1
  funext l
  change A at l
  rw [smul_finish, FinPerm.apply_inv_self]

theorem created_mono (R : Std.Fml A) (destroy : Bool) (D : Finset A) :
    Monotone (created R destroy D) := by
  exact fun _ _ hs _ hz => ⟨hz.1, hs hz.2.1, hz.2.2⟩

/-- Local safety for a whole named guard. SafeD.frame can add a private part. -/
theorem create_safe (destroy : Bool) (hR : supp R ⊆ D)
    {p : Part A (Heap A) (Std.Fml A)} (hp : p ∈ (Std.thr A).sem R) :
    (Std.model A).Mt.SafeD (Std.thr A).sem (created R destroy D) (fun _ => ∅) D (create R destroy) p := by
  refine Machine.safeD_newlock (create_support destroy hR) (Std.thr_precise R) hp (join_emp p) ?_
  intro l hl p' hj
  have hi := Finset.mem_insert_self l D
  cases destroy
  · exact Machine.safeD_ret (Q := created R false D) (finish_support false hi)
      ⟨hl, hi, join_func hj (join_comm (join_emp _))⟩
  · refine Machine.safeD_destroy (finish_support true hi) hj ?_
    intro r hr p'' he
    have eq := join_func he (join_comm (join_emp r))
    subst p''
    have hm : l ∈ insert l D ∪ supp r := Finset.mem_union_left _ hi
    exact Machine.safeD_ret (Q := created R true D) (finish_support false hm) ⟨hl, hm, hr⟩

/-- Every name outside the reservation actually occurs. The table
distinguishes live from absent. Both paths retain the histories. -/
theorem create_exit (destroy : Bool) (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hd : insert root (supp m.heap) ⊆ D) (hR : supp R ⊆ D) (hp : (h, emp) ∈ (Std.thr A).sem R)
    (hl : ℓ ∉ D) :
    let pub := m.publish root (.inr ℓ)
    ∃ d, Exits root (startKnown (create R destroy) m D) {ℓ} ℓ d ∧ d.known = insert ℓ D ∧
      d.pool.lk.val ℓ = (if destroy then none else some .free) ∧
      d.mem = (if destroy then pub.collect root (.inr ℓ) else pub) := by
  intro pub
  let c := startKnown (create R destroy) m D
  have hs := create_safe destroy hR hp
  have hc := (closed_safe hw hj hv hd hs).1
  obtain ⟨-, _, _, _, hrel, -, hsub, -⟩ := hc
  have hn : ℓ ∉ supp c.pool := fun e => hl (hsub (supp_subset hrel.corr.supports e))
  have hh : ℓ ∉ supp m.heap := fun e => hl (hd (Finset.mem_insert_of_mem e))
  let κ := fun l : A => Tree.forget (finishLock destroy l)
  have ht : c.pool.tree Thr.main = some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ) := by
    have h := St.tree_init_main (show HasSupp (Tree.forget (create R destroy)) from
      ⟨D, Tree.forget_supports hs.supports⟩)
    exact h.trans (congrArg some (Tree.forget_node (𝔸 := A) (Fml := Std.Fml A)
      (S := RAModelBridge.Sig A) (.inr .newlock) R (finishLock (A := A) destroy)))
  let d : Config A A := ⟨(c.pool.setTree Thr.main (κ ℓ)).setLock ℓ .free, pub, insert ℓ D⟩
  have step : Step root c {ℓ} d :=
    ⟨.newlock ht hn hh, Finset.disjoint_singleton_left.mpr hl, (Finset.union_singleton _ _).symm⟩
  have hr : Run root c {ℓ} d := by
    simpa using (Machine.Chain.step step (.refl d))
  have hlock : d.pool.lk.val ℓ = some .free := FMap.val_insert_self _ _ _
  have hs' := Tree.forget_supports (finish_support destroy (Finset.mem_singleton_self ℓ))
  have hmain : d.pool.main.1 = κ ℓ := Tree.fs_val hs'
  cases destroy
  · refine ⟨d, ⟨hr, ?_, fun _ _ e => nomatch e⟩, rfl, hlock, rfl⟩
    exact hmain.trans (Tree.forget_ret ℓ)
  · have ht' : d.pool.tree Thr.main =
        some (Tree.node ⟨.inr .destroy, ℓ⟩ (fun _ => Tree.ret ℓ)) := by
      rw [St.tree_main, hmain]
      unfold κ finishLock
      simp only [↓reduceIte]
      erw [Tree.forget_node]
      simp only [Tree.forget_ret]
      rfl
    let e : Config A A := ⟨(d.pool.setTree Thr.main (Tree.ret ℓ)).dropLock ℓ,
      pub.collect root (.inr ℓ), insert ℓ D⟩
    have hs'' : Step root d ∅ e :=
      ⟨.destroy ht' hlock, Finset.disjoint_empty_left _, (Finset.union_empty _).symm⟩
    have he : Run root c {ℓ} e := by
      simpa using (Machine.Chain.step step (.step hs'' (.refl e)))
    refine ⟨e, ⟨he, ?_, fun _ _ h => nomatch h⟩, rfl, FMap.val_erase_self _ _, rfl⟩
    refine Tree.fs_val (s := {ℓ}) fun π hπ => ?_
    rw [Tree.smul_ret]
    exact congrArg Tree.ret (hπ ℓ (Finset.mem_singleton_self _))

end SSA.RALockRegistry.Proofs
