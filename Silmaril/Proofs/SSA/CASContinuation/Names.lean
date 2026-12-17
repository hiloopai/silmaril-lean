module

public import Silmaril.Proofs.SSA.CASContinuation.Runs

/-! Every unbound name of a return already belonged to the initial
configuration. This includes ghost replies and does not assume safety. -/

public section
namespace SSA.CASContinuation.Proofs

open Nom RAV CASChoice
open scoped ProdAlg
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {D B : Finset A} {m n : Mem A} {V W : RA.View A} {c d : Cfg A X}

theorem supported {Y : Type} [Nominal A Y] {y : Y} (h : supp (𝔸 := A) y ⊆ D) :
    Supports (↑D : Set A) y := fun π fix => supp_supports y π fun a ha => fix a (h ha)

private theorem output {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {Y : Type} [NomSepAlg A Y] {M : Machine A S Y} (hi : M.NoInvent)
    {k : S.Kind} {a : S.Arg k} {b : S.Ret k} {u v : Y} {O : Set (Res A (S.Ret k × Y))}
    (hs : M.step ⟨k, a⟩ u = some O) (hm : Res.mk B (b, v) ∈ O)
    (ha : Supports (↑D : Set A) a) (hu : Supports (↑D : Set A) u) (hB : B ⊆ D) :
    Supports (↑D : Set A) (b, v) := by
  have hact : Supports (↑D : Set A) (⟨k, a⟩ : S.Act) :=
    fun π fix => congrArg (ActSig.Act.mk k) (ha π fix)
  have bound := (hi _ _ _ hs _ hm).trans (Finset.union_subset (supp_subset hact) (supp_subset hu))
  rw [Res.supp_mk] at bound
  apply supported
  intro l hl
  by_cases hb : l ∈ B
  · exact hB hb
  · exact bound (Finset.mem_sdiff.mpr ⟨hl, hb⟩)

private theorem action_bound {k : (SigW A).Kind} {a : (SigW A).Arg k} {b : (SigW A).Ret k}
    (hs : (machine A).ActStep ⟨k, (a, V)⟩ m B (b, W) n)
    (ha : Supports (↑D : Set A) a) (hv : Supports (↑D : Set A) V)
    (hm : Supports (↑D : Set A) m) (hb : B ⊆ D) :
    Supports (↑D : Set A) ((b, W), n) := by
  rcases k with k | γ
  · obtain ⟨_, st, hit, _⟩ := hs
    exact output (k := k) Atomic.noInvent st hit (fun π f => Prod.ext (ha π f) (hv π f)) hm hb
  · obtain ⟨rfl, rfl, rfl, _, st, hit⟩ := (ghostMach_actStep_ghost Atomic.stW_w1 _ _ _).mp hs
    have inv := Machine.withGhostT_noInventD16 (El := Ref.TyDen (Std.base A))
      (M₀ := Atomic.heapW A (Atomic.Counting.IFam A))
      (Machine.passive_noInvent (over A).sc_noInvent) Atomic.stW_w1
    have h := output inv st hit ha (fun π f => by rw [← Atomic.eraseW_smul, hm π f]) hb
    intro π f
    have r := congrArg Prod.fst (h π f)
    exact Prod.ext (Prod.ext r (hv π f)) (hm π f)

private theorem step_bound (hs : RPoolStep (machine A) c m B d n)
    (hc : Supports (↑D : Set A) (c, m)) (hb : B ⊆ D) : Supports (↑D : Set A) (d, n) := by
  obtain ⟨σ, v⟩ := c
  have hσ : Supports (↑D : Set A) σ := fun π f => congrArg (fun z => z.1.1) (hc π f)
  have hv : Supports (↑D : Set A) v := fun π f => congrArg (fun z => z.1.2) (hc π f)
  have hm : Supports (↑D : Set A) m := fun π f => congrArg Prod.snd (hc π f)
  have actor : ∀ i ∈ σ.threads, Supports (↑D : Set A) i := by
    rintro (a | _) ha π f
    · exact congrArg Sum.inl (f a (St.thr_dom_subset hσ (St.inl_mem_threads.mp ha)))
    · rfl
  intro π fix
  cases hs
  all_goals
    have tr := ‹σ.tree _ = _›
    have hi := actor _ (St.mem_threads.mpr ⟨_, tr⟩)
    have ht := St.supports_tree hσ tr
    have arg := Tree.supports_node_arg ht
  case base =>
    rename_i i k a κ b W tr hs₁ hs₂ act
    have out := action_bound act arg (supported ((Views.supp_view_subset v i).trans (supp_subset hv))) hm hb
    have rep : Supports (↑D : Set A) b := fun π f => congrArg (fun z => z.1.1) (out π f)
    have ret := Tree.supports_sub_of_supports ht (Finset.Subset.refl D) rep
    have vw : π • W = W := congrArg (fun z => z.1.2) (out π fix)
    have hn : π • n = n := congrArg Prod.snd (out π fix)
    refine Prod.ext (Prod.ext ?_ ?_) hn
    · change π • σ.setTree _ _ = _
      rw [St.smul_setTree, hσ π fix, hi π fix, ret π fix]
    · change π • v.setView _ _ = _
      rw [Views.smul_setView, hv π fix, hi π fix, vw]
  case fork =>
    rename_i i κ a _ _ _ _
    have name : a ∈ D := hb (Finset.mem_singleton_self _)
    have left : Supports (↑D : Set A) (Sum.inl a : Thr A) :=
      fun π f => congrArg Sum.inl (f a name)
    have main := Tree.supports_sub_of_supports ht (Finset.Subset.refl D) left
    have kid := Tree.supports_sub_of_supports ht (Finset.Subset.refl D) (r := .inr .unit) (fun _ _ => rfl)
    simp only [Prod.smul_mk, St.smul_addThr, St.smul_setTree, Views.smul_setView, Views.smul_view,
      main π fix, kid π fix, hσ π fix, hi π fix, left π fix, fix a name, hv π fix, hm π fix]
  case newlock =>
    rename_i i κ a _ _ _ _
    have name : a ∈ D := hb (Finset.mem_singleton_self _)
    have main := Tree.supports_sub_of_supports ht (Finset.Subset.refl D) (r := a) (fun _ f => f a name)
    simp only [Prod.smul_mk, St.smul_setLock, St.smul_setTree, Views.smul_setLock, Views.smul_view,
      main π fix, hσ π fix, hi π fix, fix a name, hv π fix, hm π fix]
  all_goals
    rename_i i a κ _ _
    have name : π a = a := arg π fix
    have kid : π • (Sum.inl a : Thr A) = Sum.inl a := congrArg Sum.inl name
    have main := Tree.supports_sub_of_supports ht (Finset.Subset.refl D) (r := .unit) (fun _ _ => rfl)
    simp only [Prod.smul_mk, St.smul_setLock, St.smul_dropLock, St.smul_dropThr, St.smul_detach,
      St.smul_setTree, Views.smul_dropThr, Views.smul_setLock, Views.smul_dropLock,
      Views.smul_setView, RA.View.smul_sup, Views.smul_view, Views.smul_lock,
      main π fix, hσ π fix, hi π fix, name, kid, hv π fix, hm π fix]

private theorem bound {x : X} (h : RPoolExits (machine A) c m B x n)
    (hc : Supports (↑D : Set A) (c, m)) (hb : B ⊆ D) :
    Supports (↑D : Set A) (x, erase n) := by
  induction h with
  | @done c m x done =>
    have hσ : Supports (↑D : Set A) c.1 := fun π f => congrArg (fun z => z.1.1) (hc π f)
    have ret := St.supports_tree hσ (i := Thr.main) (congrArg some done.1)
    intro π f
    have hm : π • m = m := congrArg Prod.snd (hc π f)
    exact Prod.ext (Tree.ret_inj ((Tree.smul_ret π x).symm.trans (ret π f)))
      ((erase_smul π m).symm.trans (congrArg erase hm))
  | step hs _ ih =>
    exact ih (step_bound hs hc (Finset.subset_union_left.trans hb)) (Finset.subset_union_right.trans hb)

theorem returns_supp {z : Res A (X × Heap A)} (h : Returns c m z) :
    supp z ⊆ supp (𝔸 := A) (c, m) := by
  obtain ⟨B, x, n, run, rfl⟩ := h
  have p := bound run (supported (Finset.subset_union_left (s₂ := B))) Finset.subset_union_right
  rw [Res.supp_mk]
  intro a ha
  obtain ⟨mem, nb⟩ := Finset.mem_sdiff.mp ha
  exact (Finset.mem_union.mp (supp_subset p mem)).resolve_right nb

end SSA.CASContinuation.Proofs
