module

public import Silmaril.SSA.SeparationComparison.Havoc.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms

/-! Neel Krishnaswami's standard heap (A5), including the allocating case.
New proofs in Silmaril. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine SSA.Std

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {Q : Fam A ((model A).ty .unit) (Heap A)} {h p r : Heap A} {n : Finset A}

theorem std_noRelease (a : (asig A).Act) (hn : a.kind ≠ SEOp.free) :
    NoRelease (model A).Mt ⟨.inl a.kind, a.arg⟩ := by
  obtain ⟨k, arg⟩ := a
  cases k with
  | free => exact (hn rfl).elim
  | read =>
    intro w B x w' s
    rw [(step_read_iff.mp s).2.2]
  | write =>
    obtain ⟨l, v⟩ : A × Val A := arg
    intro w B x w' s g fit
    rw [(step_write_iff.mp s).2.2] at fit
    exact room_of_dom_subset (by rw [Heap.set_dom]; exact Finset.subset_insert ..) g fit
  | alloc =>
    intro w B x w' s g fit
    rw [(step_alloc_iff.mp s).2.2.2] at fit
    exact room_of_dom_subset (by rw [Heap.set_dom w x arg]; exact Finset.subset_insert ..) g fit
  | ch =>
    intro w B x w' s
    obtain ⟨O, y, eq, mem, sub, _⟩ := step_op_iff.mp s
    rw [mt_step, Std.step_ch arg w] at eq
    obtain rfl := Option.some.inj eq
    rcases mem with e | e <;> rw [(Prod.mk.inj (res_eq_empty e sub).1).2]

private theorem std_local (a : (asig A).Act) :
    (model A).Mt.LocalAct ⟨.inl a.kind, a.arg⟩ :=
  only_localAct_of trivial (localAct_base (Std.localAct a))

private theorem std_nb (a : (asig A).Act) :
    ∀ v O, (model A).Mt.step ⟨.inl a.kind, a.arg⟩ v = some O → O.Nonempty := by
  intro v O eq
  exact step_nonempty a ((mt_step a.kind a.arg v).symm.trans eq)

theorem std_commute_havoc (a : (asig A).Act) (hn : a.kind ≠ SEOp.free)
    {k : (asig A).R a → (model A).T X}
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hh : supp h ⊆ n) (hk : FunSupports (↑n : Set A) k)
    (hd : Q.Determinate) (j : Join r p h) (hp : p ∈ Q.sat PUnit.unit)
    (ok : (mach A).step a r ≠ none) :
    (model A).Mt.AgreeNom n
      (((model A).havocT Q).bind fun _ => ((model A).act a.kind a.arg).bind k)
      (((model A).act a.kind a.arg).bind fun x => ((model A).havocT Q).bind fun _ => k x) h := by
  simp only [Ref.Model.havocT, Tree.bind_assoc]
  apply commute_havoc equivariant noInvent Heap.w1 (std_local a) (std_noRelease a hn)
    (std_nb a) _ hq hh hk hd j hp
  · exact fun bad => ok ((mt_step a.kind a.arg r).symm.trans bad)
  · rw [ActSig.supp_act] at ha ⊢
    exact ha

theorem std_havoc_past (a : (asig A).Act) {k : (asig A).R a → (model A).T X}
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hh : supp h ⊆ n) (hk : FunSupports (↑n : Set A) k)
    (hd : Q.Determinate) (j : Join r p h) (hp : p ∈ Q.sat PUnit.unit)
    (ok : (mach A).step a r ≠ none) :
    (model A).Mt.AgreeNom n
      (((model A).havocT Q).bind fun _ => ((model A).act a.kind a.arg).bind fun x =>
        ((model A).havocT Q).bind fun _ => k x)
      (((model A).act a.kind a.arg).bind fun x => ((model A).havocT Q).bind fun _ => k x) h := by
  simp only [Ref.Model.havocT, Tree.bind_assoc]
  apply havoc_past equivariant noInvent Heap.w1 Std.w2 (std_local a)
    (std_nb a) _ hq hh hk hd j hp
  · exact fun bad => ok ((mt_step a.kind a.arg r).symm.trans bad)
  · rw [ActSig.supp_act] at ha ⊢
    exact ha

theorem alloc_cross_havoc (l : A) (v old : Val A) (hl : h.val l = some old) :
    (model A).Mt.AgreeNom (insert l (supp v ∪ supp h))
      (((model A).havocT (ptAnyF l)).bind fun _ => allocT v)
      ((allocT v).bind fun x => ((model A).havocT (ptAnyF l)).bind fun _ => Tree.ret x) h := by
  let a : (asig A).Act := ⟨SEOp.alloc, v⟩
  let D := insert l (supp (𝔸 := A) v ∪ supp h)
  have ha : supp a ⊆ D := by
    rw [ActSig.supp_act]
    exact Finset.subset_union_left.trans (Finset.subset_insert ..)
  have hh : supp h ⊆ D := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have hg : supp (ptAnyF l) ⊆ D := (supp_ptAnyF l).trans (by simp [D])
  have hk : FunSupports (↑D : Set A) (Tree.ret : A → (model A).T A) :=
    fun π _ x => Tree.smul_ret π x
  have res := std_commute_havoc a (by intro e; cases e) ha hg hh hk (ptAnyF_determinate l)
    (join_erase_single hl) ⟨old, rfl⟩ (alloc_ne_none v _)
  change (model A).Mt.AgreeNom D (((model A).havocT (ptAnyF l)).bind fun _ =>
    (allocT v).bind Tree.ret) _ h at res
  rwa [Tree.bind_ret] at res

end SSA.SeparationComparison.Proofs
