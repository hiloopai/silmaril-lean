module

public import Silmaril.Proofs.SSA.PoolBisim.Core
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms

/-!
# Replaying another thread’s step after changing the focused thread’s part

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {σ σ' : Cfg 𝔸 S W Fml X} {D B N : Finset 𝔸} {s t : 𝔸}
  {p g z : Part 𝔸 W Fml} {c d : Tree (thrSigF 𝔸 Fml S).R X} {w : W}

/-- From a known pool and whole state a step learns only known or newly made names. -/
theorem learns_subset (hI : M.NoInvent)
    (hs : Step M sem σ g t B N σ') (hσ : Supports (↑D : Set 𝔸) σ)
    (hf : FitsAt sem σ g z) (hz : supp z.1 ⊆ D) : N ⊆ D ∪ B := by
  have hT := Cfg.supports_tbl hσ
  cases hs with
  | @base k v κ p e z' B b w' h' ht he hj hact _ =>
    obtain rfl := join_func hj (hf.thr_join ht he)
    have hv : supp (𝔸 := 𝔸) v ⊆ D :=
      supp_subset (Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := .inl k)
        (Cfg.supports_thr hσ ht).2.1)
    obtain ⟨O, hO, hmem, _, _⟩ := hact
    have ho := hI _ _ O hO _ hmem
    rw [Res.supp_mk, ActSig.supp_act] at ho
    refine Finset.union_subset (hz.trans Finset.subset_union_left) ?_
    intro a ha
    by_cases h : a ∈ B
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ ((Finset.union_subset hv hz) (ho (Finset.mem_sdiff.2 ⟨ha, h⟩)))
  | join _ hact | acquire _ hact | destroy _ hact =>
    exact (hact.given_subset hT).trans Finset.subset_union_left
  | fork | newlock => exact Finset.subset_union_right
  | stop | stopRest | ret | detach | release => exact Finset.empty_subset _

theorem supports_made (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hs : Step M sem σ g t B N σ') (hσ : Supports (↑D : Set 𝔸) σ)
    (hf : FitsAt sem σ g z) (hz : supp z.1 ⊆ D) : Supports (↑(D ∪ B) : Set 𝔸) σ' :=
  (hs.supports hW hσ).mono (Finset.coe_subset.2
    (Finset.union_subset Finset.subset_union_left (learns_subset hI hs hσ hf hz)))

omit [Nominal 𝔸 X] in
/-- A locally enabled step transfers across a change of a different thread's tree and
machine state. The allocated names are unchanged. The names learned can change
because a machine action includes the whole state before and after in its label. -/
private theorem step_change_other (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hs : Step M sem σ g s B N σ') (hne : s ≠ t) (ht : σ.pool.val t = some (c, p))
    (hnf : ∀ k (v : S.Arg k) (κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X) ps,
      σ.pool.val s = some (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ, ps) →
      M.step ⟨k, v⟩ ps.1 ≠ none ∧ Disjoint B (supp v))
    (hF : FitsAt sem (σ.setThr t d (w, p.2)) g z) (hdz : Disjoint B (supp z.1))
    (hF' : Fits sem (σ'.setThr t d (w, p.2)) g) :
    ∃ N', Step M sem (σ.setThr t d (w, p.2)) g s B N' (σ'.setThr t d (w, p.2)) := by
  have heq : (σ.setThr t d (w, p.2)).pool.val s = σ.pool.val s :=
    FMap.val_insert_of_ne _ hne _
  cases hs with
  | @base k v κ ps e z₀ B b w' h' hval he hj hact hj' =>
    rw [Cfg.setThr_comm σ hne] at hF' ⊢
    obtain ⟨z', hF'⟩ := hF'
    obtain ⟨e₂, he₂, hj₂⟩ := Cfg.take_thr hF.prod (heq.trans hval)
    obtain ⟨e₃, he₃, hj₃⟩ := Cfg.take_thr hF'.prod (FMap.val_insert_self _ _ _)
    obtain rfl := (Cfg.setThr_others.1 he₃).func he₂
    obtain ⟨hact0, hv⟩ := hnf k v κ ps hval
    have hdv : Disjoint B (supp (⟨k, v⟩ : S.Act)) := by
      rw [ActSig.supp_act]
      exact hv
    have hde : Disjoint B (supp e₃.1) := by
      rw [hW _ _ _ hj₂.1] at hdz
      exact hdz.mono_right Finset.subset_union_right
    obtain ⟨O, hO, hb, hB, hd₀⟩ := hact
    obtain ⟨O', hO', hb'⟩ := (hM ⟨k, v⟩).move hact0 hj.1 hO hb hB
      hdv hd₀ hj' hj₂.1 hj₃.1 hde
    have hB' : B ⊆ supp (b, z'.1) := by
      intro a ha
      have h1 := hB ha
      have h2 := Finset.disjoint_left.1 hd₀ ha
      rw [supp_prod, hW _ _ _ hj'] at h1
      rw [hW _ _ _ hj.1] at h2
      rw [supp_prod, hW _ _ _ hj₃.1]
      simp only [Finset.mem_union] at h1 h2 ⊢
      tauto
    exact ⟨_, Step.base (heq.trans hval) he₂ hj₂ ⟨O', hO', hb', hB', hdz⟩ hj₃.1⟩
  | @fork P Q κ ps pc pp pp' z₀ a T' hval hP hpc hsplit hap hao hact hprod haz =>
    have htmem := FMap.mem_dom_of_eq_some ht
    have hat : a ≠ t := fun h => hap (h.symm ▸ htmem)
    have ha : a ∉ (σ.setThr t d (w, p.2)).pool.dom := by
      rw [Cfg.setThr, FMap.dom_insert, Finset.insert_eq_of_mem htmem]
      exact hap
    have he : z.2 = z₀.2 := by
      have hn := bigJoin_snd hF.prod
      rw [Cfg.slots_setThr, Finset.insert_eq_of_mem (Cfg.thr_mem_slots.2 htmem)] at hn
      exact hn.func ((bigJoin_snd hprod).congr fun i _ =>
        (Cfg.part_snd_setThr (c' := d) (p' := (w, p.2)) ht rfl g i).symm)
    have hx := Step.fork (M := M) (heq.trans hval) hP hpc hsplit ha hao hact hF.prod (he ▸ haz)
    refine ⟨{a}, ?_⟩
    rw [Cfg.setThr_comm σ hat.symm] at hx
    change Step M sem _ g s {a} {a}
      ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr t d (w, p.2)).setThr s
        (κ (Sum.inl a)) pp' |>.setTok a Q) at hx
    rw [Cfg.setThr_comm _ hne.symm] at hx
    exact hx
  | stop hval htok hth hpQ =>
    have hx := Step.stop (M := M) (g := g) (heq.trans hval) htok hth hpQ
    refine ⟨∅, ?_⟩
    simpa only [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.dropTok,
      fmap_erase_insert_comm _ hne.symm] using hx
  | stopRest hval htok hpQ hth hj =>
    have hx := Step.stopRest (M := M) (g := g) (heq.trans hval) htok hpQ hth hj
    rw [Cfg.dropThr_setThr _ hne.symm] at hx
    exact ⟨_, hx⟩
  | ret hval =>
    have hx := Step.ret (M := M) (sem := sem) (g := g) (heq.trans hval)
    rw [Cfg.dropThr_setThr _ hne.symm] at hx
    exact ⟨_, hx⟩
  | join hval hact =>
    rw [Cfg.setThr_comm _ hne]
    exact ⟨_, Step.join (heq.trans hval) hact⟩
  | detach hval hact =>
    rw [Cfg.setThr_comm _ hne]
    exact ⟨_, Step.detach (heq.trans hval) hact⟩
  | newlock hval hact =>
    rw [Cfg.setThr_comm _ hne]
    exact ⟨_, Step.newlock (heq.trans hval) hact⟩
  | acquire hval hact =>
    rw [Cfg.setThr_comm _ hne]
    exact ⟨_, Step.acquire (heq.trans hval) hact⟩
  | release hval hact =>
    rw [Cfg.setThr_comm _ hne]
    exact ⟨_, Step.release (heq.trans hval) hact⟩
  | destroy hval hact =>
    rw [Cfg.setThr_comm _ hne]
    exact ⟨_, Step.destroy (heq.trans hval) hact⟩

theorem changeOther (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hs : Step M sem σ g s B N σ') (hne : s ≠ t) (ht : σ.pool.val t = some (c, p))
    (hnf : BaseOK M σ s) (hσ : Supports (↑D : Set 𝔸) σ) (hd : Disjoint B D)
    (hF : FitsAt sem (σ.setThr t d (w, p.2)) g z) (hdz : Disjoint B (supp z.1))
    (hF' : Fits sem (σ'.setThr t d (w, p.2)) g) :
    ∃ N', Step M sem (σ.setThr t d (w, p.2)) g s B N' (σ'.setThr t d (w, p.2)) := by
  refine step_change_other hW hM hs hne ht ?_ hF hdz hF'
  intro k v κ ps hval
  have hv : supp (𝔸 := 𝔸) v ⊆ D :=
    supp_subset (Tree.supports_node_arg (S := thrSigF 𝔸 Fml S) (k := .inl k)
      (Cfg.supports_thr hσ hval).2.1)
  exact ⟨hnf k v κ ps hval, hd.mono_right hv⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Replacing just the tree of an existing thread leaves the whole unchanged. -/
theorem fitsAt_set (ht : σ.pool.val t = some (c, p)) (hf : FitsAt sem σ g z)
    (d : Tree (thrSigF 𝔸 Fml S).R X) : FitsAt sem (σ.setThr t d p) g z := by
  have ht' := FMap.mem_dom_of_eq_some ht
  have hp : σ.part g (.thr t) = p := Cfg.part_thr_of ht
  refine ⟨?_, hf.agree, hf.good, ?_⟩
  · rw [Cfg.slots_setThr, Finset.insert_eq_of_mem (Cfg.thr_mem_slots.2 ht'),
      Cfg.part_setThr, ← hp, Function.update_eq_self]
    exact hf.prod
  · change Disjoint (σ.pool.insert t (d, p)).dom σ.out.dom
    rw [FMap.dom_insert, Finset.insert_eq_of_mem ht']
    exact hf.out

variable {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {K A : Finset 𝔸} {F : E.Q → Prop} {q : E.Q} {n m : Nat}

/-- A turn only adds names made by the step or supplied by the edit. -/
theorem Turn.known (law : Laws M sem E F K) (turn : Turn M sem E F K σ q n s A σ' m)
    (hK : K ⊆ D) (hk : Known E D σ q) (hfit : Fits sem σ (E.part q)) :
    Known E (D ∪ A) σ' q := by
  obtain ⟨z, hf⟩ := hfit
  have hz := hk.supp_whole hf
  have hk' := hk.mono (Finset.subset_union_left (s₂ := A))
  refine ⟨hk'.env, ?_, hk'.state⟩
  cases turn with
  | base _ _ hs => exact supports_made law.world law.invent hs hk.pool hf hz
  | @head _ _ _ _ _ c d p B A₀ N ht _ _ _ hb hs =>
    obtain ⟨_, hc, hp⟩ := Cfg.supports_thr hk.pool ht
    have hko := (hk.mono Finset.subset_union_left).setThr ht (hb D hK hc hp)
    have hu := supports_made law.world law.invent hs hko.pool (fitsAt_set ht hf d)
      (hz.trans Finset.subset_union_left)
    rwa [Finset.union_assoc, Finset.union_comm A₀ B] at hu

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem Turn.fits (turn : Turn M sem E F K σ q n s A σ' m)
    (hfit : Fits sem σ (E.part q)) : Fits sem σ' (E.part q) := by
  cases turn with
  | base _ _ hs => exact hs.fits hfit
  | head ht _ _ _ _ hs =>
    obtain ⟨z, hf⟩ := hfit
    exact hs.fits ⟨z, fitsAt_set ht hf _⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem Turn.other (turn : Turn M sem E F K σ q n s A σ' m) (hne : s ≠ t) (ht : t ∉ A) :
    σ'.pool.val t = σ.pool.val t := by
  cases turn with
  | base _ _ hs => exact hs.pool_val_other hne.symm ht
  | head _ _ _ _ _ hs =>
    exact (hs.pool_val_other hne.symm (fun h => ht (Finset.mem_union_left _ h))).trans
      (FMap.val_insert_of_ne _ hne.symm _)

/-- Edits never turn a thread node or an exit into a machine node. -/
private theorem edit_atEnd (hs : σ.pool.val s = some (c, p)) (he : σ.AtEnd s)
    (hed : Relation.ReflTransGen (Edit M sem p B) c d) :
    (σ.setThr s d p).AtEnd s := by
  cases hed with
  | refl => rwa [Cfg.setThr_self hs]
  | tail _ edit =>
    obtain ⟨k, v, _, κ, _, _, rfl, _⟩ := edit
    exact ⟨_, _, _, FMap.val_insert_self _ _ _, Tree.cut_thr k v κ⟩

theorem Turn.changeOther (law : Laws M sem E F K) (turn : Turn M sem E F K σ q n s A σ' m)
    (hne : s ≠ t) (ht : σ.pool.val t = some (c, p))
    (hσ : Supports (↑D : Set 𝔸) σ) (hd : Disjoint A D)
    (hF : FitsAt sem (σ.setThr t d (w, p.2)) (E.part q) z) (hdz : Disjoint A (supp z.1))
    (hF' : Fits sem (σ'.setThr t d (w, p.2)) (E.part q)) :
    Turn M sem E F K (σ.setThr t d (w, p.2)) q n s A (σ'.setThr t d (w, p.2)) m := by
  have heq : (σ.setThr t d (w, p.2)).pool.val s = σ.pool.val s :=
    FMap.val_insert_of_ne _ hne _
  have he : (σ.setThr t d (w, p.2)).AtEnd s ↔ σ.AtEnd s :=
    ⟨fun ⟨r, k, e, h, hr⟩ => ⟨r, k, e, heq.symm.trans h, hr⟩,
     fun ⟨r, k, e, h, hr⟩ => ⟨r, k, e, heq.trans h, hr⟩⟩
  cases turn with
  | base hb hnf hs =>
    obtain ⟨_, hs'⟩ := SSA.PoolBisim.Proofs.changeOther law.world law.pers hs hne ht hnf hσ hd hF hdz hF'
    exact Turn.base (fun h => hb (he.1 h))
      (fun k v κ ps e => hnf k v κ ps (heq.symm.trans e)) hs'
  | @head _ _ _ _ _ cs ds ps B A₀ N hval hend hbudget hed hbound hs =>
    have ht' : (σ.setThr s ds ps).pool.val t = some (c, p) :=
      (FMap.val_insert_of_ne _ hne.symm _).trans ht
    have hF₀ := fitsAt_set (heq.trans hval) hF ds
    rw [Cfg.setThr_comm _ hne.symm] at hF₀
    obtain ⟨_, hs'⟩ := step_change_other law.world law.pers hs hne ht'
      (fun k v κ p' hbase => by
        obtain ⟨c', _, _, hentry, hret⟩ := edit_atEnd hval hend hed
        have hc' := (Prod.mk.inj (Option.some.inj (hentry.symm.trans hbase))).1
        rw [hc', Tree.cut_node] at hret
        exact (Tree.ret_ne_node _ _ _ hret.symm).elim)
      hF₀ (hdz.mono_left Finset.subset_union_left) hF'
    rw [Cfg.setThr_comm _ hne] at hs'
    exact Turn.head (heq.trans hval) (he.2 hend) hbudget hed hbound hs'

end SSA.PoolBisim.Proofs
