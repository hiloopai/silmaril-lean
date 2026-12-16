module

public import Silmaril.SSA.RARawTriples.Defs
import Silmaril.Proofs.SSA.RARawTriples.Initial

/-!
A supported registry alone cannot justify the unrestricted parallel rule.
A name bound by fork may be the key of a held lock. A computed exhale then
releases that lock, which would make the bound key public in the postcondition.
-/

public section

namespace Silmaril.Proofs.SSA.RARawTriples

open _root_.SSA Nom RA Machine SepAlg Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

private abbrev S (A : Type) [DecidableEq A] := raLockSig A (Val A) One
private abbrev W (A : Type) [DecidableEq A] := WStore A (Val A)
private abbrev fam (n : A) := viewLock (El := One) viewOnly n () ()
private abbrev fork (τ : A) : (S A).Act := ⟨.inl (.inl .fork), τ⟩
private abbrev release (n : A) : (S A).Act := ⟨.inl (.inr (.exhale ())), fam n⟩
private abbrev zeroHeap : A → Option (Val A) := fun _ => none

private theorem smul_fam (π : FinPerm A) (n : A) : π • fam n = fam (π n) := by
  have push (ρ : FinPerm A) (x : A) (p : W A) (hp : p ∈ (fam x).sat ()) :
      ρ • p ∈ (fam (ρ x)).sat () := by
    obtain ⟨-, _, rfl, hs⟩ := hp
    exact ⟨rfl, _, rfl, SC.smul ρ hs⟩
  apply Fam.ext
  funext u
  cases u
  ext p
  rw [Fam.smul_sat, Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro h
    have := push π n _ h
    rwa [smul_inv_smul] at this
  · intro h
    have := push π⁻¹ (π n) _ h
    rwa [FinPerm.inv_apply_self] at this

private theorem supports_release :
    FunSupports (↑(∅ : Finset A) : Set A) (fun n : A => exhaleOp (fam n)) := by
  intro π _ n
  change π • exhaleOp (fam n) = exhaleOp (fam (π n))
  unfold exhaleOp
  erw [Tree.smul_op (S := S A)]
  change exhaleOp (π • fam n) = exhaleOp (fam (π n))
  rw [smul_fam]

omit [Infinite A] in
private theorem supports_fork (τ : A) : Supports (↑({τ} : Finset A) : Set A) (fork τ) := by
  intro π hπ
  change fork (π τ) = fork τ
  rw [hπ τ (by simp)]

theorem dynamicRelease_thread (τ : A) :
    (raLockM A (Val A) One).Thread (TAct One (raW A (Val A))) (dynamicRelease τ)
      (scA τ (fun _ => none)) {q | q.2 ∈ scA τ (fun _ => none)} := by
  have h₀ : FunSupports (↑(∅ : Finset A) : Set A) (@zeroHeap A) := fun _ _ _ => rfl
  have hQ := supports_snd_mem (B := Unit) (supports_scA h₀ τ)
  refine ⟨?_, ?_, ?_, ⟨_, hQ⟩⟩
  · refine Acts.bind (Acts.op (TAct.base (ActSig.Act.mk
      (S := ghostSig A (raSig A (Val A)) One (W A)) (.inl .fork) τ)
      (GAct.loc (GLocal.base (⟨.fork, τ⟩ : (raSig A (Val A)).Act) (raW_localAct _))))) fun n => ?_
    exact Acts.op (TAct.base (ActSig.Act.mk (S := ghostSig A (raSig A (Val A)) One (W A))
      (.inr (.exhale ())) (fam n)) (GAct.loc (GLocal.exhale _ (viewLock_determinate _ _ _ _))))
  · refine Triple.bind raLockM_equivariant (Tree.supports_op (supports_fork τ))
      (supports_unsyncPost h₀ h₀ τ) hQ
      (raLockM_triple (raW_triple_unsync (σ₁ := zeroHeap) (σ₂ := zeroHeap) fun _ => Or.inl rfl))
      fun n => ?_
    rintro w ⟨p, q, hp, hq, hj⟩
    have hex := Triple.withTake (El := One) (triple_exhale (M₀ := raW A (Val A)) WStore.w1
      (viewLock_determinate (El := One) viewOnly n () ()) () (supports_scA h₀ τ)).1
    have eq : {q : Unit × W A | q.2 ∈ scA τ zeroHeap ∧ q.1 = ()} =
        {q | q.2 ∈ scA τ zeroHeap} := Set.ext fun _ => and_iff_left rfl
    rw [eq] at hex
    exact hex w ⟨p, q, ⟨rfl, _, rfl, hp⟩, hq, hj⟩
  · refine ⟨{τ} ∪ ∅, ?_⟩
    rw [Finset.coe_union]
    exact Tree.supports_bind (Tree.supports_op (supports_fork τ)) supports_release

private abbrev seed (D : Finset A) : W A := ⟨initial D Heap.empty, initial_wf D Heap.empty⟩

private theorem seed_names (τ : A) : supp (𝔸 := A) (seed {τ}) ⊆ {τ} := by
  refine supp_subset fun π hf => Subtype.ext (Store.ext_val (funext fun y => ?_))
  change (π • initial {τ} Heap.empty).val y = (initial {τ} Heap.empty).val y
  rw [Store.smul_val]
  have ht := hf τ (by simp)
  by_cases hy : y = τ
  · subst y
    rw [inv_fix ht]
    simp only [initial, Finset.mem_singleton_self, ↓reduceIte]
    rfl
  · have hn : π⁻¹ y ≠ τ := fun e => hy (by rw [← FinPerm.apply_inv_self π y, e, ht])
    simp [initial, Heap.empty, hn, hy]

private theorem dynamic_exit (τ l : A) (hl : l ≠ τ) :
    (lockMachine (oneLock viewOnly l)).Exits (dynamicRelease τ)
      (seed {τ}, .some ∅) {l} () (seed {l, τ}, .some {()}) := by
  let ℒ := oneLock viewOnly l
  have hf : ℒ.op (fork τ) = none := famOp_none.2
    ⟨fun _ h => (by cases (ActSig.Act.mk.inj h).1), fun _ h => (by cases (ActSig.Act.mk.inj h).1)⟩
  have hr : ℒ.op (release l) = some (.rel ()) := (famOp_rel (fun _ _ _ => rfl)
    (fun _ _ h => by cases (ActSig.Act.mk.inj h).1)).2 rfl
  have hok : ℒ.ok (release l) () :=
    ⟨fun _ _ => ⟨(), HEq.rfl, rfl⟩, fun _ _ => ⟨(), HEq.rfl, rfl⟩⟩
  have fresh : l ∉ supp (𝔸 := A) (seed {τ}) :=
    fun h => hl (Finset.mem_singleton.mp (seed_names τ h))
  have hv : (seed {τ}).val.val τ = some (.view View.zero) := by simp [initial]
  have he : (seed {τ}).val.put l (some (.view View.zero)) = (seed {l, τ}).val := by
    refine Store.ext_val (funext fun y => ?_)
    by_cases hy : y = l
    · subst y
      rw [Store.put_val_self]
      simp [initial]
    · rw [Store.put_val_ne _ _ hy]
      simp [initial, hy]
  have hraw := (RA.step_fork τ (seed {τ}).val).trans
    (newStep_some hv (show forkF (𝕍 := Val A) (.view View.zero) = some (.view View.zero) from rfl))
  obtain ⟨O, hs, hm⟩ : ∃ O, (raLockM A (Val A) One).step (fork τ) (seed {τ}) = some O ∧
      Res.mk {l} (l, seed {l, τ}) ∈ O := by
    refine ⟨_, sub_step_some (G := wfInv A (Val A)) hraw, mem_subSet.mpr ?_⟩
    exact ⟨l, by rw [← (wfInv A (Val A)).supp_val]; exact fresh,
      Finset.notMem_empty l, by rw [he]⟩
  have hx : (lockMachine ℒ).Exits (Tree.op (fork τ)) (seed {τ}, .some ∅) {l} l
      (seed {l, τ}, .some ∅) := by
    apply exits_op_iff.mpr
    change ∃ O', lockStep ℒ (fork τ) (seed {τ}, .some ∅) (ℒ.op (fork τ)) = some O' ∧ _
    rw [hf, lockStep, hs]
    refine ⟨_, rfl, ⟨{l}, l, seed {l, τ}, hm, rfl⟩, ?_, ?_, ?_⟩
    · change {l} ⊆ supp (l, seed {l, τ}, Free.some (∅ : Finset Unit))
      rw [supp_prod, supp_name]
      exact Finset.subset_union_left
    · exact (Finset.disjoint_singleton.mpr hl).mono_right (supp_subset (supports_fork τ))
    · rw [supp_lockState]
      exact Finset.disjoint_singleton_left.mpr fresh
  have hy : (lockMachine ℒ).Exits (Tree.op (release l)) (seed {l, τ}, .some ∅) ∅ ()
      (seed {l, τ}, .some {()}) := by
    apply exits_op_iff.mpr
    change ∃ O', lockStep ℒ (release l) (seed {l, τ}, .some ∅) (ℒ.op (release l)) = some O' ∧ _
    rw [hr]
    exact ⟨_, rfl, ⟨(), ∅, rfl, hok, rfl⟩, Finset.empty_subset _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
  have hex := Exits.bind supports_release hx (Finset.disjoint_empty_right _) hy
  rw [Finset.union_empty] at hex
  exact hex

variable {X : Type} [Nominal A X] {l : A} {Q : Set (X × WStore A (Val A))}

private theorem public_key {p : X × (WStore A (Val A) × Free Unit)}
    (hm : p ∈ starPost (upPost Unit Q) (LockInv (oneLock viewOnly l)))
    (hf : p.2.2 = Free.some {()}) : l ∈ supp (𝔸 := A) p := by
  obtain ⟨x, w, F⟩ := p
  obtain ⟨a, b, -, ⟨G, ρ, γ, hG, hρ, hj⟩, hj'⟩ := hm
  have hF : F = Free.some G := by
    rcases hj'.2 with h | h
    · exact h.2.trans hG
    · rw [hG] at h
      cases h.1
  have he := Free.some.inj (hF.symm.trans hf)
  obtain ⟨r, _, hr, _, hrr⟩ := hρ.erase (i := ()) (by rw [he]; simp)
  obtain ⟨-, σ, -, V, hV, -⟩ := hr
  have hkey : w.val.val l = some (.view V) := Store.join_val
    (join_comm (show Join a.1.val b.1.val w.val from hj'.1))
    (Store.join_val (show Join ρ.val γ.val b.1.val from hj)
      (Store.join_val (show Join r.val _ ρ.val from hrr) hV))
  rw [supp_prod, supp_lockState, (wfInv A (Val A)).supp_val]
  exact Finset.mem_union_right _ (Store.mem_supp_of_val hkey)

private theorem no_private_key {p : X × (WStore A (Val A) × Free Unit)} {B : Finset A}
    (hm : p ∈ starPost (upPost Unit Q) (LockInv (oneLock viewOnly l)))
    (hf : p.2.2 = Free.some {()}) (hav : Avoids B (starPost (upPost Unit Q) (LockInv (oneLock viewOnly l)))) :
    l ∈ supp (𝔸 := A) (Res.mk B p) := by
  rw [Res.supp_mk, Finset.mem_sdiff]
  refine ⟨public_key hm hf, fun hb => ?_⟩
  obtain ⟨s, hs, hd⟩ := hav
  have hl := Finset.disjoint_left.mp hd hb
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (s ∪ supp p)
  rw [Finset.mem_union, not_or] at hz
  let π := FinPerm.swap l z
  have hm' := Supports.smul_mem (π := π) hs (fun a ha =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hl (e ▸ ha)) (fun e => hz.1 (e ▸ ha))) hm
  have hx := public_key hm' (show (π • p).2.2 = Free.some {()} from hf)
  rw [mem_supp_smul] at hx
  have he : π⁻¹ l = z := by rw [← FinPerm.swap_apply_right l z, FinPerm.inv_apply_self]
  exact hz.2 (he ▸ hx)

theorem dynamicRelease_not_par (τ l : A) (hl : l ≠ τ) (Q : Set ((Unit × Unit) × WStore A (Val A))) :
    ¬ (lockMachine (oneLock viewOnly l)).Triple
      ((oneSched viewOnly l).inter (dynamicRelease τ) (Tree.ret ()))
      (star (up Unit (star (scA τ (fun _ => none)) {emp})) (LockInv (oneLock viewOnly l)))
      (starPost (upPost Unit Q) (LockInv (oneLock viewOnly l))) := by
  intro tr
  let w := (seed {τ}, Free.some (∅ : Finset Unit))
  have hp : w ∈ star (up Unit (star (scA τ zeroHeap) {emp})) (LockInv (oneLock viewOnly l)) :=
    ⟨(seed {τ}, .none), (emp, .some ∅),
      ⟨⟨seed {τ}, emp, initial_sc τ Heap.empty rfl, rfl, join_emp _⟩, rfl⟩,
      ⟨∅, emp, emp, rfl, .nil, join_emp _⟩, join_emp _, Or.inl ⟨rfl, rfl⟩⟩
  have hs : FunSupports (↑(∅ : Finset A) : Set A)
      (fun u : Unit => (Tree.ret (u, ()) : Tree (S A).R (Unit × Unit))) := by
    intro π _ u
    rw [Tree.smul_ret]
  have hex := Exits.bind hs (dynamic_exit τ l hl) (Finset.disjoint_empty_right _) (.ret _ _)
  rw [Finset.union_empty, ← Sched.inter_ret_right (oneSched viewOnly l)] at hex
  obtain ⟨B, x, h, v, he, -, hav, hj, hm⟩ := (tr w hp emp w (join_emp w)).2 _ _ _ hex
  obtain rfl : h = v := join_func (join_emp h) hj
  have hF : h.2 = Free.some {()} := (res_lockState he).1.symm
  have hk := no_private_key hm hF hav
  rw [← he, Res.supp_mk, Finset.mem_sdiff] at hk
  exact hk.2 (Finset.mem_singleton_self _)

theorem idle_thread :
    (raLockM A (Val A) One).Thread (TAct One (raW A (Val A))) (Tree.ret ())
      {emp} {q | q.2 = emp} := by
  have hq := supports_snd_mem (B := Unit) (supports_emp (𝔸 := A) (W := WStore A (Val A)))
  exact ⟨Acts.ret _ (), Triple.ret hq (fun _ h => h),
    ⟨∅, fun π _ => Tree.smul_ret π ()⟩, ⟨_, hq⟩⟩

theorem viewOnly_names (l : A) :
    supp (viewLock (El := One) viewOnly l () ()) ⊆ {l} ∧ ((oneLock viewOnly l).R ()).Nonempty := by
  refine ⟨supp_subset fun π hf => ?_, seed {l}, rfl, _, rfl, initial_sc l Heap.empty rfl⟩
  change π • fam l = fam l
  rw [smul_fam, hf l (by simp)]

end Silmaril.Proofs.SSA.RARawTriples
