module

public import Silmaril.SSA.RALockTranslation.Section.Defs

/-! Neel Krishnaswami's critical section, parameterized by a source heap contract.
The bind argument generalizes Model/RALock, §9.4(d). See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {i : Srt}
  {P G : Set (Heap A)} {Q : Set (X × Heap A)} {l τ : A}

theorem resource_determinate (l : A) {F : Fam A Unit (Heap A)} (hf : F.Determinate) :
    (resource l F).Determinate := by
  exact determinate (l := l) (fun _ => Set.Subset.rfl) hf

/-- All branches of the heap tree may allocate, choose, read and write. -/
theorem body_thread (τ : A) {c : Tree (heapSig A).R X}
    (hc : (heapMachine A).Thread (fun a => a.kind ≠ .free) c P Q) :
    (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) (body El τ c) (pre τ P) (post τ Q) := by
  obtain ⟨s, hs⟩ := hc.sup
  obtain ⟨t, ht⟩ := hc.supQ
  exact thread_embed raW_equivariant WStore.w1 (fun a _ => raW_localAct a)
    (heap_thread_exact τ hs ht hc.acts hc.triple)

/-- It suffices to check the body separately for each pair of heaps
admitting compatible well-formed representations at the two view keys. -/
theorem withLock_fits (f : Fam A (El i) (WStore A (Val A))) (e : El i)
    (hd : f.Determinate) (take : ∀ a, f.sat a ⊆ pre l G) (give : pre l G ⊆ f.sat e)
    {d : Finset A} (hq : Supports (↑d : Set A) Q) {b : Tree (raLockSig A (Val A) El).R X}
    (run : ∀ h ∈ P, ∀ k ∈ G, (star (scA τ h.val) (scA l k.val)).Nonempty →
      (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) b
        (scA l (h.union k).val) (post l (starPost Q G))) :
    (raLockM A (Val A) El).Triple (withLock f l τ b) (pre τ P) (result Q) := by
  have hR := supports_result hq
  have hE := raLockM_equivariant (𝔸 := A) (𝕍 := Val A) (El := El)
  rintro w ⟨h, hh, hw⟩
  obtain ⟨sh, hsh⟩ := SC.exists_funSupports hw
  have hp := supports_scA hsh τ
  refine (Triple.bind hE (Tree.supports_op (supp_supports _))
    (supports_inhalePost f hp) hR (triple_take f hp) fun a => ?_) w hw
  rintro w' ⟨q, p, hq', hp', hj⟩
  obtain ⟨k, hk, hsc⟩ := take a hq'
  have hb := run h hh k hk ⟨w', p, q, hp', hsc, join_comm hj⟩
  obtain ⟨s, hs⟩ := hb.sup
  obtain ⟨t, ht⟩ := hb.supQ
  obtain ⟨sk, hsk⟩ := SC.exists_funSupports hsc
  refine (Triple.bind hE (Tree.supports_op (supp_supports _))
    (supports_snd_mem (supports_scA (funSupports_hunion hsh hsk) l)) hR
    (raLockM_triple raW_triple_sync) fun _ => ?_) w' ⟨p, q, hp', hsc, join_comm hj⟩
  intro u hu
  refine (Triple.bind hE hs ht hR hb.triple fun x => ?_) u hu
  rintro u' ⟨m, ⟨h', k', hx, hk', hj'⟩, hm⟩
  obtain ⟨hdis, rfl⟩ := Heap.join_iff.mp hj'
  have sep : ∀ y, h'.val y = none ∨ k'.val y = none := fun y => by
    by_cases hy : h'.val y = none
    · exact .inl hy
    exact .inr (not_ne_iff.mp fun hy' =>
      Finset.disjoint_left.mp hdis ((h'.hdom y).mpr hy) ((k'.hdom y).mpr hy'))
  have hs₁ := funSupports_of_dom (σ := h'.val) fun y hy => (h'.hdom y).mpr hy
  have hs₂ := funSupports_of_dom (σ := k'.val) fun y hy => (k'.hdom y).mpr hy
  refine (Triple.bind hE (Tree.supports_op (supp_supports _))
    (supports_unsyncPost hs₁ hs₂ l) hR (raLockM_triple (raW_triple_unsync sep))
    fun (n : A) => ?_) u' hm
  rintro z ⟨p', q', hp'', hq'', hj''⟩
  have hf := supports_scA hs₁ n
  have he := supports_eq_and hf e
  simp only [and_comm (a := _ = e)] at he
  refine (Triple.bind hE (Tree.supports_op (supp_supports _)) he hR
    (Triple.withTake (triple_exhale (M₀ := raW A (Val A)) WStore.w1 hd e hf).1)
    fun _ => ?_) z ⟨q', p', give ⟨k', hk', hq''⟩, hp'', join_comm hj''⟩
  exact Triple.ret hR fun _ hu => ⟨h', hx, hu.1⟩

/-- Only realizable separated inputs need a body triple. Precision suffices
for release. The acquired heap and returned heap need not have equal domains. -/
theorem withLock_thread (f : Fam A (El i) (WStore A (Val A))) (e : El i)
    (hd : f.Determinate) (take : ∀ a, f.sat a ⊆ pre l G) (give : pre l G ⊆ f.sat e)
    {d : Finset A} (hq : Supports (↑d : Set A) Q) {b : Tree (raLockSig A (Val A) El).R X}
    (hb : (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) b
      (pre l (star P G)) (post l (starPost Q G))) :
    (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) (withLock f l τ b)
      (pre τ P) (result Q) := by
  obtain ⟨s, hs⟩ := hb.sup
  have hR := supports_result hq
  refine ⟨?_, ?_, ⟨_, supports_withLock f l τ hs⟩, ⟨_, hR⟩⟩
  · have mem (a : (raSig A (Val A)).Act) : Acts (TAct El (raW A (Val A))) (memOp El a) :=
      Acts.op (TAct.base _ (GAct.loc (GLocal.base a (raW_localAct a))))
    exact Acts.bind (Acts.op (TAct.take f)) fun _ => Acts.bind (mem _) fun _ =>
      Acts.bind hb.acts fun _ => Acts.bind (mem _) fun _ =>
        Acts.bind (Acts.op (TAct.base _ (GAct.loc (GLocal.exhale f hd)))) fun _ => Acts.ret _ _
  refine withLock_fits f e hd take give hq ?_
  rintro h hh k hk ⟨_, _, _, hp, hsc, hj⟩
  have split := (separate hp hsc hj).2
  exact ⟨hb.acts, fun u hu => hb.triple u ⟨_, ⟨h, k, hh, hk, split⟩, hu⟩, hb.sup, hb.supQ⟩

/-- Compile a heap critical section for the original named RA machine. -/
theorem locked_thread (I : HInv A (Val A)) (l : A) (i : Srt) (e : El i) (τ : A)
    {d : Finset A} (hq : Supports (↑d : Set A) Q) {c : Tree (heapSig A).R X}
    (hc : (heapMachine A).Thread (fun a => a.kind ≠ .free) c (star P (guard I))
      (starPost Q (guard I))) :
    (raLockM A (Val A) El).Thread (TAct El (raW A (Val A)))
      (locked (viewLock I l i e) l c τ) (pre τ P) (result Q) := by
  exact withLock_thread _ e (viewLock_determinate I l i e)
    (fun a w hw => ((viewLock_sat I l i e a w).mp hw).2)
    (fun w hw => (viewLock_sat I l i e e w).mpr ⟨rfl, hw⟩) hq (body_thread l hc)

/-- Compile a determinate source family, even with a hidden variable footprint. -/
theorem resource_thread (l τ : A) {F : Fam A Unit (Heap A)} (hf : F.Determinate)
    {d : Finset A} (hq : Supports (↑d : Set A) Q) {c : Tree (heapSig A).R X}
    (hc : (heapMachine A).Thread (fun a => a.kind ≠ .free) c (star P (F.sat ()))
      (starPost Q (F.sat ()))) :
    (raLockM A (Val A) One).Thread (TAct One (raW A (Val A)))
      (locked (El := One) (i := ()) (resource l F) l c τ) (pre τ P) (result Q) := by
  exact withLock_thread (El := One) (i := ()) _ () (resource_determinate l hf)
    (fun _ => Set.Subset.rfl) Set.Subset.rfl hq (body_thread l hc)

end SSA.RALockTranslation.Proofs
