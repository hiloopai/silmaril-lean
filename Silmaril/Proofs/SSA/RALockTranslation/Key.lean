module

public import Silmaril.SSA.RALockTranslation.Key.Defs

/-! Keep a caller's view key using fork and join in Neel Krishnaswami's RA
machine. This additional protocol uses the original lock families.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {P G : Set (Heap A)} {Q : Set (X × Heap A)}
  {τ : A} {s t : Finset A}

omit [Infinite A] in
/-- A fixed return key adds at most that key to the heap post's support. -/
theorem supports_post (τ : A) (hq : Supports (↑t : Set A) Q) :
    Supports (↑(insert τ t) : Set A) (post τ Q) := by
  refine supports_set fun π hf _ ⟨h, hh, hw⟩ => ?_
  have hs := SC.smul π hw
  rw [hf τ (by simp)] at hs
  exact ⟨π • h, hq.smul_mem (fun a ha => hf a (Finset.mem_insert_of_mem ha)) hh, hs⟩

omit [Infinite A] in
/-- The temporary view key does not add support to the whole tree. -/
theorem supports_keepKey (τ : A) {k : A → Tree (raLockSig A (Val A) El).R (X × A)}
    (hk : FunSupports (↑s : Set A) k) : Supports (↑(insert τ s) : Set A) (keepKey τ k) := by
  intro π hf
  have eq := hf τ (by simp)
  have he (n : A) := hk π (fun a ha => hf a (Finset.mem_insert_of_mem ha)) n
  have hf' : π • memOp El (⟨.fork, τ⟩ : (raSig A (Val A)).Act) = memOp El ⟨.fork, τ⟩ := by
    unfold memOp
    erw [Tree.smul_op (S := raLockSig A (Val A) El)]
    exact congrArg (β := Tree (raLockSig A (Val A) El).R A) (fun a => memOp El ⟨.fork, a⟩) eq
  have hj (n : A) : π • memOp El (⟨.join, (τ, n)⟩ : (raSig A (Val A)).Act) =
      memOp El (⟨.join, (τ, π • n)⟩ : (raSig A (Val A)).Act) := by
    unfold memOp
    erw [Tree.smul_op (S := raLockSig A (Val A) El)]
    exact congrArg (β := Tree (raLockSig A (Val A) El).R Unit) (fun a => memOp El ⟨.join, (a, π n)⟩) eq
  simp only [keepKey, Tree.smul_bind, hf', he, hj, Tree.smul_ret, Prod.smul_fst, Prod.smul_snd, smul_inv_smul]
  congr 1
  funext n
  congr 1
  funext r
  erw [smul_inv_smul]

/-- Framed partial correctness at the original key. The callee may
change keys arbitrarily often, provided it returns a current view. -/
theorem keepKey_thread (τ : A) {B : (raLockSig A (Val A) El).Act → Prop}
    (fork : B (baseAct A _ El ⟨.fork, τ⟩)) (join : ∀ n, B (baseAct A _ El ⟨.join, (τ, n)⟩))
    {k : A → Tree (raLockSig A (Val A) El).R (X × A)}
    (hk : FunSupports (↑s : Set A) k) (hq : Supports (↑t : Set A) Q)
    (hc : ∀ n, (raLockM A (Val A) El).Thread B (k n) (pre n P) (result Q)) :
    (raLockM A (Val A) El).Thread B (keepKey τ k) (pre τ P) (post τ Q) := by
  have hpost := supports_post τ hq
  refine ⟨?_, ?_, ⟨_, supports_keepKey τ hk⟩, ⟨_, hpost⟩⟩
  · exact Acts.bind (Acts.op fork) fun n => (hc n).acts.bind fun r =>
      Acts.bind (Acts.op (join r.2)) fun _ => Acts.ret _ _
  let σ : A → Option (Val A) := fun _ => none
  have he (h : Heap A) : hunion h.val σ = h.val := funext fun _ => hunion_left rfl
  have hσ : FunSupports (↑(∅ : Finset A) : Set A) σ := fun _ _ _ => rfl
  have hE := raLockM_equivariant (𝔸 := A) (𝕍 := Val A) (El := El)
  rintro w ⟨h, hh, hw⟩
  obtain ⟨sh, hsh⟩ := SC.exists_funSupports hw
  refine (Triple.bind hE (Tree.supports_op (supp_supports _)) (supports_unsyncPost hsh hσ τ)
    hpost (raLockM_triple (raW_triple_unsync (fun _ => .inr rfl))) fun n => ?_) w (by rw [he]; exact hw)
  rintro u ⟨a, b, ha, hb, hj⟩
  obtain ⟨sk, hsk⟩ := (hc n).sup
  have hm : Supports (↑(t ∪ insert τ ∅) : Set A) (starPost (result Q) (scA τ σ)) := by
    rw [Finset.coe_union]
    exact supports_starPost (supports_result hq) (supports_scA hσ τ)
  have framed := Triple.frame (supports_result hq) (supports_scA hσ τ) (hc n).triple
  refine (Triple.bind hE hsk hm hpost framed fun r => ?_) u ⟨a, b, ⟨h, hh, ha⟩, hb, hj⟩
  rintro u' ⟨a', b', ⟨h', hh', ha'⟩, hb', hj'⟩
  obtain ⟨su, hsu⟩ := SC.exists_funSupports ha'
  refine (Triple.bind hE (Tree.supports_op (supp_supports _))
    (supports_snd_mem (supports_scA (funSupports_hunion hsu hσ) τ)) hpost
    (raLockM_triple raW_triple_sync) fun _ => ?_) u' ⟨a', b', ha', hb', hj'⟩
  exact Triple.ret hpost fun _ hz => ⟨h', hh', by rwa [he] at hz⟩

/-- Uniform support over the unknown incoming key. -/
theorem supports_entry {i : Srt} (f : Fam A (El i) (WStore A (Val A))) (l : A)
    {b : Tree (raLockSig A (Val A) El).R X} (hs : Supports (↑s : Set A) b) :
    FunSupports (↑(insert l (supp f ∪ s)) : Set A) (fun n => withLock f l n b) := by
  intro π hf n
  have he := supp_supports f π (fun a ha => hf a (by simp [Finset.mem_coe.mp ha]))
  dsimp only
  rw [smul_withLock, he, hf l (by simp), hs π (fun a ha => hf a (by simp [Finset.mem_coe.mp ha]))]
  rfl

/-- The caller keeps its key. The inner body works at the lock's
key and restores the exact invariant beside its private post. -/
theorem nested_thread {i : Srt} (f : Fam A (El i) (WStore A (Val A))) (e : El i) (l τ : A)
    (hd : f.Determinate) (take : ∀ a, f.sat a ⊆ pre l G) (give : pre l G ⊆ f.sat e)
    (hq : Supports (↑t : Set A) Q) {b : Tree (raLockSig A (Val A) El).R X}
    (hb : (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) b
      (pre l (star P G)) (post l (starPost Q G))) :
    (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) (nested f l τ b)
      (pre τ P) (post τ Q) := by
  obtain ⟨d, hs⟩ := hb.sup
  have mem (a : (raSig A (Val A)).Act) : TAct El (raW A (Val A)) (baseAct A _ El a) :=
    TAct.base _ (GAct.loc (GLocal.base a (raW_localAct a)))
  exact keepKey_thread τ (mem _) (fun _ => mem _) (supports_entry f l hs) hq
    (fun _ => withLock_thread f e hd take give hq hb)

/-- Enter a named lock around any registered thread working at its key.
The calling thread will receive a new key. -/
theorem withLock_registered (g : Registry A L El) (i : L) (τ : A) (hq : Supports (↑t : Set A) Q)
    {b : Tree (raLockSig A (Val A) El).R X}
    (hb : (raLockM A (Val A) El).Thread (Registered g) b
      (pre (g.key i) (star P (guard (g.inv i)))) (post (g.key i) (starPost Q (guard (g.inv i))))) :
    (raLockM A (Val A) El).Thread (Registered g) (withLock (g.family i) (g.key i) τ b)
      (pre τ P) (result Q) := by
  have tr := withLock_thread (τ := τ) (g.family i) (g.index i) (viewLock_determinate _ _ _ _)
    (fun a w hw => ((viewLock_sat _ _ _ _ a w).mp hw).2)
    (fun w hw => (viewLock_sat _ _ _ _ _ w).mpr ⟨rfl, hw⟩) hq
    ⟨hb.acts.mono (registered_admissible g), hb.triple, hb.sup, hb.supQ⟩
  refine ⟨?_, tr.triple, tr.sup, tr.supQ⟩
  exact Acts.bind (Acts.op (.take i)) fun _ => Acts.bind (Acts.op (.mem _)) fun _ =>
    Acts.bind hb.acts fun _ => Acts.bind (Acts.op (.mem _)) fun _ =>
      Acts.bind (Acts.op (.give i)) fun _ => Acts.ret _ _

/-- Enter a named lock as a subcomputation, restoring the surrounding
section's key so that it can release its own guard. -/
theorem nested_registered (g : Registry A L El) (i : L) (τ : A) (hq : Supports (↑t : Set A) Q)
    {b : Tree (raLockSig A (Val A) El).R X}
    (hb : (raLockM A (Val A) El).Thread (Registered g) b
      (pre (g.key i) (star P (guard (g.inv i)))) (post (g.key i) (starPost Q (guard (g.inv i))))) :
    (raLockM A (Val A) El).Thread (Registered g) (nested (g.family i) (g.key i) τ b)
      (pre τ P) (post τ Q) := by
  obtain ⟨d, hs⟩ := hb.sup
  exact keepKey_thread τ (.mem _) (fun _ => .mem _) (supports_entry (g.family i) (g.key i) hs)
    hq (fun n => withLock_registered g i n hq hb)

end SSA.RALockTranslation.Proofs
