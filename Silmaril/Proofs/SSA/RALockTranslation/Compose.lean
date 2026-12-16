module

public import Silmaril.SSA.RALockTranslation.Compose.Defs

/-! Sequencing, iteration and scheduled parallel composition for Neel Krishnaswami's
named RA locks. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Y Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {R : Set (Y × Heap A)} {τ : A}

omit [Infinite A] in
/-- Rename a critical section with an arbitrary RA thread body. -/
theorem smul_withLock {i : Srt} (π : FinPerm A) (f : Fam A (El i) (WStore A (Val A)))
    (l τ : A) (b : Tree (raLockSig A (Val A) El).R X) :
    π • withLock f l τ b = withLock (π • f) (π l) (π τ) (π • b) := by
  have ht : π • takeOp f = takeOp (π • f) := by
    unfold takeOp
    erw [Tree.smul_op (S := raLockSig A (Val A) El)]
    rfl
  have he : π • exhaleOp f = exhaleOp (π • f) := by
    unfold exhaleOp
    erw [Tree.smul_op (S := raLockSig A (Val A) El)]
    rfl
  have hj : π • memOp El (⟨.join, (l, τ)⟩ : (raSig A (Val A)).Act) =
      memOp El (⟨.join, (π l, π τ)⟩ : (raSig A (Val A)).Act) := by
    unfold memOp
    erw [Tree.smul_op (S := raLockSig A (Val A) El)]
    rfl
  have hf : π • memOp El (⟨.fork, l⟩ : (raSig A (Val A)).Act) =
      memOp El (⟨.fork, π l⟩ : (raSig A (Val A)).Act) := by
    unfold memOp
    erw [Tree.smul_op (S := raLockSig A (Val A) El)]
    rfl
  simp only [withLock, Tree.smul_bind, ht, hj, hf, he, Tree.smul_ret, Prod.smul_mk, smul_inv_smul]

omit [Infinite A] in
/-- Renaming a translated section also renames its *incoming* key. Useful
when the section follows a fork and that key is still unknown. -/
theorem smul_locked {i : Srt} (π : FinPerm A) (f : Fam A (El i) (WStore A (Val A)))
    (l : A) (c : Tree (heapSig A).R X) (τ : A) :
    π • locked f l c τ = locked (π • f) (π l) (π • c) (π τ) := by
  unfold locked body
  erw [smul_withLock, smul_embed, smul_lower]

/-- Support of a continuation formed from supported heap bodies, uniformly
over both the previous result and the fresh key. -/
theorem supports_locked {i : Srt} (f : Fam A (El i) (WStore A (Val A))) (l : A)
    {k : X → Tree (heapSig A).R Y} {d : Finset A} (hk : FunSupports (↑d : Set A) k) :
    FunSupports (↑(insert l (supp f ∪ d)) : Set A) (fun p : X × A => locked f l (k p.1) p.2) := by
  intro π hf p
  have h := supp_supports f π (fun a ha => hf a (by simp [Finset.mem_coe.mp ha]))
  dsimp only
  rw [smul_locked, h, hf l (by simp), hk π (fun a ha => hf a (by simp [Finset.mem_coe.mp ha]))]
  rfl

omit [Nominal A X] in
/-- A lowered heap body has only ordinary memory actions. -/
theorem body_acts (g : Registry A L El) (l : A) (c : Tree (heapSig A).R X) :
    Acts (Registered g) (body El l c) := by
  exact acts_embed (P := fun _ => True) (fun a _ => .mem a)
    ⟨fun _ => True, trivial, fun _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩⟩

omit [Nominal A X] in
/-- Every lowered section has registered transfers, even with retirement. -/
theorem registered_locked (g : Registry A L El) (i : L) (τ : A) (c : Tree (heapSig A).R X) :
    Acts (Registered g) (locked (g.family i) (g.key i) c τ) := by
  exact Acts.bind (Acts.op (.take i)) fun _ => Acts.bind (Acts.op (.mem _)) fun _ =>
    Acts.bind (body_acts g _ c) fun _ => Acts.bind (Acts.op (.mem _)) fun _ =>
      Acts.bind (Acts.op (.give i)) fun _ => Acts.ret _ _

/-- Infer the full scheduled-action discipline for a heap critical section. -/
theorem inside (g : Registry A L El) (i : L) (τ : A)
    {d : Finset A} (hq : Supports (↑d : Set A) Q) {c : Tree (heapSig A).R X}
    (hc : (heapMachine A).Thread (fun a => a.kind ≠ .free) c (star P (guard (g.inv i)))
      (starPost Q (guard (g.inv i)))) :
    (raLockM A (Val A) El).Thread (Registered g)
      (locked (g.family i) (g.key i) c τ) (pre τ P) (result Q) := by
  have h := locked_thread (g.inv i) (g.key i) (g.sort i) (g.index i) τ hq hc
  refine ⟨?_, h.triple, h.sup, h.supQ⟩
  exact registered_locked g i τ c

private theorem bind_supported {B : (raLockSig A (Val A) El).Act → Prop}
    {c : Tree (raLockSig A (Val A) El).R X} {k : X → Tree (raLockSig A (Val A) El).R Y}
    {U : Set (WStore A (Val A))} {T : Set (X × WStore A (Val A))}
    {V : Set (Y × WStore A (Val A))} {d r : Finset A}
    (hc : (raLockM A (Val A) El).Thread B c U T)
    (hk : ∀ x, (raLockM A (Val A) El).Triple (k x) {w | (x, w) ∈ T} V)
    (act : ∀ x, Acts B (k x)) (hs : FunSupports (↑d : Set A) k) (hv : Supports (↑r : Set A) V) :
    (raLockM A (Val A) El).Thread B (c.bind k) U V := by
  obtain ⟨t, ht⟩ := hc.sup
  obtain ⟨q, hq⟩ := hc.supQ
  refine ⟨hc.acts.bind act, Triple.bind raLockM_equivariant ht hq hv hc.triple hk,
    ⟨t ∪ d, ?_⟩, ⟨r, hv⟩⟩
  rw [Finset.coe_union]
  exact Tree.supports_bind ht hs

/-- Package a supported body postcondition with the unchanged view key. -/
theorem outside_of_body (g : Registry A L El) (τ : A) {c : Tree (heapSig A).R X}
    {q : Finset A} (hq : Supports (↑q : Set A) Q)
    (h : (raLockM A (Val A) El).Thread (TAct El (raW A (Val A))) (body El τ c) (pre τ P) (post τ Q)) :
    (raLockM A (Val A) El).Thread (Registered g) (outside El c τ) (pre τ P) (result Q) := by
  have hr := supports_result hq
  refine bind_supported (d := {τ}) ⟨body_acts g τ c, h.triple, h.sup, h.supQ⟩
    (fun _ => Triple.ret hr fun _ hw => hw) (fun _ => Acts.ret _ _) ?_ hr
  intro π hf x
  simp only [Tree.smul_ret, Prod.smul_mk, show π • τ = τ from hf τ (by simp)]

/-- Compile an ordinary heap thread between lock operations. -/
theorem outside_thread (g : Registry A L El) (τ : A) {c : Tree (heapSig A).R X}
    (hc : (heapMachine A).Thread (fun a => a.kind ≠ .free) c P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (outside El c τ) (pre τ P) (result Q) := by
  have h := body_thread (El := El) τ hc
  obtain ⟨q, hq⟩ := hc.supQ
  exact outside_of_body g τ hq h

/-- A continuation is checked on the source heap slice for the result,
at the private view key actually returned by its predecessor. -/
theorem sequence {B : (raLockSig A (Val A) El).Act → Prop}
    {c : Tree (raLockSig A (Val A) El).R (X × A)}
    {k : X × A → Tree (raLockSig A (Val A) El).R (Y × A)} {d r : Finset A}
    (hc : (raLockM A (Val A) El).Thread B c (pre τ P) (result Q))
    (hk : ∀ p, (raLockM A (Val A) El).Thread B (k p) (pre p.2 {h | (p.1, h) ∈ Q}) (result R))
    (hs : FunSupports (↑d : Set A) k) (hr : Supports (↑r : Set A) R) :
    (raLockM A (Val A) El).Thread B (c.bind k) (pre τ P) (result R) := by
  exact bind_supported hc (fun p => (hk p).triple) (fun p => (hk p).acts) hs (supports_result hr)

/-- Partial correctness of arbitrarily many key-changing critical sections. -/
theorem iteration {B : (raLockSig A (Val A) El).Act → Prop}
    {c : X × A → Tree (raLockSig A (Val A) El).R ((Y ⊕ X) × A)} {d q r : Finset A}
    (hc : ∀ p, (raLockM A (Val A) El).Thread B (c p) (pre p.2 {h | (p.1, h) ∈ Q})
      (result (sumPost R Q)))
    (hs : FunSupports (↑d : Set A) c) (hq : Supports (↑q : Set A) Q)
    (hr : Supports (↑r : Set A) R) (x : X) (τ : A) :
    (raLockM A (Val A) El).Thread B (repeatBody c x τ) (pre τ {h | (x, h) ∈ Q}) (result R) := by
  have hroute : FunSupports (↑d : Set A)
      (fun z : (Y ⊕ X) × A => Tree.ret (R := (raLockSig A (Val A) El).R) (route z)) := by
    rintro π _ ⟨y | x, a⟩ <;> rw [Tree.smul_ret] <;> rfl
  have hpost := supports_sumPost (supports_result hr) (supports_result hq)
  refine Thread.dagger (sc := d) raLockM_equivariant ?_ (supports_result hr) hpost ?_ (x, τ)
  · intro π hf p
    rw [Tree.smul_bind, hs π hf p]
    simp only [hroute π hf, smul_inv_smul]
  · intro p
    refine bind_supported (hc p) ?_ (fun _ => Acts.ret _ _) hroute hpost
    rintro ⟨y | x, a⟩ <;> exact Triple.ret hpost fun _ h => h

/-- Every designated transfer and memory operation meets the
pinned local action discipline. -/
theorem registered_admissible (g : Registry A L El) (a : (raLockSig A (Val A) El).Act)
    (h : Registered g a) : TAct El (raW A (Val A)) a := by
  cases h with
  | mem b => exact TAct.base _ (GAct.loc (GLocal.base b (raW_localAct b)))
  | take i => exact TAct.take _
  | give i => exact TAct.base _ (GAct.loc (GLocal.exhale _ (viewLock_determinate _ _ _ _)))

/-- Common named-scheduler rule for registered threads. The
private assertions can include held views or a change of key. -/
theorem parallel_registered [DecidableEq L] (g : Registry A L El) {K : Finset A}
    (hK : ∀ i, supp (g.family i) ⊆ K) (he : ∀ i, determinesReply (g.family i) (g.index i))
    {c : Tree (raLockSig A (Val A) El).R X} {d : Tree (raLockSig A (Val A) El).R Y}
    {U V : Set (WStore A (Val A))} {T : Set (X × WStore A (Val A))} {S : Set (Y × WStore A (Val A))}
    (hc : (raLockM A (Val A) El).Thread (Registered g) c U T)
    (hd : (raLockM A (Val A) El).Thread (Registered g) d V S) :
    (lockMachine g.locks).Triple (g.sched.inter c d) (star (up L (star U V)) (LockInv g.locks))
      (starPost (upPost L (parPost A T S)) (LockInv g.locks)) := by
  have typ := registered_admissible g
  have bound : ∀ a, Registered g a → staticFamilies K a := by
    intro a h
    cases h with
    | mem b => exact trivial
    | take i => exact hK i
    | give i => exact hK i
  exact raLocks_par g.inv g.key g.sort g.index g.inj hK he
    ⟨hc.acts.mono typ, hc.triple, hc.sup, hc.supQ⟩ ⟨hd.acts.mono typ, hd.triple, hd.sup, hd.supQ⟩
    (hc.acts.mono bound) (hd.acts.mono bound)

/-- A framed triple on the original named scheduler. Sensitive arguments
are bounded by construction. No support bound on the protected payloads. -/
theorem parallel [DecidableEq L] (g : Registry A L El) {K : Finset A}
    (hK : ∀ i, supp (g.family i) ⊆ K) (he : ∀ i, determinesReply (g.family i) (g.index i))
    {c : Tree (raLockSig A (Val A) El).R (X × A)}
    {d : Tree (raLockSig A (Val A) El).R (Y × A)} {T : Set (Heap A)} {ρ : A}
    (hc : (raLockM A (Val A) El).Thread (Registered g) c (pre τ P) (result Q))
    (hd : (raLockM A (Val A) El).Thread (Registered g) d (pre ρ T) (result R)) :
    (lockMachine g.locks).Triple (g.sched.inter c d)
      (star (up L (star (pre τ P) (pre ρ T))) (LockInv g.locks))
      (starPost (upPost L (parPost A (result Q) (result R))) (LockInv g.locks)) :=
  parallel_registered g hK he hc hd

end SSA.RALockTranslation.Proofs
