module

public import Silmaril.SSA.RALockTranslation.Flow.Defs

/-! Composition of named transfers on Neel Krishnaswami's heap and
RA thread machines. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L X Y : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [Nominal A X] [Nominal A Y]
  {g : Registry A L El} {τ : A} {r : Bool} {K H : Finset L}
  {out : X → Finset L} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (sourceSig A).R X} {d : Tree (raLockSig A (Val A) El).R X}
  {s t : Finset A}

/-- Only the reservation predicate needs nominal support. Lock
identifiers need no action of the name permutations. -/
theorem supports_carried (hr : FunSupports (↑s : Set A) (fun x => reserves g (out x)))
    (hq : Supports (↑t : Set A) Q) :
    Supports (↑(s ∪ insert τ t) : Set A) (carried g τ r Q out) := by
  apply supports_set
  rintro π hp ⟨x, w⟩ ⟨p, v, hm, hv, hj⟩
  have hk := hr π (fun a ha => hp a (Finset.mem_union_left _ ha)) x
  have hf : ∀ a ∈ insert τ t, π a = a := fun a ha => hp a (Finset.mem_union_right _ ha)
  refine ⟨π • p, π • v, ?_, ?_, NomSepAlg.join_smul π hj⟩
  · cases r
    · exact (supports_post τ hq).smul_mem hf (show (x, p) ∈ post τ Q from hm)
    · exact (supports_post τ (supports_retired hq)).smul_mem hf
        (show (x, p) ∈ post τ (starPost Q (zeros A)) from hm)
  change π • v ∈ reserves g (out (π • x))
  dsimp only at hk
  rw [← hk]
  exact Set.smul_mem_smul_set hv

/-- Strengthening the heap precondition leaves the reservations fixed. -/
theorem carry_mono {R : Set (Heap A)} (h : P ⊆ R) :
    carry g τ r P K ⊆ carry g τ r R K := by
  rintro w ⟨p, u, ⟨v, hv, hs⟩, hu, hj⟩
  refine ⟨p, u, ⟨v, ?_, hs⟩, hu, hj⟩
  cases r
  · exact h hv
  obtain ⟨a, b, ha, hb, j⟩ := hv
  exact ⟨a, b, h ha, hb, j⟩

/-- The source meets the pinned action discipline on every branch. -/
theorem plan_source (plan : Plan g τ r K out c d) :
    Acts (TAct One (heapMachine A)) c ∧ ∃ u : Finset A, Supports (↑u : Set A) c := by
  induction plan with
  | ret out x =>
    exact ⟨Acts.ret _ _, supp x, fun π hπ => by rw [Tree.smul_ret, supp_supports x π hπ]⟩
  | block is js _ _ _ _ _ _ _ hs _ => exact sourceBlock_code g is js hs
  | bind hk _ _ _ _ ih ih' =>
    obtain ⟨act, _, hu⟩ := ih
    have hs := Tree.supports_bind hu hk
    rw [← Finset.coe_union] at hs
    exact ⟨act.bind (fun x => (ih' x).1), _, hs⟩
  | loop hb _ _ _ x ih =>
    exact ⟨Acts.dagger (fun z => (ih z).1) x, _, hb.dagger.apply x⟩

omit [Nominal A X] [Nominal A Y] in
/-- Loop exits and back edges carry their corresponding resources. -/
theorem carried_sum (Q : Set (X × Heap A)) (T : Set (Y × Heap A))
    (out : X → Finset L) (next : Y → Finset L) :
    carried g τ r (sumPost Q T) (Sum.elim out next) =
      sumPost (carried g τ r Q out) (carried g τ r T next) := by
  ext ⟨x | y, w⟩ <;> rfl

private theorem block_plan (is js : List L) (K H : Finset L) {b : Tree (heapSig A).R X}
    (ni : is.Nodup) (nj : js.Nodup) (di : Disjoint is.toFinset K) (dj : Disjoint js.toFinset H)
    (balance : is.toFinset ∪ K = js.toFinset ∪ H)
    (hs : Supports (↑s : Set A) b)
    (ha : r = false → Acts (fun a : (heapSig A).Act => a.kind ≠ .free) b)
    (hq : Supports (↑t : Set A) Q) (tr : (heapThreads A).Triple (sourceBlock g is js b) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (reservedBlock g τ is js b)
      (carry g τ r P K) (carried g τ r Q (fun _ => H)) := by
  obtain ⟨v, hv⟩ := (sourceBlock_code g is js hs).2
  let k := fun _ : Unit => sourceBlock g is js b
  have hk : FunSupports (↑v : Set A) k := fun π hf _ => hv π hf
  let R := {h | ((), h) ∈ needed k Q}
  have hr := supports_slice (supports_needed hk hq) ()
  have incl : P ⊆ R := fun h hh _ e => Set.mem_singleton_iff.mp e ▸ tr h hh
  have H' : (heapThreads A).Triple (sourceBlock g is js b) R Q := fun h hh => hh h rfl
  have hu : (raLockM A (Val A) El).Thread (Registered g) (reservedBlock g τ is js b)
      (carry g τ r R K) (carried g τ r Q (fun _ => H)) := by
    cases r
    · exact block_exact g τ is js K H ni nj di dj balance hs hr hq (ha rfl) H'
    · exact block_retired g τ is js K H ni nj di dj balance hs hr hq H'
  exact ⟨hu.acts, fun w hw => hu.triple w (carry_mono incl hw), hu.sup, hu.supQ⟩

/-- Transfer one whole semantic triple. No intermediate assertions,
loop invariants or support of the heap precondition are required. -/
theorem plan_thread (plan : Plan g τ r K out c d)
    (hr : FunSupports (↑s : Set A) (fun x => reserves g (out x))) (hq : Supports (↑t : Set A) Q)
    (tr : (heapThreads A).Triple c P Q) :
    (raLockM A (Val A) El).Thread (Registered g) d (carry g τ r P K) (carried g τ r Q out) := by
  induction plan generalizing P s t with
  | ret out x =>
    have h := supports_carried (τ := τ) (r := r) hr hq
    have inc : P ⊆ {h | (x, h) ∈ Q} := (source_ret_iff x hq).mp tr
    exact ⟨Acts.ret _ _, Triple.ret h (fun _ hw => carry_mono inc hw),
      ⟨supp x, fun π hp => by rw [Tree.smul_ret, supp_supports x π hp]⟩, ⟨_, h⟩⟩
  | block is js K H ni nj di dj eq hs ha => exact block_plan is js K H ni nj di dj eq hs ha hq tr
  | @bind X Y _ _ K mid out b b' k k' v u z hk hk' hm head tail ih ih' =>
    obtain ⟨acts, _, sup⟩ := plan_source head
    have step := (cut_iff (acts.bind (fun x => (plan_source (tail x)).1)) sup hk hq).mp tr
    have a := ih hm (supports_needed hk hq) step
    have f (x : X) := ih' x hr hq (show (heapThreads A).Triple (k x)
      {h | (x, h) ∈ needed k Q} Q from fun h hh => hh h rfl)
    have ht := supports_carried (τ := τ) (r := r) hr hq
    obtain ⟨l, hl⟩ := a.sup
    obtain ⟨_, hp⟩ := a.supQ
    refine ⟨a.acts.bind (fun x => (f x).acts),
      Triple.bind raLockM_equivariant hl hp ht a.triple (fun x => (f x).triple), ⟨l ∪ u, ?_⟩, ⟨_, ht⟩⟩
    rw [Finset.coe_union]
    exact Tree.supports_bind hl hk'
  | @loop X Y _ _ entry out b b' v u z hb hb' hm round x ih =>
    let I := needed (Tree.dagger b) Q
    have hi := supports_needed hb.dagger hq
    have hpost := supports_sumPost hq hi
    have hres : FunSupports (↑(s ∪ z) : Set A) (fun p => reserves g (Sum.elim out entry p)) := by
      rintro π hp (y | a)
      · exact hr π (fun i hz => hp i (Finset.mem_union_left _ hz)) y
      · exact hm π (fun i hz => hp i (Finset.mem_union_right _ hz)) a
    have step (a : X) : (heapThreads A).Triple (b a) {h | (a, h) ∈ I} (sumPost Q I) :=
      (feedback_iff (fun i => (plan_source (round i)).1) hb hq a).mp (fun h hh => hh h rfl)
    have seq (a : X) := ih a hres hpost (step a)
    rw [carried_sum] at seq
    have ht := supports_carried (τ := τ) (r := r) hr hq
    have ht' := supports_carried (τ := τ) (r := r) hm hi
    have run := Thread.dagger raLockM_equivariant hb' ht (supports_sumPost ht ht') seq x
    have incl : P ⊆ {h | (x, h) ∈ I} := fun h hh _ e => Set.mem_singleton_iff.mp e ▸ tr h hh
    exact ⟨run.acts, fun w hw => run.triple w (carry_mono incl hw), run.sup, run.supQ⟩

/-- A pure branch can choose a successor from a reply. Its held
locks must agree with those offered by its predecessor. -/
theorem plan_map {next : Y → Finset L} (plan : Plan g τ r K out c d)
    (f : X → Y) (hf : FunSupports (↑s : Set A) f)
    (hm : FunSupports (↑t : Set A) (fun x => reserves g (out x)))
    (edge : ∀ x, next (f x) = out x) :
    Plan g τ r K next (c.bind fun x => Tree.ret (f x)) (d.bind fun x => Tree.ret (f x)) := by
  refine Plan.bind (s := s) (t := s) ?_ ?_ hm plan ?_
  · intro π hπ x
    dsimp only
    rw [Tree.smul_ret, hf π hπ]
  · intro π hπ x
    dsimp only
    rw [Tree.smul_ret, hf π hπ]
  intro x
  rw [← edge]
  exact Plan.ret _ _

/-- From two local heap triples to a triple on the pinned named RA
scheduler. Neither heap precondition needs finite support. -/
theorem plan_parallel {B u v : Finset A} {ρ : A} {retire : Bool}
    {next : Y → Finset L} {b : Tree (sourceSig A).R Y} {e : Tree (raLockSig A (Val A) El).R Y}
    {R : Set (Heap A)} {T : Set (Y × Heap A)}
    (hB : ∀ i, supp (g.family i) ⊆ B) (he : ∀ i, determinesReply (g.family i) (g.index i))
    (p₁ : Plan g τ r K out c d) (p₂ : Plan g ρ retire H next b e)
    (h₁ : FunSupports (↑s : Set A) (fun x => reserves g (out x)))
    (h₂ : FunSupports (↑u : Set A) (fun y => reserves g (next y)))
    (hq₁ : Supports (↑t : Set A) Q) (hq₂ : Supports (↑v : Set A) T)
    (tr₁ : (heapThreads A).Triple c P Q) (tr₂ : (heapThreads A).Triple b R T) :
    (lockMachine g.locks).Triple (g.sched.inter d e)
      (star (up L (star (carry g τ r P K) (carry g ρ retire R H))) (LockInv g.locks))
      (starPost (upPost L (parPost A (carried g τ r Q out) (carried g ρ retire T next))) (LockInv g.locks)) := by
  exact parallel_registered g hB he (plan_thread p₁ h₁ hq₁ tr₁) (plan_thread p₂ h₂ hq₂ tr₂)

/-- Any fixed set of exit reservations meets the uniform support
premise. In particular no keys occur when the set is empty. -/
theorem fixed_reserves (g : Registry A L El) (H : Finset L) :
    FunSupports (↑(H.image g.key) : Set A) (fun _ : X => reserves g H) := by
  exact fun π hf _ => supports_reserves g H π hf

/-- Action discipline and code support do not depend on the
postcondition or even on support of the final reservation map. -/
theorem plan_target (plan : Plan g τ r K out c d) :
    Acts (Registered g) d ∧ ∃ u : Finset A, Supports (↑u : Set A) d := by
  induction plan with
  | ret _ x =>
    exact ⟨Acts.ret _ _, supp x, fun π hπ => by rw [Tree.smul_ret, supp_supports x π hπ]⟩
  | @block X _ is js K H b _ ni nj di dj eq hs ha =>
    let R := {h | ((), h) ∈ needed (fun _ => sourceBlock g is js b) Set.univ}
    have tr : (heapThreads A).Triple (sourceBlock g is js b) R Set.univ := fun h hh => hh h rfl
    have hq : Supports (↑(∅ : Finset A) : Set A) (Set.univ : Set (X × Heap A)) :=
      supports_set fun _ _ _ _ => Set.mem_univ _
    have h := block_plan (τ := τ) is js K H ni nj di dj eq hs ha hq tr
    exact ⟨h.acts, h.sup⟩
  | bind _ hk _ _ _ ih ih' =>
    obtain ⟨act, _, hu⟩ := ih
    have hs := Tree.supports_bind hu hk
    rw [← Finset.coe_union] at hs
    exact ⟨act.bind (fun x => (ih' x).1), _, hs⟩
  | loop _ hb _ _ x ih =>
    exact ⟨Acts.dagger (fun z => (ih z).1) x, _, hb.dagger.apply x⟩

end SSA.RALockTranslation.Proofs
