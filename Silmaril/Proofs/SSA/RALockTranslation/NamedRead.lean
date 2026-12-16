module

public import Silmaril.SSA.RALockTranslation.GlobalAlias.Thms

/-! Readable messages in a full reserved critical section of
Neel Krishnaswami's named RA machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {g : Registry A L El} {i : L}
  {l τ x : A} {H : Hist A (Val A)} {U T V : View A} {t : ℕ}
  {v : Val A} {F : Finset L} {B : Finset A}
  {w z : WStore A (Val A)} {y : WStore A (Val A) × Free L}

omit [Infinite A] in
private theorem keep_history (hx : w.val.val x = some (.hist H)) :
    w.val.put x (some (.hist H)) = w.val := by
  apply Store.ext_val
  funext y
  by_cases h : y = x
  · rw [h, Store.put_val_self, hx]
  rw [Store.put_val_ne _ _ h]

omit [Infinite A] in
private theorem final_views (w : Store A (Val A)) (τ l : A) (U T V : View A) :
    ((w.put τ (some (.view (U ⊔ T)))).put τ (some (.view (U ⊔ T ⊔ V)))).put l
      (some (.view (T ⊔ (U ⊔ T ⊔ V)))) =
    (w.put τ (some (.view (U ⊔ T ⊔ V)))).put l (some (.view (U ⊔ T ⊔ V))) := by
  have eq : T ⊔ (U ⊔ T ⊔ V) = U ⊔ T ⊔ V := by
    apply View.ext_ts
    funext y
    simp only [View.sup_ts]
    exact max_eq_right ((le_max_right _ _).trans (le_max_left _ _))
  rw [eq]
  apply Store.ext_val
  funext y
  by_cases h : y = τ <;> simp [Store.put_val, h]

private theorem read_choices (hu : w.val.val τ = some (.view U)) (hx : w.val.val x = some (.hist H))
    (st : (raW A (Val A)).Step (Tree.op ⟨.read, (τ, x)⟩) w B (Tree.ret v) z) :
    B = ∅ ∧ ∃ t V, U.ts x ≤ t ∧ H.msg t = some (v, V) ∧ z.val = w.val.put τ (some (.view (U ⊔ V))) := by
  obtain ⟨O, _, ho, hm, hb, _, _, eq⟩ := (Step.of_sub st).node_inv
  obtain rfl := Tree.ret_inj eq
  rw [RA.step_read] at ho
  obtain ⟨he, _, _, _, _, _, hU, hH, ⟨_, _, t, V, rfl, rfl, le, hit, rfl, rfl⟩, hz⟩ :=
    relStep_mem ho hm hb
  cases hU.symm.trans hu
  cases hH.symm.trans hx
  have eq := keep_history hx
  exact ⟨he, t, V, le, hit, by rw [hz, eq]⟩

private theorem choose_read (hu : w.val.val τ = some (.view U)) (hx : w.val.val x = some (.hist H))
    (le : U.ts x ≤ t) (hit : H.msg t = some (v, V)) :
    ∃ z, z.val = w.val.put τ (some (.view (U ⊔ V))) ∧
      (raW A (Val A)).Step (Tree.op ⟨.read, (τ, x)⟩) w ∅ (Tree.ret v) z := by
  have ne : τ ≠ x := fun h => by rw [h, hx] at hu; cases hu
  have eq := keep_history hx
  let z := w.val.put τ (some (.view (U ⊔ V)))
  have ho : Out τ x (readF x) w.val v z :=
    ⟨ne, _, _, _, _, hu, hx, ⟨U, H, t, V, rfl, rfl, le, hit, rfl, rfl⟩, by rw [eq]⟩
  have st : (raMachine A (Val A)).Step (Tree.op ⟨.read, (τ, x)⟩) w.val ∅ (Tree.ret v) z :=
    step_op_iff.mpr ⟨_, v, (RA.step_read _ _ _).trans (relStep_some ⟨v, z, ho⟩),
      ⟨v, z, ho, rfl⟩, Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩
  exact Step.sub ra_keeps st

/-- An uninterrupted named critical read selects one message
visible after acquisition. Both keys see its published view
after release. The free bits and all histories are unchanged. -/
theorem named_read_store (ne : τ ≠ g.key i) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (hx : w.val.val x = some (.hist H))
    (ex : (lockMachine g.locks).Exits (reservedBlock g τ [i] [i] (headRead x)) (w, Free.some F) B v y) :
    i ∈ F ∧ y.2 = Free.some F ∧ ∃ t V, (U ⊔ T).ts x ≤ t ∧ H.msg t = some (v, V) ∧
      y.1.val = (w.val.put τ (some (.view (U ⊔ T ⊔ V)))).put (g.key i) (some (.view (U ⊔ T ⊔ V))) := by
  change (lockMachine g.locks).Exits
    ((borrow (g.family i) (g.key i) τ).bind fun _ => (body El τ (headRead x)).bind
      fun b => (returnLock (g.family i) (g.key i) τ).bind fun _ => Tree.ret b) _ _ _ _ at ex
  rw [headRead_body] at ex
  unfold borrow transfer at ex
  erw [Tree.bind_assoc] at ex
  obtain ⟨_, _, _, _, take, rest, _⟩ := named_op_first ex
  obtain ⟨hi, _, rfl, _⟩ := (take_step g i _ _).mp take
  erw [Tree.bind_assoc] at rest
  obtain ⟨n, ⟨p, _⟩, _, _, fork, rest, _⟩ := named_op_first rest
  obtain ⟨_, ⟨q, _⟩, _, _, sync, rest, _⟩ := named_op_first rest
  obtain ⟨rfl, hf⟩ := (memory_step g _ _ _).mp fork
  obtain ⟨rfl, hs⟩ := (memory_step g _ _ _).mp sync
  obtain ⟨_, _, _, _, _, _, hc⟩ := copyJoin_steps hf hs
  have he := (copyJoin_store ht hu hc).2
  have xτ : x ≠ τ := by intro e; rw [e, hu] at hx; cases hx
  have hqx : q.val.val x = some (.hist H) := by rw [he, Store.put_val_ne _ _ xτ, hx]
  have hqu : q.val.val τ = some (.view (U ⊔ T)) := by rw [he, Store.put_val_self]
  obtain ⟨r, ⟨s, _⟩, _, _, rd, rest, _⟩ := named_op_first rest
  obtain ⟨rfl, read⟩ := (memory_step g _ _ _).mp rd
  obtain ⟨_, t, V, le, msg, ht'⟩ := read_choices hqu hqx read
  unfold returnLock transfer at rest
  erw [Tree.bind_assoc, Tree.bind_assoc] at rest
  obtain ⟨m, ⟨_, _⟩, _, _, fork, rest, _⟩ := named_op_first rest
  obtain ⟨_, ⟨z, _⟩, _, _, sync, rest, _⟩ := named_op_first rest
  obtain ⟨rfl, hf⟩ := (memory_step g _ _ _).mp fork
  obtain ⟨rfl, hs⟩ := (memory_step g _ _ _).mp sync
  obtain ⟨_, _, _, _, _, _, hc⟩ := copyJoin_steps hf hs
  obtain ⟨_, _, _, _, give, rest, _⟩ := named_op_first rest
  obtain ⟨_, rfl, _⟩ := (give_step g i _ _).mp give
  obtain ⟨_, rfl, rfl⟩ := (exits_ret_iff _).mp rest
  have hv : s.val.val τ = some (.view (U ⊔ T ⊔ V)) := by rw [ht', Store.put_val_self]
  have hl : s.val.val (g.key i) = some (.view T) := by
    rw [ht', Store.put_val_ne _ _ ne.symm, he, Store.put_val_ne _ _ ne.symm, ht]
  refine ⟨hi, congrArg Free.some (Finset.insert_erase hi), t, V, le, msg, ?_⟩
  have eq := (copyJoin_store hv hl hc).2
  change z.val = _
  rw [eq, ht', he, final_views]

/-- Every readable message after merging the two views has an
actual complete acquisition, read and release. -/
theorem named_read_message (ne : τ ≠ g.key i) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (hx : w.val.val x = some (.hist H))
    (hi : i ∈ F) (le : (U ⊔ T).ts x ≤ t) (hit : H.msg t = some (v, V)) (D : Finset A) :
    ∃ n m z, n ≠ m ∧ Disjoint {n, m} D ∧
      z.val = (w.val.put τ (some (.view (U ⊔ T ⊔ V)))).put (g.key i) (some (.view (U ⊔ T ⊔ V))) ∧
      (lockMachine g.locks).Exits (reservedBlock g τ [i] [i] (headRead x))
        (w, Free.some F) {n, m} v (z, Free.some F) := by
  let close := fun b : Val A => (returnLock (g.family i) (g.key i) τ).bind fun _ => Tree.ret b
  let tail := fun _ : Unit => (body El τ (headRead x)).bind close
  have plan := Plan.block (g := g) (τ := τ) (retire := true) [] [i] {i} ∅
    (by simp) (by simp) (by simp) (by simp) (by simp) (supports_headRead x) (by simp)
  obtain ⟨K, code⟩ := (plan_target plan).2
  have hs : FunSupports (↑K : Set A) tail := fun π hp _ => code π hp
  obtain ⟨L', hL⟩ := (returnLock_thread g i τ {i} (by simp) (supports_emp (𝔸 := A) (W := Heap A))).sup
  have hclose : FunSupports (↑L' : Set A) close := by
    intro π hp b
    unfold close
    erw [Tree.smul_bind, hL π hp, Tree.smul_ret]
  obtain ⟨n, ⟨q, _⟩, hn, take⟩ := borrow_exists hi ht hu (D ∪ K)
  obtain ⟨_, rfl, _, _, _, _, _, _, copy⟩ := borrow_exit take
  have he := (copyJoin_store ht hu copy).2
  have xτ : x ≠ τ := by intro e; rw [e, hu] at hx; cases hx
  have hqx : q.val.val x = some (.hist H) := by rw [he, Store.put_val_ne _ _ xτ, hx]
  have hqu : q.val.val τ = some (.view (U ⊔ T)) := by rw [he, Store.put_val_self]
  obtain ⟨p, eq, rd⟩ := choose_read hqu hqx le hit
  have hstep := (memory_step g (F := F.erase i) ⟨.read, (τ, x)⟩ v (p, Free.some (F.erase i))).mpr ⟨rfl, rd⟩
  have read : (lockMachine g.locks).Exits (body El τ (headRead x)) (q, Free.some (F.erase i)) ∅ v
      (p, Free.some (F.erase i)) := by
    rw [headRead_body]
    exact Exits.step_empty hstep (.ret _ _)
  have hp : p.val.val τ = some (.view (U ⊔ T ⊔ V)) := by rw [eq, Store.put_val_self]
  have hl : p.val.val (g.key i) = some (.view T) := by
    rw [eq, Store.put_val_ne _ _ ne.symm, he, Store.put_val_ne _ _ ne.symm, ht]
  obtain ⟨m, ⟨z, _⟩, hm, give⟩ := return_exists (F := F.erase i) hp hl (insert n D ∪ supp v)
  obtain ⟨_, rfl, _, _, _, _, _, _, back⟩ := return_exit give
  rw [Finset.insert_erase hi] at give
  have hv : FunSupports (↑(supp (𝔸 := A) v) : Set A)
      (fun _ : El (g.sort i) => Tree.ret (R := (raLockSig A (Val A) El).R) v) :=
    fun π hπ _ => by rw [Tree.smul_ret, supp_supports v π hπ]
  have e := Exits.bind hv give (hm.mono_right Finset.subset_union_right) (.ret v _)
  have mid := Exits.bind hclose read (Finset.disjoint_empty_left _) e
  have ex := Exits.bind hs take (hn.mono_right Finset.subset_union_right) mid
  simp only [Finset.empty_union, Finset.union_empty, Finset.singleton_union] at ex
  have avoid := hm.mono_right Finset.subset_union_left
  refine ⟨n, m, z, fun h => Finset.disjoint_left.mp avoid (Finset.mem_singleton.mpr h) (by simp),
    Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_singleton_left.mp (hn.mono_right Finset.subset_union_left),
      avoid.mono_right (Finset.subset_insert _ _)⟩, ?_, ex⟩
  rw [(copyJoin_store hp hl back).2, eq, he, final_views]

/-- Exact reply and final store test, up to the spelling of the
temporary binders. The only premise on the history is its presence. -/
theorem named_read_iff (ne : τ ≠ g.key i) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (hx : w.val.val x = some (.hist H)) (D : Finset A) :
    (∃ B, Disjoint B D ∧ (lockMachine g.locks).Exits (reservedBlock g τ [i] [i] (headRead x))
      (w, Free.some F) B v y) ↔
    i ∈ F ∧ y.2 = Free.some F ∧ ∃ t V, (U ⊔ T).ts x ≤ t ∧ H.msg t = some (v, V) ∧
      y.1.val = (w.val.put τ (some (.view (U ⊔ T ⊔ V)))).put (g.key i) (some (.view (U ⊔ T ⊔ V))) := by
  constructor
  · rintro ⟨_, _, ex⟩
    exact named_read_store ne hu ht hx ex
  rintro ⟨hi, hF, t, V, le, hit, eq⟩
  obtain ⟨n, m, z, _, hd, hz, ex⟩ := named_read_message ne hu ht hx hi le hit D
  have he : (z, Free.some F) = y := Prod.ext (Subtype.ext (hz.trans eq.symm)) hF.symm
  exact ⟨_, hd, he ▸ ex⟩

omit [Infinite A] in
/-- Well-formedness supplies an actual message at the merged
timestamp. The other slots need not all be occupied. -/
theorem merged_message (hu : w.val.val τ = some (.view U))
    (ht : w.val.val l = some (.view T)) (hx : w.val.val x = some (.hist H)) :
    H.msg ((U ⊔ T).ts x) ≠ none := by
  rw [View.sup_ts]
  rcases le_total (U.ts x) (T.ts x) with le | le
  · rw [max_eq_right le]
    exact w.property _ _ _ ht rfl x H hx
  rw [max_eq_left le]
  exact w.property _ _ _ hu rfl x H hx

/-- Given the view and history cells, the free bit precisely
characterizes possible uninterrupted completion. -/
theorem named_read_completes (ne : τ ≠ g.key i) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (hx : w.val.val x = some (.hist H)) (D : Finset A) :
    (∃ v B y, Disjoint B D ∧ (lockMachine g.locks).Exits (reservedBlock g τ [i] [i] (headRead x))
      (w, Free.some F) B v y) ↔ i ∈ F := by
  constructor
  · rintro ⟨_, _, _, _, ex⟩
    exact (named_read_store ne hu ht hx ex).1
  intro hi
  obtain ⟨⟨v, V⟩, hv⟩ := Option.ne_none_iff_exists'.mp (merged_message hu ht hx)
  obtain ⟨_, _, _, _, hd, _, ex⟩ := named_read_message ne hu ht hx hi le_rfl hv D
  exact ⟨v, _, _, hd, ex⟩

/-- An unsynchronized write can leave both the lock and reader
stale. Starting from the *same* successor of the write, either
payload is then realizable by a complete named critical read.
The raw writer bypasses the lock while its bit is free. -/
theorem stale_lock {ρ : A} (hn : τ ≠ ρ) (hx : τ ≠ x) (hr : ρ ≠ x) (m n : ℕ)
    {f : WStore A (Val A)} (frame : Join (SeparationComparison.History.initial τ ρ x m) f w)
    (key : f.val.val l = some (.view T)) (stale : T.ts x = 0) (D : Finset A) :
    let g := cellRegistry l x
    let M := lockMachine g.locks
    ∃ s, M.Step (memOp One ⟨.write, (τ, x, .num n)⟩) (w, Free.some {()}) ∅
        (Tree.ret ()) (s, Free.some {()}) ∧
      (∀ v : Val A, v = .num m ∨ v = .num n → ∃ B z, Disjoint B D ∧
        M.Exits (reservedBlock g ρ [()] [()] (headRead x)) (s, Free.some {()}) B v (z, Free.some {()})) := by
  let g := cellRegistry l x
  have hj : Join (initial {τ, ρ} (Heap.single x (.num m))) f.val w.val := frame
  have dis := (Store.join_iff.mp hj).1 l
  have absent := dis.resolve_right (by rw [key]; exact Option.some_ne_none _)
  have clear : l ≠ τ ∧ l ≠ ρ ∧ l ≠ x := by
    refine ⟨?_, ?_, ?_⟩
    · intro e
      simp [initial, e] at absent
    · intro e
      simp [initial, e] at absent
    intro e
    simp [initial, Heap.single_val, e, Ne.symm hx, Ne.symm hr] at absent
  obtain ⟨s, _, H, wr, raw, _, hρ, ⟨_, _, _, hist, _⟩, keep⟩ := writer_successor hn hx hr m n frame
  have hl := (keep l clear.1 clear.2.2).trans (Store.join_val (join_comm hj) key)
  refine ⟨s, (memory_step g _ _ _).mpr ⟨rfl, wr⟩, fun v hv => ?_⟩
  obtain ⟨_, rd⟩ := raw v hv
  obtain ⟨_, t, _, _, hit, _⟩ := read_choices hρ hist rd
  obtain ⟨_, _, _, _, avoid, _, ex⟩ := named_read_message
    (g := g) (i := ()) (F := {()}) clear.2.1.symm hρ hl hist (by simp) (by simp [stale]) hit D
  exact ⟨_, _, avoid, ex⟩

end SSA.RALockTranslation.Proofs
