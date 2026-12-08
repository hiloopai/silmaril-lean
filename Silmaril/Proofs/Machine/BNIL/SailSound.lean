module

public import Silmaril.Machine.BNIL.Sail
public import Silmaril.Proofs.Machine.BNIL.Core

public section

namespace Silmaril.Machine.BNIL.SailSound

open SailIR (SailState Locals SailFrame)

/-- The payload behind an unset initialization bit is unobservable. -/
@[expose] def VarsRel (vars : Array (Option UInt64)) (vals : Array UInt64) (inits : Array Bool) : Prop :=
  vals.size = vars.size ∧ inits.size = vars.size ∧
    ∀ (i : Nat), (if inits[i]? == some true then vals[i]? else none) = vars[i]?.join

/-- Addressable source bytes agree with the target's flat vector, including
    absence. Source map entries outside the layout are unobservable. -/
@[expose] def MemRel (layout : MemoryLayout) (m : Memory) (s : SailState) : Prop :=
  s.memory.size = layout.totalSize ∧ s.byteInit.size = layout.totalSize ∧
    ∀ a i, SailIR.memoryIndex layout a 1 = .ok i → s.byte? i = m[a]?

theorem evalExpr_sound {vars : Array (Option UInt64)} {vals : Array UInt64}
    {inits : Array Bool} (h : VarsRel vars vals inits) (e : Expr) :
    SailIR.evalExpr vals inits (Sail.compileExpr e) = BNIL.eval vars e := by
  induction e with
  | literal width value => rfl
  | var width slot =>
    simp only [Sail.compileExpr, SailIR.evalExpr, SailIR.readLocal, h.2.2 slot, BNIL.eval]
    cases hv : vars[slot]? with
    | none => rfl
    | some x => cases x <;> rfl
  | unary op arg ih => cases op; simp [Sail.compileExpr, SailIR.evalExpr, BNIL.eval, ih]
  | binary op lhs rhs ha hb =>
    cases op <;>
      simp [Sail.compileExpr, SailIR.evalExpr, BNIL.eval, SailIR.wordOp, SailIR.compare, evalBinary,
        SailIR.shift, BNIL.shift, ha, hb, show (Binary.ashr == Binary.ashr) = true from rfl,
        show (Binary.shl == Binary.ashr) = false from rfl,
        show (Binary.lshr == Binary.ashr) = false from rfl]
  | cast kind width arg ih =>
    cases kind <;> simp [Sail.compileExpr, SailIR.evalExpr, BNIL.eval, ih,
      show (Cast.sext == Cast.sext) = true from rfl,
      show (Cast.zext == Cast.sext) = false from rfl,
      show (Cast.trunc == Cast.sext) = false from rfl]
  | select cond yes no hc hy hn =>
    simp [Sail.compileExpr, SailIR.evalExpr, BNIL.eval, hc, hy, hn]

private def covered (r : MemRegion) (a w : Nat) : Prop :=
  r.base.toNat ≤ a ∧ a + w ≤ r.base.toNat + r.size

private def size (rs : List MemRegion) : Nat := (⟨rs⟩ : MemoryLayout).totalSize

private theorem size_cons (r : MemRegion) (rs : List MemRegion) :
    size (r :: rs) = r.size + size rs := Proofs.totalSize_cons r rs

private theorem index_exists (rs : List MemRegion) (a w off : Nat) :
    (∃ i, SailIR.regionIndex a w rs off = some i) ↔ ∃ r ∈ rs, covered r a w := by
  induction rs generalizing off with
  | nil => simp [SailIR.regionIndex]
  | cons r rs ih =>
    simp only [SailIR.regionIndex, Bool.and_eq_true, decide_eq_true_eq]
    split <;> simp_all [covered] <;> omega

private theorem index_spec {rs : List MemRegion} {a : UInt64} {w off i : Nat}
    (h : SailIR.regionIndex a.toNat w rs off = some i) :
    ∃ j, i = off + j ∧ Proofs.FlatIndex a w rs j := by
  induction rs generalizing off with
  | nil => simp [SailIR.regionIndex] at h
  | cons r rs ih =>
    simp only [SailIR.regionIndex, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hr
      exact ⟨a.toNat - r.base.toNat, by have := Option.some.inj h; omega,
        .here r rs (Proofs.contains_iff.mpr hr)⟩
    · obtain ⟨j, he, hj⟩ := ih h
      exact ⟨r.size + j, by omega, .later r hj⟩

private theorem index_bounds {rs : List MemRegion} {a : UInt64} {w off i : Nat}
    (h : SailIR.regionIndex a.toNat w rs off = some i) : off ≤ i ∧ i + w ≤ off + size rs := by
  obtain ⟨j, rfl, hj⟩ := index_spec h
  have hb : j + w ≤ size rs := Proofs.flatIndex_bounds hj
  omega

private theorem index_byte {rs : List MemRegion} (hd : rs.Pairwise Proofs.Disjoint)
    {a w off i j : Nat} (h : SailIR.regionIndex a w rs off = some i) (hj : j < w) :
    SailIR.regionIndex (a + j) 1 rs off = some (i + j) := by
  induction rs generalizing off with
  | nil => simp [SailIR.regionIndex] at h
  | cons r rs ih =>
    obtain ⟨hdis, htail⟩ := List.pairwise_cons.mp hd
    simp only [SailIR.regionIndex, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    split at h
    · rename_i hr
      have hb : covered r (a + j) 1 := by unfold covered; omega
      rw [ite_eq_left (show r.base.toNat ≤ a + j ∧ a + j + 1 ≤ r.base.toNat + r.size from hb)]
      congr 1
      have := Option.some.inj h
      omega
    · obtain ⟨s, hs, hv⟩ := (index_exists rs a w (off + r.size)).mp ⟨i, h⟩
      have hh : ¬ covered r (a + j) 1 := by
        have hds := hdis s hs
        unfold covered at hv ⊢
        unfold Proofs.Disjoint at hds
        rcases hds with hd | hd <;> omega
      rw [ite_eq_right (show ¬ (r.base.toNat ≤ a + j ∧ a + j + 1 ≤ r.base.toNat + r.size) from hh)]
      exact ih htail h

private theorem index_injective {rs : List MemRegion} {a b : UInt64} {off i : Nat}
    (ha : SailIR.regionIndex a.toNat 1 rs off = some i)
    (hb : SailIR.regionIndex b.toNat 1 rs off = some i) : a.toNat = b.toNat := by
  induction rs generalizing off with
  | nil => simp [SailIR.regionIndex] at ha
  | cons r rs ih =>
    simp only [SailIR.regionIndex, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    split at ha <;> split at hb
    · rename_i h₁ h₂
      have := Option.some.inj ha
      have := Option.some.inj hb
      omega
    · rename_i h₁ _
      have := Option.some.inj ha
      have := (index_bounds hb).1
      omega
    · rename_i _ h₂
      have := Option.some.inj hb
      have := (index_bounds ha).1
      omega
    · exact ih ha hb

private theorem checkAccess_index (l : MemoryLayout) (a : UInt64) (w : Nat) :
    (SailIR.memoryIndex l a w).map (fun _ => ()) = BNIL.checkAccess l a w := by
  have he : l.contains a w = true ↔ ∃ i, SailIR.regionIndex a.toNat w l.regions 0 = some i := by
    simp [MemoryLayout.contains, List.any_eq_true, Proofs.contains_iff, index_exists, covered]
  by_cases hw : 0 < w ∧ w ≤ 8
  · cases hi : SailIR.regionIndex a.toNat w l.regions 0 with
    | none =>
      have hc : l.contains a w = false := by
        cases h : l.contains a w <;> simp_all
      simp [SailIR.memoryIndex, BNIL.checkAccess, hw, hi, hc, Except.map, throw] <;> rfl
    | some i =>
      have hc := he.mpr ⟨i, hi⟩
      simp [SailIR.memoryIndex, BNIL.checkAccess, hw, hi, hc, Except.map] <;> rfl
  · simp [SailIR.memoryIndex, BNIL.checkAccess, hw, Except.map, throw] <;> rfl

private theorem memoryIndex_ok {l : MemoryLayout} {a : UInt64} {w i : Nat}
    (h : SailIR.memoryIndex l a w = .ok i) :
    0 < w ∧ w ≤ 8 ∧ SailIR.regionIndex a.toNat w l.regions 0 = some i := by
  simp only [SailIR.memoryIndex, Bool.and_eq_true, decide_eq_true_eq] at h
  split at h
  · rename_i hw
    split at h
    · rename_i j hj
      cases h
      exact ⟨hw.1, hw.2, hj⟩
    · contradiction
  · contradiction

theorem memoryIndex_flatIndex {l : MemoryLayout} {a : UInt64} {w i : Nat}
    (h : SailIR.memoryIndex l a w = .ok i) : Proofs.FlatIndex a w l.regions i := by
  obtain ⟨j, hj, hf⟩ := index_spec (memoryIndex_ok h).2.2
  simpa [hj] using hf

theorem flat_index_bounds {l : MemoryLayout} {a : UInt64} {w i : Nat}
    (h : SailIR.memoryIndex l a w = .ok i) : i + w ≤ l.totalSize := by
  simpa [size] using (index_bounds (memoryIndex_ok h).2.2).2

theorem flat_index_injective {l : MemoryLayout} {a b : UInt64} {i : Nat}
    (ha : SailIR.memoryIndex l a 1 = .ok i) (hb : SailIR.memoryIndex l b 1 = .ok i) : a = b :=
  UInt64.toNat_inj.mp (index_injective (memoryIndex_ok ha).2.2 (memoryIndex_ok hb).2.2)

theorem flat_byte_index {l : MemoryLayout} {a : UInt64} {w i j : Nat}
    (hl : l.valid = true) (hi : SailIR.memoryIndex l a w = .ok i) (hj : j < w) :
    SailIR.memoryIndex l (a + j.toUInt64) 1 = .ok (i + j) := by
  have hc : l.contains a w = true := by
    have := checkAccess_index l a w
    rw [hi] at this
    cases he : l.contains a w <;> simp_all [BNIL.checkAccess, Except.map, throw]
  have haddr := Proofs.offset_toNat (a := a) (n := j) (by
    have := Proofs.access_no_wrap hl hc
    omega)
  simp [SailIR.memoryIndex, haddr, index_byte (Proofs.valid_disjoint hl) (memoryIndex_ok hi).2.2 hj]

@[expose] def ResultRel {α β : Type} (rel : α → β → Prop) :
    Except String α → Except String β → Prop
  | .ok a, .ok b => rel a b
  | .error e₁, .error e₂ => e₁ = e₂
  | _, _ => False

private def StepRel {α β : Type} (rel : α → β → Prop) : ForInStep α → ForInStep β → Prop
  | .yield a, .yield b | .done a, .done b => rel a b
  | _, _ => False

private theorem ok_bind {α β : Type} (a : α) (f : α → Except String β) :
    Except.ok a >>= f = f a := rfl

private theorem bind_rel {α β γ δ : Type} {r : α → β → Prop} {t : γ → δ → Prop}
    {x : Except String α} {y : Except String β} {f : α → Except String γ} {g : β → Except String δ}
    (h : ResultRel r x y) (next : ∀ a b, r a b → ResultRel t (f a) (g b)) :
    ResultRel t (x >>= f) (y >>= g) := by
  cases x <;> cases y <;> first | exact h | exact next _ _ h | exact False.elim h

private theorem loop_rel {ι α β : Type} {r : α → β → Prop}
    {f : ι → α → Except String (ForInStep α)} {g : ι → β → Except String (ForInStep β)}
    (xs : List ι) (a : α) (b : β) (h : r a b)
    (step : ∀ i ∈ xs, ∀ a b, r a b → ResultRel (StepRel r) (f i a) (g i b)) :
    ResultRel r (forIn xs a f) (forIn xs b g) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons i xs ih =>
    simp only [List.forIn_cons]
    apply bind_rel (step i (by simp) a b h)
    intro u v huv
    cases u <;> cases v <;> first
    | exact huv
    | exact False.elim huv
    | exact ih _ _ huv (fun j hj => step j (by simp [hj]))

private theorem range_loop {α : Type} (n : Nat) (x : α)
    (f : Nat → α → Except String (ForInStep α)) :
    forIn ([:n] : Std.Legacy.Range) x f = forIn (List.range n) x f := by
  simp [List.range_eq_range']

private theorem range_yield_foldl {α : Type} (is : List Nat) (x : α) (f : α → Nat → α) :
    forIn is x (fun i x => (pure (.yield (f x i)) : Except String (ForInStep α))) =
      .ok (is.foldl f x) := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih => rw [List.forIn_cons]; exact ih (f x i)

private theorem result_eq {α : Type} {a b : Except String α} (h : ResultRel Eq a b) : a = b := by
  cases a <;> cases b <;> first
  | exact congrArg Except.ok h
  | exact congrArg Except.error h
  | exact False.elim h

theorem rawLoad_sound {layout : MemoryLayout} {m : Memory} {s : SailState}
    {addr : UInt64} {w i : Nat} (hl : layout.valid = true) (h : MemRel layout m s)
    (hi : SailIR.memoryIndex layout addr w = .ok i) (endian : Endian) :
    SailIR.rawLoad s i addr w endian = loadBytes m addr w endian := by
  unfold SailIR.rawLoad loadBytes
  simp only [range_loop]
  apply result_eq
  apply bind_rel ?_ (fun _ _ he => he)
  apply loop_rel _ _ _ rfl
  intro j hj x y hxy
  subst y
  rw [h.2.2 _ _ (flat_byte_index hl hi (List.mem_range.mp hj))]
  cases m[addr + j.toUInt64]? <;> rfl

private theorem writeByte_sound {l : MemoryLayout} {m : Memory} {s : SailState}
    {a : UInt64} {i : Nat} (h : MemRel l m s) (hi : SailIR.memoryIndex l a 1 = .ok i)
    (byte : UInt8) : MemRel l (m.insert a byte) (s.writeByte i byte) := by
  have hb := flat_index_bounds hi
  refine ⟨by simp [SailIR.SailState.writeByte, h.1], by simp [SailIR.SailState.writeByte, h.2.1], ?_⟩
  intro b j hj
  by_cases e : i = j
  · subst j
    have eq := flat_index_injective hi hj
    subst b
    simp [SailIR.SailState.writeByte, SailIR.SailState.byte?, h.1, h.2.1,
      show i < l.totalSize by omega]
  · have hab : a ≠ b := by
      intro he
      subst b
      exact e (Except.ok.inj (hi.symm.trans hj))
    simpa [SailIR.SailState.writeByte, SailIR.SailState.byte?, e, Std.HashMap.getElem?_insert,
      beq_eq_false_iff_ne.mpr hab] using h.2.2 b j hj

private theorem store_loop {l : MemoryLayout} {a : UInt64} {w i : Nat}
    (hl : l.valid = true) (hi : SailIR.memoryIndex l a w = .ok i) (endian : Endian) (word : UInt64)
    (is : List Nat) (hbound : ∀ j ∈ is, j < w) (m : Memory) (s : SailState) (h : MemRel l m s) :
    MemRel l (is.foldl (fun memory j => memory.insert (a + j.toUInt64) (byteAt endian w j word)) m)
      (is.foldl (fun state j => state.writeByte (i + j) (byteAt endian w j word)) s) := by
  induction is generalizing m s with
  | nil => exact h
  | cons j is ih =>
    simp only [List.foldl_cons]
    exact ih (fun k hk => hbound k (by simp [hk])) _ _
      (writeByte_sound h (flat_byte_index hl hi (hbound j (by simp))) _)

@[expose] def StateRel (l : MemoryLayout) (a : State) (b : SailState) : Prop :=
  MemRel l a.memory b ∧ b.trace = a.trace

theorem empty_state_sound (l : MemoryLayout) : StateRel l {} (SailState.empty l) := by
  refine ⟨⟨by simp [SailIR.SailState.empty], by simp [SailIR.SailState.empty], ?_⟩, rfl⟩
  intro a i hi
  have hb : i < l.totalSize := flat_index_bounds hi
  simp [SailIR.SailState.byte?, SailIR.SailState.empty, hb]

theorem memLoad_sound {l : MemoryLayout} {a : UInt64} {tag : UInt64} {w : Nat} {d : Endian}
    {src : State} {dst : SailState} (hl : l.valid = true)
    (hm : MemRel l src.memory dst) (ht : dst.trace = src.trace) :
    ResultRel (fun (x : UInt64 × State) (y : UInt64 × SailState) =>
      x.1 = y.1 ∧ StateRel l x.2 y.2)
      (do checkAccess l a w
          let value ← loadBytes src.memory a w d
          pure (value, { src with trace := src.trace.push ⟨tag, .load, a, w, value⟩ }))
      (SailIR.memLoad l tag dst a w d) := by
  unfold SailIR.memLoad
  rw [← checkAccess_index l a w]
  cases hi : SailIR.memoryIndex l a w with
  | error err => rfl
  | ok i =>
    simp only [Except.map, ok_bind]
    rw [rawLoad_sound hl hm hi]
    cases loadBytes src.memory a w d with
    | error err => rfl
    | ok value => exact ⟨rfl, hm, by rw [ht]⟩

theorem memStore_sound {l : MemoryLayout} {a : UInt64} {tag : UInt64} {w : Nat} {d : Endian}
    {src : State} {dst : SailState} (hl : l.valid = true)
    (hm : MemRel l src.memory dst) (ht : dst.trace = src.trace) (word : UInt64) :
    ResultRel (StateRel l)
      (do checkAccess l a w
          pure ⟨storeBytes src.memory a w d word, src.trace.push ⟨tag, .store, a, w, word⟩⟩)
      (SailIR.memStore l tag dst a w d word) := by
  unfold SailIR.memStore SailIR.memStoreAt
  rw [← checkAccess_index l a w]
  cases hi : SailIR.memoryIndex l a w with
  | error err => rfl
  | ok i =>
    simp only [Except.map, ok_bind, range_loop, range_yield_foldl]
    have hs := store_loop hl hi d word (List.range w) (fun _ => List.mem_range.mp) _ _ hm
    refine ⟨hs, ?_⟩
    suffices ∀ (is : List Nat) (state : SailState),
      (is.foldl (fun s j => s.writeByte (i + j) (byteAt d w j word)) state).trace = state.trace by
      rw [this, ht]
    intro is
    induction is with
    | nil => intros; rfl
    | cons j js ih => intro state; exact ih (state.writeByte (i + j) (byteAt d w j word))

private theorem vars_empty (n : Nat) :
    VarsRel (Array.replicate n none) (Locals.empty n).vals (Locals.empty n).inits := by
  refine ⟨by simp [SailIR.Locals.empty], by simp [SailIR.Locals.empty], ?_⟩
  intro i
  by_cases hi : i < n <;> simp [SailIR.Locals.empty, hi, Option.join]

private theorem vars_write {vars : Array (Option UInt64)} {dst : Locals}
    (h : VarsRel vars dst.vals dst.inits) (slot : Nat) (v : UInt64) (b : Bool) :
    VarsRel (vars.set! slot (if b then some v else none)) (dst.write slot v b).vals
      (dst.write slot v b).inits := by
  refine ⟨by simp [SailIR.Locals.write, h.1], by simp [SailIR.Locals.write, h.2.1], ?_⟩
  intro j
  by_cases same : slot = j
  · subst j
    by_cases bound : slot < vars.size <;> cases b <;>
      simp [SailIR.Locals.write, h.1, h.2.1, bound, Option.join]
  · simpa [SailIR.Locals.write, same] using h.2.2 j

private theorem vars_read_pair {vars : Array (Option UInt64)} {loc : Locals}
    (h : VarsRel vars loc.vals loc.inits) (src : Nat) :
    (if loc.inits[src]! then some loc.vals[src]! else none) = vars[src]! := by
  have hr := h.2.2 src
  by_cases hb : src < vars.size
  · have hv : src < loc.vals.size := by rw [h.1]; exact hb
    have hi : src < loc.inits.size := by rw [h.2.1]; exact hb
    rw [Array.getElem?_eq_some_getElem! _ _ hv, Array.getElem?_eq_some_getElem! _ _ hi,
      Array.getElem?_eq_some_getElem! _ _ hb] at hr
    simpa [Option.join] using hr
  · have hi : ¬ src < loc.inits.size := by rwa [h.2.1]
    simp [getElem!_def, Array.getElem?_eq_none (Nat.le_of_not_gt hi), Array.getElem?_eq_none (Nat.le_of_not_gt hb)]
    rfl

@[expose] def prevInt (prev : Option Nat) : Int := prev.elim (-1) Int.ofNat

private theorem phi_find (xs : List (Nat × Nat)) (pred : Nat) :
    (xs.map fun (k, slot) => ((k : Int), slot)).find? (·.1 == Int.ofNat pred) =
      (xs.find? (·.1 == pred)).map (fun (k, slot) => ((k : Int), slot)) := by
  rw [List.find?_map]
  congr 2
  funext pair
  obtain ⟨key, _⟩ := pair
  by_cases h : key = pred
  · subst pred; simp
  · have hn : (key : Int) ≠ (pred : Int) := by omega
    simp [beq_eq_false_iff_ne.mpr hn, beq_eq_false_iff_ne.mpr h]

/-- All incoming values come from the original arrays, even when destinations
    overlap earlier sources or an incoming slot is uninitialized. -/
theorem execPhi_sound {frame : Frame} {block : Block} {loc : Locals}
    (h : VarsRel frame.vars loc.vals loc.inits) :
    ResultRel (fun vars target => VarsRel vars target.vals target.inits)
      (phiValues frame block) (SailIR.execPhi loc (prevInt frame.prev) (block.phis.map Sail.compilePhi)) := by
  have main : ∀ (phis : List Phi) (vars : Array (Option UInt64)) (dst : Locals),
      VarsRel vars dst.vals dst.inits →
      ResultRel (fun vars target => VarsRel vars target.vals target.inits)
        (forIn phis vars (fun phi acc => do
          let some pred := frame.prev | throw "entry phi"
          let some (_, src) := phi.incoming.find? (·.1 == pred) | throw "missing phi edge"
          pure (.yield (acc.set! phi.dst frame.vars[src]!))))
        (do
          let copies ← (phis.map Sail.compilePhi).mapM (SailIR.readPhi loc (prevInt frame.prev))
          pure (copies.foldl (fun slots (dst, value, init) => slots.write dst value init) dst)) := by
    intro phis
    induction phis with
    | nil => intro vars dst rel; exact rel
    | cons phi phis ih =>
      intro vars dst rel
      rw [List.forIn_cons]
      simp only [List.map_cons, List.mapM_cons]
      cases hp : frame.prev with
      | none => rfl
      | some pred =>
        have hn : (Int.ofNat pred == -1) = false := by simp
        simp only [SailIR.readPhi, Sail.compilePhi, prevInt, Option.elim_some, hn,
          Bool.false_eq_true, ↓reduceIte, phi_find]
        cases he : phi.incoming.find? (·.1 == pred) with
        | none => rfl
        | some edge =>
          obtain ⟨key, src⟩ := edge
          have next := vars_write rel phi.dst loc.vals[src]! loc.inits[src]!
          rw [vars_read_pair h src] at next
          specialize ih _ _ next
          rw [hp] at ih
          simp only [prevInt, Option.elim_some] at ih
          simp only [Option.map_some, pure_bind]
          cases hh : (phis.map Sail.compilePhi).mapM (SailIR.readPhi loc (Int.ofNat pred)) <;>
            rw [hh] at ih <;> exact ih
  unfold phiValues SailIR.execPhi
  have hloop := main block.phis frame.vars loc h
  simp only [bind_pure]
  exact hloop

private inductive FrameRel : Frame → SailFrame → Prop where
  | mk (f : Frame) (loc : Locals) (h : VarsRel f.vars loc.vals loc.inits) :
    FrameRel f ⟨Sail.compileFn f.func, f.pc, prevInt f.prev, f.index, loc⟩

private inductive StackRel : List (Frame × Nat) → List (SailFrame × Nat) → Prop where
  | nil : StackRel [] []
  | cons {f g slot src dst} (frame : FrameRel f g) (rest : StackRel src dst) :
    StackRel ((f, slot) :: src) ((g, slot) :: dst)

private theorem init_params (xs : List (Nat × UInt64)) (vars : Array (Option UInt64)) (loc : Locals)
    (h : VarsRel vars loc.vals loc.inits) :
    VarsRel (xs.foldl (fun a (i, x) => a.set! i (some x)) vars)
      (xs.foldl (fun a (i, x) => a.write i x true) loc).vals
      (xs.foldl (fun a (i, x) => a.write i x true) loc).inits := by
  induction xs generalizing vars loc with
  | nil => exact h
  | cons x xs ih => exact ih _ _ (vars_write h x.1 x.2 true)

private theorem entry_sound (p : Program) (id : Nat) (args : List UInt64) :
    ResultRel FrameRel (BNIL.entry p id args) (SailIR.entry (Sail.compile p) id args) := by
  unfold BNIL.entry SailIR.entry
  simp only [Sail.compile, Array.getElem?_map]
  cases p.functions[id]? with
  | none => rfl
  | some fn =>
    simp only [Option.map_some, Sail.compileFn, Array.getElem?_map]
    cases fn.blocks[0]? with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      by_cases h : fn.params.length = args.length
      · simp only [h, beq_self_eq_true, ↓reduceIte]
        exact FrameRel.mk _ _ (init_params _ _ _ (vars_empty _))
      · have h' : (fn.params.length == args.length) = false := beq_eq_false_iff_ne.mpr h
        simp only [h', Bool.false_eq_true, ↓reduceIte]
        rfl

private theorem find_block (f : Function) (pc : Nat) :
    (Sail.compileFn f).blocks.find? (fun b => (b.label : Int) == (pc : Int)) =
      (f.blocks.find? (·.label == pc)).map Sail.compileBlock := by
  rw [Sail.compileFn, Array.find?_map]
  congr 2
  funext b
  change ((b.label : Int) == (pc : Int)) = (b.label == pc)
  by_cases he : b.label = pc
  · simp [he]
  · have hn : (b.label : Int) ≠ (pc : Int) := by omega
    simp [beq_eq_false_iff_ne.mpr hn, beq_eq_false_iff_ne.mpr he]

private theorem args_sound {vars : Array (Option UInt64)} {loc : Locals}
    (h : VarsRel vars loc.vals loc.inits) (args : List Expr) :
    (args.map Sail.compileExpr).mapM (SailIR.evalExpr loc.vals loc.inits) = args.mapM (BNIL.eval vars) := by
  rw [List.mapM_map]
  congr 1
  funext e
  exact evalExpr_sound h e

@[expose] def ReturnRel (l : MemoryLayout) (a : UInt64 × State) (b : UInt64 × SailState) : Prop :=
  a.1 = b.1 ∧ StateRel l a.2 b.2

private def OptionRel {α β : Type} (r : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => r a b
  | _, _ => False

private abbrev Source := Option (UInt64 × State) × Frame × List (Frame × Nat) × State
private abbrev Target := Option (UInt64 × SailState) × SailFrame × List (SailFrame × Nat) × SailState

private def ConfigRel (l : MemoryLayout) (a : Source) (b : Target) : Prop :=
  OptionRel (ReturnRel l) a.1 b.1 ∧ FrameRel a.2.1 b.2.1 ∧
    StackRel a.2.2.1 b.2.2.1 ∧ StateRel l a.2.2.2 b.2.2.2

set_option maxHeartbeats 1000000 in
/-- The target evaluator agrees with the source on successful results and the
    first reported failure, with the same instruction budget. -/
theorem sail_run_equiv {p : Program} {l : MemoryLayout} {tag : UInt64} {id : Nat}
    {args : List UInt64} {src : State} {dst : SailState} {fuel : Nat}
    (hl : l.valid = true) (hs : StateRel l src dst) :
    ResultRel (ReturnRel l) (BNIL.run p l tag id args src fuel)
      (SailIR.exec (Sail.compile p) l tag id args dst fuel) := by
  unfold BNIL.run SailIR.exec
  simp only [hl, ↓reduceIte, range_loop]
  apply bind_rel (entry_sound p id args)
  intro f g hf
  refine bind_rel (r := ConfigRel l) ?_ ?_
  · apply loop_rel _ _ _ (show ConfigRel l (none, f, [], src) (none, g, [], dst) from
      ⟨trivial, hf, .nil, hs⟩)
    intro step _ a b hab
    obtain ⟨ret, frame, stack, state⟩ := a
    obtain ⟨ret', frame', stack', state'⟩ := b
    obtain ⟨hret, hframe, hstack, hstate⟩ := hab
    cases hframe with
    | mk loc hv =>
      simp only [find_block]
      cases hb : frame.func.blocks.find? (·.label == frame.pc) with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Sail.compileBlock]
        split <;> first
        | (apply bind_rel (execPhi_sound (block := b) hv); intro v t hvt)
        | (generalize hvar : frame.vars = v at hv ⊢; generalize loc = t at hv ⊢; have hvt := hv)
        all_goals
          simp only [List.getElem?_map]
          cases hstmt : b.body[frame.index]? with
          | some stmt =>
            cases stmt <;> simp only [Option.map_some, Sail.compileStmt]
            case assign slot e =>
              rw [evalExpr_sound hvt]
              cases BNIL.eval v e with
              | error err => rfl
              | ok x => exact ⟨trivial, .mk _ _ (vars_write hvt slot x true), hstack, hstate⟩
            case load slot w d e =>
              rw [evalExpr_sound hvt]
              cases BNIL.eval v e with
              | error err => rfl
              | ok a =>
                have hload := memLoad_sound (a := a) (tag := tag) (w := w) (d := d) hl hstate.1 hstate.2
                let finish (x : UInt64 × State) : Except String (ForInStep Source) :=
                  pure (.yield (none, ⟨frame.func, frame.pc, frame.prev,
                    frame.index + 1, v.set! slot (some x.1)⟩, stack, x.2))
                let finish' (y : UInt64 × SailState) : Except String (ForInStep Target) :=
                  pure (.yield (none, ⟨Sail.compileFn frame.func, frame.pc, prevInt frame.prev,
                    frame.index + 1, t.write slot y.1 true⟩, stack', y.2))
                have next := bind_rel (t := StepRel (ConfigRel l)) (f := finish) (g := finish') hload
                  (fun x y ⟨he, hr⟩ =>
                    ⟨trivial, by rw [he]; exact .mk _ _ (vars_write hvt slot y.1 true), hstack, hr⟩)
                simpa [finish, finish', ok_bind, bind_assoc] using next
            case store w d a e =>
              simp only [SailIR.evalExpr, evalExpr_sound hvt]
              cases BNIL.eval v a with
              | error err => rfl
              | ok addr =>
                simp only [ok_bind]
                rw [← checkAccess_index l addr w]
                cases hi : SailIR.memoryIndex l addr w with
                | error err => rfl
                | ok i =>
                  cases BNIL.eval v e with
                  | error err => rfl
                  | ok word =>
                    have hstore := memStore_sound (a := addr) (tag := tag) (w := w) (d := d)
                      hl hstate.1 hstate.2 (mask (8 * w) word)
                    rw [← checkAccess_index l addr w, hi] at hstore
                    simp only [SailIR.memStore, hi, Except.map, ok_bind] at hstore
                    simp only [Except.map, ok_bind, pure_bind]
                    cases he : SailIR.memStoreAt state' tag i addr w d (mask (8 * w) word) with
                    | error err => rw [he] at hstore; exact False.elim hstore
                    | ok next => rw [he] at hstore; exact ⟨trivial, .mk _ _ hvt, hstack, hstore⟩
            case call slot callee argv =>
              rw [args_sound hvt]
              cases argv.mapM (BNIL.eval v) with
              | error err => rfl
              | ok vals =>
                simp only [ok_bind]
                exact bind_rel (entry_sound p callee vals) (fun _ _ he =>
                  ⟨trivial, he, .cons (.mk _ _ hvt) hstack, hstate⟩)
          | none =>
            cases b.term <;> simp only [Option.map_none, Sail.compileTerm]
            case br pc => exact ⟨trivial, .mk _ _ hvt, hstack, hstate⟩
            case condBr e yes no =>
              rw [evalExpr_sound hvt]
              cases BNIL.eval v e with
              | error err => rfl
              | ok x => exact ⟨trivial, .mk _ _ hvt, hstack, hstate⟩
            case tailCall callee argv =>
              rw [args_sound hvt]
              cases argv.mapM (BNIL.eval v) with
              | error err => rfl
              | ok vals =>
                simp only [ok_bind]
                exact bind_rel (entry_sound p callee vals) (fun _ _ he =>
                  ⟨trivial, he, hstack, hstate⟩)
            case trap => rfl
            case ret e =>
              rw [evalExpr_sound hvt]
              cases BNIL.eval v e with
              | error err => rfl
              | ok word =>
                cases hstack with
                | nil =>
                  first
                  | exact ⟨⟨rfl, hstate⟩, .mk _ _ hvt, .nil, hstate⟩
                  | exact ⟨⟨rfl, hstate⟩, .mk _ _ (by rwa [hvar]), .nil, hstate⟩
                | cons caller rest =>
                  cases caller with
                  | mk locals hr => exact ⟨trivial, .mk _ _ (vars_write hr _ word true), rest, hstate⟩
  · intro a b h
    obtain ⟨ret, _⟩ := a
    obtain ⟨ret', _⟩ := b
    have hh := h.1
    cases ret <;> cases ret' <;> first | exact hh | rfl | exact False.elim hh

theorem sail_run_sound {p : Program} {l : MemoryLayout} {tag : UInt64} {id : Nat}
    {args : List UInt64} {src srcFinal : State} {dst : SailState} {fuel : Nat} {ret : UInt64}
    (hl : l.valid = true) (hs : StateRel l src dst)
    (hr : BNIL.run p l tag id args src fuel = .ok (ret, srcFinal)) :
    ∃ dstFinal, SailIR.exec (Sail.compile p) l tag id args dst fuel = .ok (ret, dstFinal) ∧
      MemRel l srcFinal.memory dstFinal ∧ dstFinal.trace = srcFinal.trace := by
  have h := sail_run_equiv (p := p) (tag := tag) (id := id) (args := args) (fuel := fuel) hl hs
  rw [hr] at h
  cases hd : SailIR.exec (Sail.compile p) l tag id args dst fuel with
  | error err => rw [hd] at h; exact False.elim h
  | ok pair =>
    obtain ⟨value, final⟩ := pair
    rw [hd] at h
    obtain ⟨eq, hm, ht⟩ := (show ReturnRel l (ret, srcFinal) (value, final) from h)
    change ret = value at eq
    subst value
    exact ⟨final, rfl, hm, ht⟩

theorem sail_trap_sound {p : Program} {l : MemoryLayout} {tag : UInt64} {id : Nat}
    {args : List UInt64} {src : State} {dst : SailState} {fuel : Nat} {err : String}
    (hl : l.valid = true) (hs : StateRel l src dst)
    (hr : BNIL.run p l tag id args src fuel = .error err) :
    SailIR.exec (Sail.compile p) l tag id args dst fuel = .error err := by
  have h := sail_run_equiv (p := p) (tag := tag) (id := id) (args := args) (fuel := fuel) hl hs
  rw [hr] at h
  cases hd : SailIR.exec (Sail.compile p) l tag id args dst fuel with
  | ok val => rw [hd] at h; exact False.elim h
  | error message => rw [hd] at h; exact congrArg Except.error (Eq.symm h)

private theorem index_complete (rs : List MemRegion) (n off : Nat)
    (hd : rs.Pairwise Proofs.Disjoint) (hb : ∀ r ∈ rs, r.base.toNat + r.size ≤ 2 ^ 64)
    (hn : n < size rs) : ∃ a : UInt64, SailIR.regionIndex a.toNat 1 rs off = some (off + n) := by
  induction rs generalizing n off with
  | nil => exact False.elim (Nat.not_lt_zero _ hn)
  | cons r rs ih =>
    rw [size_cons] at hn
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hd
    by_cases hi : n < r.size
    · have hr := hb r (by simp)
      have addr : (r.base + n.toUInt64).toNat = r.base.toNat + n :=
        Proofs.offset_toNat (by omega)
      refine ⟨r.base + n.toUInt64, ?_⟩
      have hc : r.base.toNat + n + 1 ≤ r.base.toNat + r.size := by omega
      simp [SailIR.regionIndex, addr, hc] <;> omega
    · obtain ⟨a, ha⟩ := ih (n - r.size) (off + r.size) htail
        (fun s hs => hb s (by simp [hs])) (by omega)
      obtain ⟨s, hs, hv⟩ := (index_exists rs a.toNat 1 (off + r.size)).mp ⟨_, ha⟩
      have hnhead : ¬ (r.base.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ r.base.toNat + r.size) := by
        have hsep := hhead s hs
        unfold Proofs.Disjoint at hsep
        unfold covered at hv
        rcases hsep with he | he <;> omega
      refine ⟨a, ?_⟩
      simp only [SailIR.regionIndex, Bool.and_eq_true, decide_eq_true_eq, hnhead, ↓reduceIte, ha]
      congr 1
      omega

theorem flat_index_surjective {l : MemoryLayout} (hl : l.valid = true) {i : Nat}
    (hi : i < l.totalSize) : ∃ a, SailIR.memoryIndex l a 1 = .ok i := by
  obtain ⟨a, ha⟩ := index_complete l.regions i 0 (Proofs.valid_disjoint hl)
    (fun _ hr => (Proofs.valid_region_bounds hl hr).2) hi
  exact ⟨a, by simp [SailIR.memoryIndex, ha]⟩

theorem snapshot_sound {l : MemoryLayout} {m : Memory} {s : SailState}
    (hl : l.valid = true) (h : MemRel l m s) :
    s.snapshot.size = l.totalSize ∧ ∀ (i : Nat), i < l.totalSize →
      ∃ a, SailIR.memoryIndex l a 1 = .ok i ∧ s.snapshot[i]? = some (m[a]?) := by
  refine ⟨by simp [SailIR.SailState.snapshot, h.1], ?_⟩
  intro i hi
  obtain ⟨a, ha⟩ := flat_index_surjective hl hi
  refine ⟨a, ha, ?_⟩
  simp [SailIR.SailState.snapshot, h.1, hi, h.2.2 _ _ ha]

@[expose] def InvocationsRel (l : MemoryLayout) (a : RunResult) (b : SailIR.SailRunResult) : Prop :=
  a.returns = b.returns ∧ StateRel l a.state b.state

theorem sail_invocations_equiv {p : Program} {l : MemoryLayout} {calls : List Invocation}
    {src : State} {dst : SailState} {fuel : Nat} (hl : l.valid = true) (hs : StateRel l src dst) :
    ResultRel (InvocationsRel l) (BNIL.runInvocations p l calls src fuel)
      (SailIR.execInvocations (Sail.compile p) l calls dst fuel) := by
  unfold BNIL.runInvocations SailIR.execInvocations
  simp only [hl, ↓reduceIte]
  let rel (a : State × Array UInt64) (b : SailState × Array UInt64) : Prop :=
    StateRel l a.1 b.1 ∧ a.2 = b.2
  refine bind_rel (r := rel) ?_ (fun a b h => ⟨h.2, h.1⟩)
  apply loop_rel _ _ _ (show rel (src, #[]) (dst, #[]) from ⟨hs, rfl⟩)
  intro i _ a b h
  apply bind_rel (sail_run_equiv hl h.1)
  intro x y hxy
  obtain ⟨he, hstate⟩ := hxy
  exact ⟨hstate, by rw [h.2, he]⟩

theorem sail_invocations_sound {p : Program} {l : MemoryLayout} {calls : List Invocation}
    {src : State} {dst : SailState} {fuel : Nat} {result : RunResult}
    (hl : l.valid = true) (hs : StateRel l src dst)
    (hr : BNIL.runInvocations p l calls src fuel = .ok result) :
    ∃ next, SailIR.execInvocations (Sail.compile p) l calls dst fuel = .ok next ∧
      next.returns = result.returns ∧ next.state.trace = result.state.trace ∧
      next.state.snapshot.size = l.totalSize ∧ ∀ (i : Nat), i < l.totalSize →
        ∃ a, SailIR.memoryIndex l a 1 = .ok i ∧ next.state.snapshot[i]? = some (result.state.memory[a]?) := by
  have h := sail_invocations_equiv (p := p) (calls := calls) (fuel := fuel) hl hs
  rw [hr] at h
  cases hd : SailIR.execInvocations (Sail.compile p) l calls dst fuel with
  | error err => rw [hd] at h; exact False.elim h
  | ok next =>
    rw [hd] at h
    obtain ⟨he, hm, ht⟩ := (show InvocationsRel l result next from h)
    exact ⟨next, rfl, he.symm, ht, snapshot_sound hl hm⟩

theorem sail_invocations_trap_sound {p : Program} {l : MemoryLayout} {calls : List Invocation}
    {src : State} {dst : SailState} {fuel : Nat} {err : String}
    (hl : l.valid = true) (hs : StateRel l src dst)
    (hr : BNIL.runInvocations p l calls src fuel = .error err) :
    SailIR.execInvocations (Sail.compile p) l calls dst fuel = .error err := by
  have h := sail_invocations_equiv (p := p) (calls := calls) (fuel := fuel) hl hs
  rw [hr] at h
  cases hd : SailIR.execInvocations (Sail.compile p) l calls dst fuel with
  | ok val => rw [hd] at h; exact False.elim h
  | error message => rw [hd] at h; exact congrArg Except.error (Eq.symm h)

/-- The complete source snapshot in declaration order, then increasing
    address within each region, with `none` for every unwritten byte. -/
@[expose] def expectedSnapshot (l : MemoryLayout) (m : Memory) : List (Option UInt8) :=
  l.regions.flatMap fun r => (List.range r.size).map fun i => m[r.base + i.toUInt64]?

theorem expectedSnapshot_length (l : MemoryLayout) (m : Memory) :
    (expectedSnapshot l m).length = l.totalSize := by
  obtain ⟨rs⟩ := l
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [Proofs.totalSize_cons, ← ih]
    simp [expectedSnapshot]

theorem expectedSnapshot_get (m : Memory) {a : UInt64} {rs : List MemRegion} {i : Nat}
    (h : Proofs.FlatIndex a 1 rs i) : (expectedSnapshot ⟨rs⟩ m)[i]? = some (m[a]?) := by
  induction h with
  | here r rs hr =>
    have hb := Proofs.contains_iff.mp hr
    have hi : a.toNat - r.base.toNat < r.size := by omega
    simp [expectedSnapshot, List.getElem?_append, hi]
    congr 2
    apply UInt64.toNat_inj.mp
    rw [Proofs.offset_toNat (by have := a.toNat_lt; omega)]
    omega
  | later r h ih =>
    simpa [expectedSnapshot, List.getElem?_append] using ih

theorem snapshot_eq {l : MemoryLayout} {m : Memory} {s : SailIR.SailState}
    (hl : l.valid = true) (h : MemRel l m s) :
    s.snapshot.toList = expectedSnapshot l m := by
  obtain ⟨hlen, hget⟩ := snapshot_sound hl h
  apply List.ext_getElem?
  intro i
  by_cases hi : i < l.totalSize
  · obtain ⟨a, ha, hs⟩ := hget i hi
    rw [Array.getElem?_toList, hs, expectedSnapshot_get m (memoryIndex_flatIndex ha)]
  · rw [List.getElem?_eq_none (by simp [hlen, Nat.le_of_not_gt hi]),
        List.getElem?_eq_none (by simp [expectedSnapshot_length, Nat.le_of_not_gt hi])]

/-- Source observations depend only on BNIL and the declared region order. -/
@[expose] def observe (l : MemoryLayout) (r : RunResult) : SailIR.TrialObservation :=
  ⟨r.returns, r.state.trace, expectedSnapshot l r.state.memory⟩

/-- From reset, both interpreters produce the same complete observation or
    the same error string. Even malformed external calls agree in Lean. -/
theorem sail_trial_equiv (p : Program) (l : MemoryLayout) (calls : List Invocation) (fuel : Nat) :
    (SailIR.execInvocations (Sail.compile p) l calls (.empty l) fuel).map SailIR.SailRunResult.observe =
      (BNIL.runInvocations p l calls {} fuel).map (observe l) := by
  by_cases hl : l.valid = true
  · have h := sail_invocations_equiv (p := p) (calls := calls) (fuel := fuel) hl (empty_state_sound l)
    generalize BNIL.runInvocations p l calls {} fuel = src at h ⊢
    generalize SailIR.execInvocations (Sail.compile p) l calls (.empty l) fuel = dst at h ⊢
    cases src <;> cases dst <;> simp only [ResultRel, InvocationsRel, StateRel, Except.map] at h ⊢
    · exact congrArg Except.error h.symm
    · obtain ⟨hr, hm, ht⟩ := h
      simp only [observe, SailIR.SailRunResult.observe, hr, ht, snapshot_eq hl hm]
  · simp only [BNIL.runInvocations, SailIR.execInvocations, hl]
    rfl

/-- A successful source run determines every target observation, including
    the initialization status and value at every address in layout order. -/
theorem sail_trial_success {p : Program} {l : MemoryLayout} {calls : List Invocation}
    {fuel : Nat} {r : RunResult} (hr : BNIL.runInvocations p l calls {} fuel = .ok r) :
    ∃ t, SailIR.execInvocations (Sail.compile p) l calls (.empty l) fuel = .ok t ∧
      t.returns = r.returns ∧ t.state.trace = r.state.trace ∧
      t.state.snapshot.toList = expectedSnapshot l r.state.memory := by
  have h := sail_trial_equiv p l calls fuel
  rw [hr] at h
  cases ht : SailIR.execInvocations (Sail.compile p) l calls (.empty l) fuel with
  | error e => rw [ht] at h; contradiction
  | ok t =>
    rw [ht] at h
    exact ⟨t, rfl, by simpa [Except.map, SailIR.SailRunResult.observe, observe] using h⟩

theorem sail_trial_trap_iff (p : Program) (l : MemoryLayout) (calls : List Invocation)
    (fuel : Nat) (e : String) :
    SailIR.execInvocations (Sail.compile p) l calls (.empty l) fuel = .error e ↔
      BNIL.runInvocations p l calls {} fuel = .error e := by
  have h := sail_trial_equiv p l calls fuel
  generalize BNIL.runInvocations p l calls {} fuel = src at h ⊢
  generalize SailIR.execInvocations (Sail.compile p) l calls (.empty l) fuel = dst at h ⊢
  cases src <;> cases dst <;> simp_all [Except.map]

/-- The harness resets between trials and stops on the first failure. -/
theorem sail_trials_equiv (p : Program) (l : MemoryLayout) (trials : List (List Invocation))
    (fuel : Nat) :
    SailIR.execTrials (Sail.compile p) l trials fuel =
      trials.mapM (fun calls => (BNIL.runInvocations p l calls {} fuel).map (observe l)) := by
  simp only [SailIR.execTrials, sail_trial_equiv]

private theorem acceptsCall_iff (p : Program) (c : Invocation) :
    Sail.acceptsCall p c = true ↔ ∃ f, (Sail.compile p).functions[c.target]? = some f ∧
      f.params.length = c.args.length := by
  cases h : p.functions[c.target]? <;> simp [Sail.acceptsCall, Sail.compile, h, Sail.compileFn]

/-- Necessary and sufficient conditions for emission through the C replay
    entry point. The call signatures are those of the compiled functions. -/
theorem emitChecked_iff (p : Program) (l : MemoryLayout) (trials : List (List Invocation))
    (fuel : Nat) (text : String) :
    Sail.emitChecked p l trials fuel = .ok text ↔
      p.validate = .ok () ∧ l.valid = true ∧ l.totalSize < 2^31 ∧
      (∀ calls ∈ trials, ∀ c ∈ calls, ∃ f, (Sail.compile p).functions[c.target]? = some f ∧
        f.params.length = c.args.length) ∧ text = Sail.emit p l trials fuel := by
  have guard {α : Type} (b : Prop) [Decidable b] (x : Except String α) (e : String) (y : α) :
      (if b then x else .error e) = .ok y ↔ b ∧ x = .ok y := by
    split <;> simp [*]
  unfold Sail.emitChecked
  cases p.validate <;>
    simp [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, guard, List.all_eq_true, acceptsCall_iff, eq_comm (a := text)]

/-- Both the renderer and the executable single-trial harness default to a
    budget of 100000 steps per top-level invocation. -/
theorem sail_default_trial (p : Program) (l : MemoryLayout) (calls : List Invocation) :
    Sail.emit p l [calls] = Sail.renderProgram (Sail.compile p) l 100000 ++ Sail.harness l [calls] ∧
    SailIR.execTrials (Sail.compile p) l [calls] =
      (BNIL.runInvocations p l calls {} 100000).map (fun r => [observe l r]) := by
  refine ⟨rfl, ?_⟩
  rw [sail_trials_equiv, List.mapM_cons, List.mapM_nil]
  cases BNIL.runInvocations p l calls {} 100000 <;> rfl

/-- The text contains the rendering of the very AST whose execution agrees
    with BNIL. Parsing, compiling and running that text are external. -/
theorem sail_emit_sound {p : Program} {l : MemoryLayout} {trials : List (List Invocation)}
    {fuel : Nat} {text : String} (h : Sail.emitChecked p l trials fuel = .ok text) :
    Sail.emitProgram p l fuel = Sail.renderProgram (Sail.compile p) l fuel ∧
    text = Sail.emitProgram p l fuel ++ Sail.harness l trials ∧
    SailIR.execTrials (Sail.compile p) l trials fuel =
      trials.mapM (fun calls => (BNIL.runInvocations p l calls {} fuel).map (observe l)) := by
  obtain ⟨_, _, _, _, he⟩ := (emitChecked_iff p l trials fuel text).mp h
  exact ⟨rfl, he, sail_trials_equiv p l trials fuel⟩

end Silmaril.Machine.BNIL.SailSound
