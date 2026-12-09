module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DSeqElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLocalElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSeqElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSetElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve.Thms

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: elaboration helpers for the `LCall` bodies

Restatements, for this topic's own use, of helper lemmas proved inside other topics' proof
modules (`ParamKTreesLitElab`, `ParamKTreesBodyElab`, `ParamKTreesCallElab`, `ParamPwSeqElab`,
`ParamDSeqElab`, `ParamPwSetElab`, `ParamOpTreeElabEntry`), which are not part of those topics'
public headers. Statements and proofs follow the originals.

* Union-find under the flexible invariant `StoreInvS`: `find_boundsS`, `merge_invS`, `set_invS`,
  `make_invS`, `widenS`, `check_settles` and the exception adjustments.
* Statement runs: `Step`, `Run`, `seqWith_run`, `run_append`, and the declaration step.
* Small elaboration steps: `checkWith_num`, `checkValues_num`, `resolveValType_int`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

variable {t : Silmaril.Wasm.IntType}

/-- Under `StoreDesc`, `find.go` with fuel above the index reaches a root at most the index. -/
theorem go_desc (st : Store) (hd : StoreDesc st) :
    ∀ c, c < st.nodes.size → ∀ n, c < n →
      (∃ w, st.nodes[Store.find.go st n c]? = some (.root w)) ∧ Store.find.go st n c ≤ c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hc n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Store.find.go]
    cases h : st.nodes[c]? with
    | none => exact absurd h (by rw [Array.getElem?_eq_getElem hc]; simp)
    | some nd =>
      cases nd with
      | root w => exact ⟨⟨w, h⟩, Nat.le_refl c⟩
      | link d =>
        have hdc : d < c := hd c d h
        obtain ⟨h1, h2⟩ := ih d hdc (Nat.lt_trans hdc hc) m
          (Nat.lt_of_lt_of_le hdc (Nat.le_of_lt_succ hn))
        exact ⟨h1, Nat.le_trans h2 (Nat.le_of_lt hdc)⟩

/-- Under `StoreDesc`, `find.go` depends only on the nodes at or below the start, not the fuel. -/
theorem go_prefix (st st' : Store) (hd : StoreDesc st) :
    ∀ c, c < st.nodes.size → (∀ i, i ≤ c → st.nodes[i]? = st'.nodes[i]?) →
      ∀ n n', c < n → c < n' → Store.find.go st n c = Store.find.go st' n' c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hc hagree n n' hn hn'
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', n' = m' + 1 := ⟨n' - 1, by omega⟩
    simp only [Store.find.go]
    rw [← hagree c (Nat.le_refl c)]
    cases h : st.nodes[c]? with
    | none => rfl
    | some nd =>
      cases nd with
      | root w => rfl
      | link d =>
        have hdc : d < c := hd c d h
        exact ih d hdc (Nat.lt_trans hdc hc) (fun i hi => hagree i (Nat.le_trans hi
          (Nat.le_of_lt hdc))) m m' (Nat.lt_of_lt_of_le hdc (Nat.le_of_lt_succ hn))
          (Nat.lt_of_lt_of_le hdc (Nat.le_of_lt_succ hn'))

/-- The nodes after `merge`, when the two roots are distinct and in range. -/
theorem merge_nodes (st : Store) (a b : Cell) (v : InferredType) (hd : StoreDesc st)
    (ha : a < st.nodes.size) (hb : b < st.nodes.size) (hne : st.find a ≠ st.find b) :
    (st.merge a b v).nodes =
      (st.nodes.setIfInBounds (st.find b) (.link (st.find a))).setIfInBounds (st.find a)
        (.root v) := by
  have ⟨⟨w, hw⟩, hle⟩ := go_desc st hd a ha st.nodes.size ha
  have ⟨_, hleb⟩ := go_desc st hd b hb st.nodes.size hb
  have hra : st.find a < st.nodes.size := Nat.lt_of_le_of_lt hle ha
  have hrb : st.find b < st.nodes.size := Nat.lt_of_le_of_lt hleb hb
  have hroot : st.nodes[st.find a]? = some (.root w) := hw
  simp only [Store.merge, Store.set]
  generalize st.find a = ra at *
  generalize st.find b = rb at *
  have hc : (ra != rb && decide (rb < st.nodes.size)) = true := by simp [hne, hrb]
  rw [ite_eq_left hc]
  have hs1 : ({ st with nodes := st.nodes.setIfInBounds rb (.link ra) } : Store).find ra = ra := by
    simp only [Store.find, Array.size_setIfInBounds]
    obtain ⟨m, hm⟩ : ∃ m, st.nodes.size = m + 1 :=
      ⟨st.nodes.size - 1,
        (Nat.succ_pred_eq_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)).symm⟩
    rw [hm]
    simp only [Store.find.go]
    rw [Array.getElem?_setIfInBounds_ne (Ne.symm hne), hroot]
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  rw [hs1, ite_eq_left hra]

theorem make_get_new (s : Store) (v : InferredType) : (s.make v).2.get (s.make v).1 = v := by
  simp [Store.make, Store.get, Store.find, Store.find.go]

theorem StoreInvS.mono {st : Store} {base : Nat} {T : IValType} {rs rs' : List Cell}
    (h : StoreInvS st base T rs) (hsub : ∀ r ∈ rs, r ∈ rs') : StoreInvS st base T rs' :=
  ⟨h.1, h.2.1, fun c w hc hw => (h.2.2 c w hc hw).imp_right fun ⟨hm, hf⟩ => ⟨hsub c hm, hf⟩⟩

theorem go_regionS (st : Store) (base : Nat) (T : IValType) (rs : List Cell)
    (hi : StoreInvS st base T rs) :
    ∀ c, base ≤ c → c < st.nodes.size → ∀ n, c < n → base ≤ Store.find.go st n c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hb hc n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Store.find.go]
    cases h : st.nodes[c]? with
    | none => exact hb
    | some nd =>
      cases nd with
      | root w => exact hb
      | link d =>
        have hdc : d < c := hi.1 c d h
        have hbd : base ≤ d := hi.2.1 c d hb h
        exact ih d hdc hbd (Nat.lt_trans hdc hc) m (Nat.lt_of_lt_of_le hdc (Nat.le_of_lt_succ hn))

/-- In the region, `find` stays in the region, and the cell's type is `T` or a listed flexible
root's. -/
theorem find_boundsS (st : Store) (base : Nat) (T : IValType) (rs : List Cell)
    (hi : StoreInvS st base T rs) (c : Nat) (hb : base ≤ c) (hc : c < st.nodes.size) :
    base ≤ st.find c ∧ st.find c ≤ c ∧
      st.nodes[st.find c]? = some (Node.root (st.get c)) ∧
      (st.get c = .valtype T ∨ (st.find c ∈ rs ∧ FlexInt (st.get c))) := by
  have ⟨⟨w, hw⟩, hle⟩ := go_desc st hi.1 c hc st.nodes.size hc
  have hge := go_regionS st base T rs hi c hb hc st.nodes.size hc
  have hw' : st.nodes[st.find c]? = some (.root w) := hw
  have hg : st.get c = w := by unfold Store.get; rw [hw']
  refine ⟨hge, hle, by rw [hg]; exact hw', ?_⟩
  rw [hg]
  exact hi.2.2 _ w hge hw'

/-- `find` of a root is itself. -/
theorem find_root (st : Store) (r : Nat) (w : InferredType)
    (h : st.nodes[r]? = some (Node.root w)) : st.find r = r := by
  have hr := lt_of_getElem?_some h
  unfold Store.find
  obtain ⟨m, hm⟩ : ∃ m, st.nodes.size = m + 1 := ⟨st.nodes.size - 1, by omega⟩
  rw [hm]; simp only [Store.find.go, h]

/-- One link step of `find`. -/
theorem find_link (st : Store) (hd : StoreDesc st) (c d : Nat)
    (h : st.nodes[c]? = some (Node.link d)) : st.find c = st.find d := by
  have hc := lt_of_getElem?_some h
  have hdc : d < c := hd c d h
  unfold Store.find
  obtain ⟨m, hm⟩ : ∃ m, st.nodes.size = m + 1 := ⟨st.nodes.size - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold Store.find.go; simp only [h]
  exact go_prefix st st hd d (by omega) (fun _ _ => rfl) _ _ (by omega) (by omega)

/-- `find` is unchanged by a store that agrees except at the root `ra` (still a root) and at a
root `rb` of another class. -/
theorem find_go_of_agree (st st' : Store) (hd : StoreDesc st) (ra rb : Nat) (w w' : InferredType)
    (hra : st'.nodes[ra]? = some (Node.root w')) (hrb : st.nodes[rb]? = some (Node.root w))
    (hne : ra ≠ rb) (hag : ∀ i, i ≠ ra → i ≠ rb → st'.nodes[i]? = st.nodes[i]?) :
    ∀ c, c < st.nodes.size → st.find c = ra → ∀ n, c < n → Store.find.go st' n c = ra := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hc hfc n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Store.find.go]
    by_cases hcr : c = ra
    · subst hcr; rw [hra]
    · have hcb : c ≠ rb := by
        intro e; subst e; exact hne (hfc.symm.trans (find_root st c w hrb))
      rw [hag c hcr hcb]
      cases hnc : st.nodes[c]? with
      | none => exact absurd hnc (by rw [Array.getElem?_eq_getElem hc]; simp)
      | some nd =>
        cases nd with
        | root w0 => exact absurd (hfc.symm.trans (find_root st c w0 hnc)).symm hcr
        | link d =>
          have hdc : (d : Nat) < (c : Nat) := hd c d hnc
          exact ih d hdc (Nat.lt_trans hdc hc) ((find_link st hd c d hnc).symm.trans hfc) n'
            (Nat.lt_of_lt_of_le hdc (Nat.le_of_lt_succ hn))

/-- A merge of two region cells with distinct roots, the lower root kept: the merged root is the
only possible exception. -/
theorem merge_invS (st : Store) (base : Nat) (T : IValType) (rs : List Cell)
    (hi : StoreInvS st base T rs) (a b : Nat) (v : InferredType)
    (hba : base ≤ a) (hbb : base ≤ b) (ha : a < st.nodes.size) (hb : b < st.nodes.size)
    (hlt : st.find a < st.find b) (hrs : ∀ r ∈ rs, r = st.find a ∨ r = st.find b)
    (hv : v = .valtype T ∨ FlexInt v) :
    StoreInvS (st.merge a b v) base T [st.find a] ∧
      (st.merge a b v).nodes.size = st.nodes.size ∧
      (∀ i, i < base → (st.merge a b v).nodes[i]? = st.nodes[i]?) ∧
      (st.merge a b v).nodes[st.find a]? = some (Node.root v) ∧
      (st.merge a b v).find a = st.find a ∧ (st.merge a b v).get a = v := by
  have hne : st.find a ≠ st.find b := Nat.ne_of_lt hlt
  have hn := merge_nodes st a b v hi.1 ha hb hne
  have ⟨hga, hla, _, _⟩ := find_boundsS st base T rs hi a hba ha
  have ⟨hgb, hlb, _, _⟩ := find_boundsS st base T rs hi b hbb hb
  have hra : st.find a < st.nodes.size := Nat.lt_of_le_of_lt hla ha
  have hrb : st.find b < st.nodes.size := Nat.lt_of_le_of_lt hlb hb
  have hfa : st.find a ≤ a := hla
  generalize hRA : st.find a = ra at *
  generalize hRB : st.find b = rb at *
  have hget : ∀ i, (st.merge a b v).nodes[i]? =
      if i = ra then some (.root v) else if i = rb then some (.link ra)
      else st.nodes[i]? := by
    intro i
    rw [hn, Array.getElem?_setIfInBounds, Array.size_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases h1 : ra = i
    · subst h1; simp [hra]
    · by_cases h2 : rb = i
      · subst h2; simp [h1, Ne.symm h1, hrb]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  have hroot : (st.merge a b v).nodes[ra]? = some (.root v) := by rw [hget]; simp
  have hdesc : StoreDesc (st.merge a b v) := by
    intro c d h
    rw [hget] at h
    by_cases h1 : c = ra
    · simp [h1] at h
    · by_cases h2 : c = rb
      · simp [h2, Ne.symm hne] at h; subst h; subst h2; exact hlt
      · simp [h1, h2] at h; exact hi.1 c d h
  have hfind : (st.merge a b v).find a = ra := by
    have ⟨⟨wb, hwb⟩, _⟩ := go_desc st hi.1 b hb st.nodes.size hb
    have hwb' : st.nodes[rb]? = some (.root wb) := by rw [← hRB]; exact hwb
    have hsz : (st.merge a b v).nodes.size = st.nodes.size := by
      rw [hn, Array.size_setIfInBounds, Array.size_setIfInBounds]
    unfold Store.find
    rw [hsz]
    exact find_go_of_agree st (st.merge a b v) hi.1 ra rb wb v hroot hwb' hne
      (fun i h1 h2 => by rw [hget]; simp [h1, h2]) a ha hRA _ ha
  refine ⟨⟨hdesc, ?_, ?_⟩, by rw [hn, Array.size_setIfInBounds, Array.size_setIfInBounds], ?_,
    hroot, hfind, ?_⟩
  · intro c d hc h
    rw [hget] at h
    by_cases h1 : c = ra
    · simp [h1] at h
    · by_cases h2 : c = rb
      · simp [h2, Ne.symm hne] at h; subst h; exact hga
      · simp [h1, h2] at h; exact hi.2.1 c d hc h
  · intro c w hc h
    rw [hget] at h
    by_cases h1 : c = ra
    · simp [h1] at h; subst h; subst h1
      rcases hv with hv | hv
      · exact Or.inl hv
      · exact Or.inr ⟨by simp, hv⟩
    · by_cases h2 : c = rb
      · simp [h2, Ne.symm hne] at h
      · simp [h1, h2] at h
        rcases hi.2.2 c w hc h with h' | ⟨hm, hf⟩
        · exact Or.inl h'
        · rcases hrs c hm with e | e <;> contradiction
  · intro i hi'
    rw [hget]
    have h1 : i ≠ ra := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi' hga)
    have h2 : i ≠ rb := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi' hgb)
    simp [h1, h2]
  · unfold Store.get; rw [hfind, hroot]

/-- Setting a region cell's root to `T`: the invariant holds with that root now `T`. -/
theorem set_invS (st : Store) (base : Nat) (T : IValType) (rs : List Cell)
    (hi : StoreInvS st base T rs) (c : Nat) (hbc : base ≤ c) (hc : c < st.nodes.size) :
    StoreInvS (st.set c (.valtype T)) base T rs ∧
      (st.set c (.valtype T)).nodes.size = st.nodes.size ∧
      (∀ i, i ≠ st.find c → (st.set c (.valtype T)).nodes[i]? = st.nodes[i]?) ∧
      (st.set c (.valtype T)).nodes[st.find c]? = some (Node.root (.valtype T)) := by
  have ⟨hgr, hle, hroot, _⟩ := find_boundsS st base T rs hi c hbc hc
  have hr : st.find c < st.nodes.size := Nat.lt_of_le_of_lt hle hc
  have hget : ∀ i, (st.set c (.valtype T)).nodes[i]? =
      if i = st.find c then some (.root (.valtype T)) else st.nodes[i]? := by
    intro i
    simp only [Store.set, hr, ite_true, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases h1 : st.find c = i
    · subst h1; simp
    · simp [h1, Ne.symm h1]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun i hi' => by rw [hget]; simp [hi'], by rw [hget]; simp⟩
  · intro x d h
    rw [hget] at h
    by_cases h1 : x = st.find c
    · simp [h1] at h
    · simp [h1] at h; exact hi.1 x d h
  · intro x d hx h
    rw [hget] at h
    by_cases h1 : x = st.find c
    · simp [h1] at h
    · simp [h1] at h; exact hi.2.1 x d hx h
  · intro x w hx h
    rw [hget] at h
    by_cases h1 : x = st.find c
    · simp [h1] at h; exact Or.inl h.symm
    · simp [h1] at h; exact hi.2.2 x w hx h
  · simp only [Store.set, hr, ite_true, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

/-- A fresh root holding `T` or a flexible type, which may be an exception. -/
theorem make_invS (st : Store) (base : Nat) (T : IValType) (rs : List Cell)
    (hi : StoreInvS st base T rs) (v : InferredType) (hv : v = .valtype T ∨ FlexInt v) :
    StoreInvS (st.make v).2 base T (st.nodes.size :: rs) := by
  have hget : ∀ i, (st.make v).2.nodes[i]? =
      if i = st.nodes.size then some (.root v) else st.nodes[i]? := by
    intro i
    simp only [Store.make, Array.getElem?_push]
  refine ⟨?_, ?_, ?_⟩
  · intro c d h
    rw [hget] at h
    by_cases h1 : c = st.nodes.size
    · simp [h1] at h
    · simp [h1] at h; exact hi.1 c d h
  · intro c d hc h
    rw [hget] at h
    by_cases h1 : c = st.nodes.size
    · simp [h1] at h
    · simp [h1] at h; exact hi.2.1 c d hc h
  · intro c w hc h
    rw [hget] at h
    by_cases h1 : c = st.nodes.size
    · simp [h1] at h; subst h
      rcases hv with hv | hv
      · exact Or.inl hv
      · exact Or.inr ⟨by simp [h1], hv⟩
    · simp [h1] at h
      exact (hi.2.2 c w hc h).imp_right fun ⟨hm, hf⟩ => ⟨List.mem_cons_of_mem _ hm, hf⟩

/-- Two adjacent regions combine; their exceptions add up. -/
theorem widenS (st1 st2 : Store) (base base' : Nat) (T : IValType) (rs1 rs2 : List Cell)
    (hbb : base ≤ base') (h1 : StoreInvS st1 base T rs1) (h2 : StoreInvS st2 base' T rs2)
    (hagree : ∀ i, i < base' → st2.nodes[i]? = st1.nodes[i]?) :
    StoreInvS st2 base T (rs1 ++ rs2) := by
  refine ⟨h2.1, ?_, ?_⟩
  · intro c d hc h
    rcases Nat.lt_or_ge c base' with hl | hl
    · rw [hagree c hl] at h; exact h1.2.1 c d hc h
    · exact Nat.le_trans hbb (h2.2.1 c d hl h)
  · intro c w hc h
    rcases Nat.lt_or_ge c base' with hl | hl
    · rw [hagree c hl] at h
      exact (h1.2.2 c w hc h).imp_right fun ⟨hm, hf⟩ => ⟨List.mem_append_left _ hm, hf⟩
    · exact (h2.2.2 c w hl h).imp_right fun ⟨hm, hf⟩ => ⟨List.mem_append_right _ hm, hf⟩

theorem get_make_size (st : Store) (v : InferredType) :
    (st.make v).2.get st.nodes.size = v := get_make_new st v

theorem make_size (st : Store) (v : InferredType) :
    (st.make v).2.nodes.size = st.nodes.size + 1 := by simp [Store.make]

/-- `find` agrees on a common prefix. -/
theorem find_eq_of_agree (st st' : Store) (hd : StoreDesc st) (c : Nat) (hc : c < st.nodes.size)
    (hc' : c < st'.nodes.size) (hag : ∀ i, i ≤ c → st.nodes[i]? = st'.nodes[i]?) :
    st.find c = st'.find c :=
  go_prefix st st' hd c hc hag _ _ hc hc'

/-- Keep only the listed exceptions whose roots may still be flexible. -/
theorem StoreInvS.restrict {st : Store} {base : Nat} {T : IValType} {rs rs' : List Cell}
    (h : StoreInvS st base T rs)
    (hr : ∀ r ∈ rs, r ∉ rs' → ∀ w, st.nodes[r]? = some (Node.root w) → w = .valtype T) :
    StoreInvS st base T rs' := by
  refine ⟨h.1, h.2.1, fun c w hc hw => ?_⟩
  rcases h.2.2 c w hc hw with h' | ⟨hm, hf⟩
  · exact Or.inl h'
  · by_cases hm' : c ∈ rs'
    · exact Or.inr ⟨hm', hf⟩
    · exact Or.inl (hr c hm hm' w hw)

/-- A region cell's type is `T` or flexible when its root is the only exception. -/
theorem torFlex_of_invS (st : Store) (base : Nat) (T : IValType) (c : Nat)
    (hi : StoreInvS st base T [st.find c]) (hb : base ≤ c) (hc : c < st.nodes.size) :
    TorFlex T (st.get c) := by
  rcases (find_boundsS st base T _ hi c hb hc).2.2.2 with h | ⟨_, hf⟩
  · exact Or.inl h
  · exact Or.inr hf

/-- After the argument check: the region is settled. -/
theorem check_settles (st : Store) (base : Nat) (T : IValType) (c : Nat)
    (hi : StoreInvS st base T [st.find c]) (hb : base ≤ c) (hc : c < st.nodes.size) :
    let st' := if st.get c = .valtype T then st else st.set c (.valtype T)
    StoreInvS st' base T [] ∧ st'.nodes.size = st.nodes.size ∧
      ∀ i, i < base → st'.nodes[i]? = st.nodes[i]? := by
  have ⟨hgr, hle, hroot, _⟩ := find_boundsS st base T _ hi c hb hc
  by_cases h : st.get c = .valtype T
  · simp only [h, ↓reduceIte]
    refine ⟨StoreInvS.restrict hi (fun r hr _ w hw => ?_), trivial, fun _ _ => trivial⟩
    simp only [List.mem_singleton] at hr; subst hr
    rw [hroot] at hw; cases hw; exact h
  · simp only [h, ↓reduceIte]
    have ⟨hs, hsz, hag, hr⟩ := set_invS st base T _ hi c hb hc
    refine ⟨StoreInvS.restrict hs (fun r hr' _ w hw => ?_), hsz,
      fun i hi' => hag i (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi' hgr))⟩
    simp only [List.mem_singleton] at hr'; subst hr'
    rw [hr] at hw; cases hw; rfl

theorem merge_nodes_size (st : Store) (a b : Nat) (v : InferredType) :
    (st.merge a b v).nodes.size = st.nodes.size := by
  simp only [Store.merge, Store.set]
  split <;> split <;> simp [Array.set!_eq_setIfInBounds]

theorem litTyped_cells (t : Silmaril.Wasm.IntType) (b : BitVec t.width) (lo lop li lc : Loc)
    (k : Nat) : (litTypedOf (kLitAt t b lo lop li lc) k).info.cells = #[k + litCells t - 1] := by
  cases t <;> simp only [kLitAt, litCoreAt, litCells] <;> split <;> rfl

theorem make_agree (st : Store) (v : InferredType) :
    ∀ j, j < st.nodes.size → (st.make v).2.nodes[j]? = st.nodes[j]? := by
  intro j hj
  simp only [Store.make]
  rw [Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]

/-- Two adjacent subtree regions: the combined exceptions, the operand types and root order. -/
theorem pair_facts (st1 st2 : Store) (base mid : Nat) (T : IValType) (ca cb : Nat)
    (hi1 : StoreInvS st1 base T [st1.find ca]) (hi2 : StoreInvS st2 mid T [st2.find cb])
    (hag2 : ∀ i, i < mid → st2.nodes[i]? = st1.nodes[i]?) (hmid : st1.nodes.size = mid)
    (hca : base ≤ ca ∧ ca < mid) (hcb : mid ≤ cb ∧ cb < st2.nodes.size) :
    StoreInvS st2 base T [st2.find ca, st2.find cb] ∧ TorFlex T (st1.get ca) ∧
      TorFlex T (st2.get ca) ∧ TorFlex T (st2.get cb) ∧ st2.find ca < st2.find cb ∧
      st2.nodes[st2.find cb]? = some (Node.root (st2.get cb)) ∧
      st2.nodes[st2.find ca]? = some (Node.root (st2.get ca)) := by
  have hfa : st1.find ca = st2.find ca :=
    find_eq_of_agree st1 st2 hi1.1 _ (by omega) (by omega) (fun j hj => (hag2 j (by omega)).symm)
  have hga : st1.get ca = st2.get ca :=
    get_prefix st1 st2 hi1.1 ca (by omega) (by omega) (fun j hj => (hag2 j (by omega)).symm)
  have hi := widenS st1 st2 base mid T _ _ (by omega) hi1 hi2 hag2
  rw [hfa] at hi
  have hTa1 := torFlex_of_invS st1 base T ca hi1 hca.1 (by omega)
  have ⟨_, hla, hra, _⟩ := find_boundsS st2 base T _ hi ca hca.1 (by omega)
  have ⟨hgb, _, hrb, _⟩ := find_boundsS st2 mid T _ hi2 cb hcb.1 hcb.2
  have hla' : (st2.find ca : Nat) ≤ (ca : Nat) := hla
  have hgb' : (mid : Nat) ≤ (st2.find cb : Nat) := hgb
  refine ⟨hi, hTa1, hga ▸ hTa1, torFlex_of_invS st2 mid T cb hi2 hcb.1 hcb.2,
    Nat.lt_of_le_of_lt hla' (Nat.lt_of_lt_of_le hca.2 hgb'), hrb, hra⟩

theorem KCallArg.not_labelled {d : InstrDesc Loc} (h : KCallArg d) :
    ∀ x y, d ≠ .labelled x y := by
  intro x y
  rcases h with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    simp

/-- One iteration's statement: no holes, no block arguments, not trailing-classified, not
stack-polymorphic, not inline, and `recur` elaborates it from the iteration's state, leaving no
holes or block arguments. -/
def Step (recur : Instr Loc → ElabM TypedInstr) (env : ModuleEnv) (j : Instr Loc) (σ : State)
    (j' : TypedInstr) (σ' : State) : Prop :=
  (holeEvents j).filter (·.1) = [] ∧ (∀ n, statementArgs n j.desc = 0) ∧
    classifyTrailing j.desc = false ∧ stackPolymorphic j.desc = false ∧
    inlineStatement j.desc = false ∧
    ((recur j).run env).run { σ with reachable := true, holes := [], blockArgs := #[] } =
      .ok (j', σ') ∧ σ'.holes = [] ∧ σ'.blockArgs = #[]

/-- A run of statements, each a `Step` from the state the previous one left. -/
def Run (recur : Instr Loc → ElabM TypedInstr) (env : ModuleEnv) :
    List (Instr Loc) → State → List TypedInstr → State → Prop
  | [], σ, outs, σ' => outs = [] ∧ σ' = σ
  | j :: js, σ, outs, σ' =>
    ∃ j' σ1 outs', outs = j' :: outs' ∧ Step recur env j σ j' σ1 ∧
      Run recur env js σ1 outs' σ'

theorem forIn_run {f : Instr Loc × Nat → (Array TypedInstr × Array Cell × Bool) →
      ElabM (ForInStep (Array TypedInstr × Array Cell × Bool))}
    {recur : Instr Loc → ElabM TypedInstr} {env : ModuleEnv}
    (hf : ∀ j k out stack σ j' σ', Step recur env j σ j' σ' →
      f (j, k) (out, stack, false) env σ =
        .ok (.yield (out.push j', stack ++ j'.info.cells, false), σ')) :
    ∀ (body : List (Instr Loc)) σ outs σ', Run recur env body σ outs σ' →
      ∀ m out stack, forIn (body.zipIdx m) (out, stack, false) f env σ =
        .ok ((out ++ outs.toArray, outs.foldl (fun st j' => st ++ j'.info.cells) stack, false),
          σ')
  | [], σ, outs, σ', ⟨ho, hσ⟩, m, out, stack => by subst ho hσ; simp; rfl
  | j :: js, σ, outs, σ', ⟨j', σ1, outs', ho, hs, hr⟩, m, out, stack => by
    subst ho
    simp only [List.zipIdx_cons, List.forIn_cons, bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [hf j m out stack σ j' σ1 hs]
    simp only
    rw [forIn_run hf js σ1 outs' σ' hr (m + 1) (out.push j') (stack ++ j'.info.cells)]
    simp

/-- **`seqWith` on a run of simple statements**: the statements' typed forms in order, their
cells as the stack, a reachable end, and the sequencer's scope restoration. -/
theorem seqWith_run (recur : Instr Loc → ElabM TypedInstr)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (env : ModuleEnv)
    (body : List (Instr Loc)) (s : State) (outs : List TypedInstr) (σ' : State)
    (hrun : Run recur env body { s with reachable := true } outs σ') :
    ((seqWith recur body tr).run env).run s =
      .ok ((outs, outs.foldl (fun st j' => st ++ j'.info.cells) #[], true),
        { σ' with holes := s.holes, blockArgs := #[], locals := s.locals,
                  seqUninit := σ'.uninit,
                  uninit := s.uninit ++ σ'.uninit.filter (· ∉ s.uninit) }) := by
  unfold seqWith
  simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure, StateT.pure,
    Except.pure]
  rw [forIn_run ?hf body _ outs σ' hrun 0 #[] #[]]
  case hf =>
    intro j k out stack σ j' σ1 hst
    obtain ⟨hh, hargs, htr, hpoly, hinl, hj, hholes, hba⟩ := hst
    have hc : countHoles j = 0 := by simp [countHoles, hh]
    have hlocs : List.filterMap (fun x : Bool × Loc => if x.1 = true then some x.2 else none)
        (holeEvents j) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro x hx
      have : x.1 = false := by
        by_cases h : x.1 = true
        · have : x ∈ (holeEvents j).filter (·.1) := List.mem_filter.2 ⟨hx, by simp [h]⟩
          rw [hh] at this; cases this
        · simpa using h
      simp [this]
    simp only [ReaderT.run, StateT.run] at hj
    simp only [hc, hlocs, hargs, Nat.lt_irrefl, gt_iff_lt, ↓reduceIte, htr, Bool.and_false,
      Bool.false_eq_true, List.zip_nil_right, Bool.not_false]
    cases tr <;>
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure,
      StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
      ReaderT.run, StateT.run, Bool.not_false] <;>
    simp only [hj, hholes, hba, List.isEmpty_nil, Array.isEmpty_empty, ↓reduceIte, stackAfter,
      hpoly, hinl, Bool.false_or, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ReaderT.bind] <;>
    simp only [bind, StateT.bind, StateT.get, Except.bind, hba, Array.isEmpty_empty, ↓reduceIte,
      ReaderT.bind, ReaderT.pure, StateT.pure, Except.pure, pure]
  simp

theorem mapM_cons_ok (f : TypedInstr → Lower.LowerM (List Target.TInstr)) (x : TypedInstr)
    (xs : List TypedInstr) (T : Typing) (st : Lower.LState) (r : List Target.TInstr)
    (rs : List (List Target.TInstr))
    (h : ((f x).run T).run st = .ok (r, st)) (hs : ((xs.mapM f).run T).run st = .ok (rs, st)) :
    (((x :: xs).mapM f).run T).run st = .ok (r :: rs, st) := by
  simp only [ReaderT.run, StateT.run] at h hs
  simp [List.mapM_cons, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, h, hs]

theorem run_append {recur : Instr Loc → ElabM TypedInstr} {env : ModuleEnv} :
    ∀ (a b : List (Instr Loc)) (σ : State) (oa : List TypedInstr) (σ1 : State)
      (ob : List TypedInstr) (σ2 : State),
      Run recur env a σ oa σ1 → Run recur env b σ1 ob σ2 →
      Run recur env (a ++ b) σ (oa ++ ob) σ2
  | [], b, σ, oa, σ1, ob, σ2, ⟨ho, hσ⟩, hb => by subst ho hσ; simpa using hb
  | j :: a, b, σ, oa, σ1, ob, σ2, ⟨j', σm, oa', ho, hs, ha⟩, hb => by
    subst ho
    exact ⟨j', σm, oa' ++ ob, rfl, hs, run_append a b σm oa' σ1 ob σ2 ha hb⟩

theorem ext_refl (S : Store) : Ext S S := ⟨le_refl _, fun _ _ => rfl⟩

theorem ext_trans {S1 S2 S3 : Store} (h1 : Ext S1 S2) (h2 : Ext S2 S3) : Ext S1 S3 :=
  ⟨le_trans h1.1 h2.1, fun i hi => by rw [h2.2 i (by have := h1.1; omega), h1.2 i hi]⟩

/-- `DInv` survives a store that extends the old one, with the same bindings and `uninit`. -/
theorem dInv_extend {t : Silmaril.Wasm.IntType} {m base : Nat} {σ σ' : State}
    (h : DInv t m base σ) (hu : σ'.uninit = []) (hl : σ'.locals = σ.locals)
    (hinv : StoreInv σ'.store σ.store.nodes.size (dInvT t))
    (hsz : σ.store.nodes.size ≤ σ'.store.nodes.size)
    (hag : ∀ i, i < σ.store.nodes.size → σ'.store.nodes[i]? = σ.store.nodes[i]?) :
    DInv t m base σ' := by
  obtain ⟨-, hinv0, hb, hloc⟩ := h
  refine ⟨hu, inv_widen σ.store σ'.store base _ _ hb hinv0 hinv hag, by omega, ?_⟩
  intro k hk
  obtain ⟨l, hlk, hg⟩ := hloc k hk
  refine ⟨l, by rw [hl]; exact hlk, ?_⟩
  have hlt : (l.cell : Nat) < σ.store.nodes.size := lt_size_of_get σ.store l.cell _ hg
  rw [← get_prefix σ.store σ'.store hinv0.1 l.cell hlt (Nat.lt_of_lt_of_le hlt hsz)
    (fun i hi => (hag i (Nat.lt_of_le_of_lt hi hlt)).symm)]
  exact hg

/-- A declaration is a `Step`, and extends `DInv` by one local. -/
theorem step_decl (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {m : Nat}
    {j : Instr Loc} (hsh : DeclShaped t m j) (base : Nat) (σ : State) (hI : DInv t m base σ) :
    ∃ σ', Step (elabWith cfg) env j σ (typedDeclAt j) σ' ∧ DInv t (m + 1) base σ' ∧
      σ'.store.nodes.size = σ.store.nodes.size + 1 ∧ Ext σ.store σ'.store ∧
      σ'.labels = σ.labels := by
  obtain ⟨x, hx, hrun⟩ := elabAt_declShaped cfg env t hsh 99999
    { σ with reachable := true, holes := [], blockArgs := #[] }
  obtain ⟨hu, hinv0, hb, hloc⟩ := hI
  have hmk := inv_make σ.store (dInvT t) hinv0.1
  refine ⟨_, ⟨?_, ?_, ?_, ?_, ?_, hrun, rfl, rfl⟩, ⟨hu, ?_, ?_, ?_⟩, make_size _ _,
    ⟨by simp [make_size], make_agree σ.store _⟩, rfl⟩
  · obtain ⟨y, info, hints, rfl, -, -⟩ := hsh
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
  all_goals try (obtain ⟨y, info, hints, rfl, -, -⟩ := hsh; first | (intro; rfl) | rfl)
  · exact inv_widen σ.store _ base σ.store.nodes.size _ hb hinv0 hmk (make_agree σ.store _)
  · simp only [make_size]; omega
  · intro k hk
    by_cases hkm : k = m
    · subst hkm
      refine ⟨⟨(σ.store.make (.valtype (dInvT t))).1, x.loc⟩, by simp, ?_⟩
      exact make_get_new σ.store _
    · obtain ⟨l, hlk, hg⟩ := hloc k (by omega)
      have hne : Convert.localName k ≠ Convert.localName m := fun he =>
        hkm (localName_injective he)
      refine ⟨l, by simp [List.lookup_cons, beq_false_of_ne hne, hlk], ?_⟩
      have hlt : (l.cell : Nat) < σ.store.nodes.size := lt_size_of_get σ.store l.cell _ hg
      rw [← get_prefix σ.store (σ.store.make (.valtype (dInvT t))).2 hinv0.1 l.cell hlt
        (by rw [make_size]; exact Nat.lt_succ_of_lt hlt)
        (fun i hi => (make_agree σ.store _ i (Nat.lt_of_le_of_lt hi hlt)).symm)]
      exact hg

theorem foldl_decls (ds : List (Instr Loc)) (st : Array Cell) :
    (ds.map typedDeclAt).foldl (fun st j' => st ++ j'.info.cells) st = st := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.foldl_cons]
    have : (typedDeclAt d).info.cells = #[] := by unfold typedDeclAt; split <;> rfl
    rw [this, Array.append_empty, ih]

theorem dDeclIdx_eq (nl : Nat) : dDeclIdx nl = List.range' 2 nl := by
  simp [dDeclIdx, List.range'_eq_map_range]

theorem mapM_append_ok (f : TypedInstr → Lower.LowerM (List Target.TInstr))
    (xs ys : List TypedInstr) (T : Typing) (st st1 st2 : Lower.LState)
    (rs1 rs2 : List (List Target.TInstr))
    (h1 : ((xs.mapM f).run T).run st = .ok (rs1, st1))
    (h2 : ((ys.mapM f).run T).run st1 = .ok (rs2, st2)) :
    (((xs ++ ys).mapM f).run T).run st = .ok (rs1 ++ rs2, st2) := by
  simp only [ReaderT.run, StateT.run] at h1 h2
  simp [List.mapM_append, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, h1, h2]

/-- `checkWith` of a cell holding the expected numeric type succeeds and keeps the state. -/
theorem checkWith_num (h : Hooks) (loc : Loc) (v : Cell) (env : ModuleEnv) (s : State)
    (vt : ValType) (al : Option String) (hnum : vt = .i32 ∨ vt = .i64)
    (hv : s.store.get v = .valtype ⟨vt, al⟩) :
    ((checkWith h loc v ⟨vt, none⟩).run env).run s = .ok ((), s) := by
  rcases hnum with rfl | rfl <;>
  simp [checkWith, check, getT, hv, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, ReaderT.run, StateT.run, ValType.same]

theorem resolveValType_int (loc : Loc) (t : Silmaril.Wasm.IntType) (env : ModuleEnv) (s : State) :
    ((resolveValType loc (Convert.numType (.int t))).run env).run s =
      .ok (⟨Convert.numType (.int t), none⟩, s) := by
  cases t <;>
  simp [resolveValType, resolveValType.go, Convert.numType, read, readThe, MonadReaderOf.read,
    MonadReader.read, ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure,
    ReaderT.run, StateT.run]

theorem checkValues_num (h : Hooks) (loc : Loc) (v r : Cell) (env : ModuleEnv) (s : State)
    (vt : ValType) (al al' : Option String) (hnum : vt = .i32 ∨ vt = .i64)
    (hr : s.store.get r = .valtype ⟨vt, al⟩) (hv : s.store.get v = .valtype ⟨vt, al'⟩) :
    ((checkValues h loc #[v] #[r]).run env).run s = .ok ((), s) := by
  rcases hnum with rfl | rfl <;>
  simp [checkValues, checkWith, check, getT, hr, hv, forIn, ForIn.forIn,
    bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, ReaderT.run, StateT.run, ValType.same]

theorem numType_int (t : Silmaril.Wasm.IntType) :
    Convert.numType (.int t) = .i32 ∨ Convert.numType (.int t) = .i64 := by
  cases t <;> simp [Convert.numType]

theorem localName_zero : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem localName_one : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit
