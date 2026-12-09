module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesCallElab
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64OfferFold.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64IntStage.Thms

@[expose] public section

/-! # Proofs: literal leaves and flexible cells

* **Union-find under `StoreInvS`.** `find_boundsS`, `find_root`, `find_link` and
  `find_go_of_agree` adapt #9003's `go_desc`/`go_region`. `merge_invS` covers a merge that keeps the
  lower root; the merged root is then the only exception. `set_invS` covers `Store.set` to `T`,
  `make_invS` a fresh root, and `widenS` adjacent regions. `StoreInvS.restrict`, `.drop` and `.mono`
  adjust the exceptions.
* **Steps with flexible operands.** `checkNum_flex`, `checkInt_flex` and `typeBinOp_flex` split
  production `typeBinOp` over the operand types `T`, `.number` and `.int`. `elabAt_binOp_flex` and
  `elabAt_rot_flex` lift these to the dispatcher (the latter through `Methods.elabMethod`).
  `checkWith_flex`, `elabCheckedAt_flex` and `checkValues_flex` cover the checks against `T`,
  which set a flexible root to `T`. `check_settles` gives the invariant after a check.
* **Literals.** `elabAt_int` uses #9141's `elab_int_numeric_stage`, and `elabAt_neg` handles
  `typeUnOp neg`. `elabAt_i64Lit_cast` uses #9048's `i64CastOfferNone`: no lane claims the
  ascription, and `typeConversion` sets the literal's root to `i64` and makes the result cell.
  `kLitAt_i64` identifies the located `i64` literal with `i64LitAt`. `elabAt_kLit` combines these.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt

theorem storeInvS_nil (st : Store) (base : Nat) (T : IValType) :
    StoreInvS st base T [] ↔ StoreInv st base T := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun c w hc h => by simpa using h3 c w hc h⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun c w hc h => Or.inl (h3 c w hc h)⟩

theorem StoreInvS.mono {st : Store} {base : Nat} {T : IValType} {rs rs' : List Cell}
    (h : StoreInvS st base T rs) (hsub : ∀ r ∈ rs, r ∈ rs') : StoreInvS st base T rs' :=
  ⟨h.1, h.2.1, fun c w hc hw => (h.2.2 c w hc hw).imp_right fun ⟨hm, hf⟩ => ⟨hsub c hm, hf⟩⟩

/-- A listed root that holds `T` can be dropped from the exceptions. -/
theorem StoreInvS.drop {st : Store} {base : Nat} {T : IValType} {r : Cell} {rs : List Cell}
    (h : StoreInvS st base T (r :: rs))
    (hr : ∀ w, st.nodes[r]? = some (Node.root w) → w = .valtype T) : StoreInvS st base T rs := by
  refine ⟨h.1, h.2.1, fun c w hc hw => ?_⟩
  rcases h.2.2 c w hc hw with h' | ⟨hm, hf⟩
  · exact Or.inl h'
  · rcases List.mem_cons.1 hm with rfl | hm
    · exact Or.inl (hr w hw)
    · exact Or.inr ⟨hm, hf⟩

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
  have hr := ParamOpTreeElabInt.lt_of_getElem?_some h
  unfold Store.find
  obtain ⟨m, hm⟩ : ∃ m, st.nodes.size = m + 1 := ⟨st.nodes.size - 1, by omega⟩
  rw [hm]; simp only [Store.find.go, h]

/-- One link step of `find`. -/
theorem find_link (st : Store) (hd : StoreDesc st) (c d : Nat)
    (h : st.nodes[c]? = some (Node.link d)) : st.find c = st.find d := by
  have hc := ParamOpTreeElabInt.lt_of_getElem?_some h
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

/-- The empty region of a downward-linked store. -/
theorem invS_empty (st : Store) (T : IValType) (hd : StoreDesc st) :
    StoreInvS st st.nodes.size T [] := by
  refine ⟨hd, fun c d hc h => ?_, fun c w hc h => ?_⟩
  · have := ParamOpTreeElabInt.lt_of_getElem?_some h; omega
  · have := ParamOpTreeElabInt.lt_of_getElem?_some h; omega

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

theorem checkInt_flex (loc : Loc) (c1 c2 : Nat) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (env : ModuleEnv) (σ : State)
    (hta : TorFlex T (σ.store.get c1)) (htb : TorFlex T (σ.store.get c2)) :
    ∃ v, ((checkInt loc c1 c2).run env).run σ =
        .ok ((), { σ with store := σ.store.merge c1 c2 v }) ∧ TorFlex T v ∧
      (σ.store.get c1 = .valtype T ∨ σ.store.get c2 = .valtype T → v = .valtype T) := by
  obtain ⟨typ, al⟩ := T
  simp only at hT
  generalize hA : σ.store.get c1 = A at hta ⊢
  generalize hB : σ.store.get c2 = B at htb ⊢
  rcases hta with rfl | rfl | rfl <;> rcases htb with rfl | rfl | rfl <;>
  rcases hT with rfl | rfl <;>
    simp [checkInt, mergeT, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, getT, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
      MonadLift.monadLift, MonadLiftT.monadLift, ReaderT.bind, StateT.bind, Except.bind, bind,
      pure, ReaderT.pure, StateT.pure, Except.pure, hA, hB, isI32, isI64, isIntVT, FlexInt,
      TorFlex, ReaderT.run, StateT.run] <;>
    exact ⟨_, rfl, by simp⟩

theorem checkNum_flex (loc : Loc) (c1 c2 : Nat) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (env : ModuleEnv) (σ : State)
    (hta : TorFlex T (σ.store.get c1)) (htb : TorFlex T (σ.store.get c2)) :
    ∃ st'', ((checkNum loc c1 c2).run env).run σ = .ok ((), { σ with store := st'' }) ∧
      ((st'' = σ.store ∧ σ.store.get c1 = .valtype T ∧ σ.store.get c2 = .valtype T) ∨
        ∃ v, st'' = σ.store.merge c1 c2 v ∧ TorFlex T v ∧
          (σ.store.get c1 = .valtype T ∨ σ.store.get c2 = .valtype T → v = .valtype T)) := by
  obtain ⟨typ, al⟩ := T
  simp only at hT
  generalize hA : σ.store.get c1 = A at hta ⊢
  generalize hB : σ.store.get c2 = B at htb ⊢
  rcases hta with rfl | rfl | rfl <;> rcases htb with rfl | rfl | rfl <;>
  rcases hT with rfl | rfl <;>
    simp [checkNum, mergeT, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, getT, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
      MonadLift.monadLift, MonadLiftT.monadLift, ReaderT.bind, StateT.bind, Except.bind, bind,
      pure, ReaderT.pure, StateT.pure, Except.pure, hA, hB, isI32, isI64, isIntVT, isFloatVT,
      isF32, isF64, FlexInt, TorFlex, ReaderT.run, StateT.run] <;>
    first
      | exact ⟨_, rfl, Or.inl rfl⟩
      | exact ⟨_, rfl, by simp⟩

theorem typeBinOp_flex (op : Located BinOp) (o : Silmaril.Wasm.IntBinOp)
    (hop : Convert.intBinOp o = some op.desc) (c1 c2 : Nat) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (env : ModuleEnv) (σ : State)
    (hta : TorFlex T (σ.store.get c1)) (htb : TorFlex T (σ.store.get c2)) :
    ∃ st'', ((typeBinOp op c1 c2).run env).run σ = .ok (c1, { σ with store := st'' }) ∧
      ((st'' = σ.store ∧ σ.store.get c1 = .valtype T ∧ σ.store.get c2 = .valtype T) ∨
        ∃ v, st'' = σ.store.merge c1 c2 v ∧ TorFlex T v ∧
          (σ.store.get c1 = .valtype T ∨ σ.store.get c2 = .valtype T → v = .valtype T)) := by
  have hna : (σ.store.get c1).isAbstract = false := by
    rcases hta with h | h | h <;> simp [h, InferredType.isAbstract]
  have hnb : (σ.store.get c2).isAbstract = false := by
    rcases htb with h | h | h <;> simp [h, InferredType.isAbstract]
  have hN := checkNum_flex op.loc c1 c2 T hT env σ hta htb
  have hI := checkInt_flex op.loc c1 c2 T hT env σ hta htb
  simp only [ReaderT.run, StateT.run] at hN hI
  obtain ⟨odesc, oloc⟩ := op
  simp only at hop hN hI
  cases o <;> simp [Convert.intBinOp] at hop <;> subst hop <;>
    simp only [typeBinOp, getT, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
      pure, ReaderT.pure, StateT.pure, Except.pure, hna, hnb, Bool.false_and, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, ReaderT.run, StateT.run]
  all_goals first
    | (obtain ⟨st'', h, hP⟩ := hN; rw [h]; exact ⟨st'', rfl, hP⟩)
    | (obtain ⟨v, h, hP⟩ := hI; rw [h]; exact ⟨_, rfl, Or.inr ⟨v, rfl, hP⟩⟩)

/-- **An infix operator on operands typed `T` or flexible.** -/
theorem elabAt_binOp_flex (cfg : Config) (n : Nat) (op : Located BinOp) (a b : Instr Loc)
    (info : Loc) (hints : Hints) (env : ModuleEnv) (s s1 s2 : State) (a' b' : TypedInstr)
    (ca cb : Nat) (T : IValType) (o : Silmaril.Wasm.IntBinOp)
    (hop : Convert.intBinOp o = some op.desc) (hT : T.typ = .i32 ∨ T.typ = .i64)
    (ha : ((elabAt cfg n a).run env).run s = .ok (a', s1)) (hca : a'.info.cells = #[ca])
    (hb : ((elabAt cfg n b).run env).run s1 = .ok (b', s2)) (hcb : b'.info.cells = #[cb])
    (hta : TorFlex T (s2.store.get ca)) (htb : TorFlex T (s2.store.get cb)) :
    ∃ st'', ((elabAt cfg (n + 1) (.mk (.binOp op a b) info hints)).run env).run s =
        .ok (.mk (.binOp op a' b') (annot #[ca] info) hints, { s2 with store := st'' }) ∧
      ((st'' = s2.store ∧ s2.store.get ca = .valtype T ∧ s2.store.get cb = .valtype T) ∨
        ∃ v, st'' = s2.store.merge ca cb v ∧ TorFlex T v ∧
          (s2.store.get ca = .valtype T ∨ s2.store.get cb = .valtype T → v = .valtype T)) := by
  obtain ⟨st'', htb', hP⟩ := typeBinOp_flex op o hop ca cb T hT env s2 hta htb
  refine ⟨st'', ?_, hP⟩
  simp only [ReaderT.run, StateT.run] at ha hb htb'
  have hone : ∀ (x : TypedInstr) (c : Nat) (σ : State), x.info.cells = #[c] →
      one x env σ = .ok (c, σ) := by
    intro x c σ hx; simp only [one, hx]; rfl
  obtain ⟨odesc, oloc⟩ := op
  simp only at hop htb'
  simp only [elabAt, elabDescWith, Instr.desc, Instr.info, Instr.hints, ReaderT.run, StateT.run,
    bind, ReaderT.bind, StateT.bind, Except.bind, ha, hb, hone _ _ _ hca, hone _ _ _ hcb, getT,
    get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, pure, ReaderT.pure, StateT.pure, Except.pure]
  cases o <;> simp [Convert.intBinOp] at hop <;> subst hop <;>
    simp only [ReaderT.bind, bind, StateT.bind, Except.bind, htb', annot, ReaderT.pure, pure,
      StateT.pure, Except.pure]

/-- The control lane declines a method call. -/
theorem control_decline_method (h : Hooks) (ia ib : Instr Loc) (m : Ident) (finfo : Loc)
    (fhints : Hints) (info : Loc) (hints : Hints) (env : ModuleEnv) (s : State) :
    ((Control.lane.run h (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints)).run
      env).run s = .ok (none, s) := rfl

/-- **A rotation on operands typed `T` or flexible**: the cells are merged by `checkInt`. -/
theorem elabAt_rot_flex (fr : List (String × String × Bool)) (n : Nat) (ia ib : Instr Loc)
    (m : Ident) (finfo : Loc) (fhints : Hints) (info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 : State) (a' b' : TypedInstr) (ca cb : Nat) (T : IValType)
    (hm : m.desc = "rotl" ∨ m.desc = "rotr") (hT : T.typ = .i32 ∨ T.typ = .i64)
    (ha : ((elabAt (configWith fr false) n ia).run env).run s = .ok (a', s1))
    (hca : a'.info.cells = #[ca]) (hta1 : TorFlex T (s1.store.get ca))
    (hb : ((elabAt (configWith fr false) n ib).run env).run s1 = .ok (b', s2))
    (hcb : b'.info.cells = #[cb])
    (hta : TorFlex T (s2.store.get ca)) (htb : TorFlex T (s2.store.get cb)) :
    ∃ v, ((elabAt (configWith fr false) (n + 1)
        (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints)).run env).run s =
      .ok (.mk (.call (.mk (.structGet a' m) ⟨#[], finfo⟩ {}) [b']) ⟨#[ca], finfo⟩ {},
        { s2 with store := s2.store.merge ca cb v }) ∧ TorFlex T v ∧
      (s2.store.get ca = .valtype T ∨ s2.store.get cb = .valtype T → v = .valtype T) := by
  obtain ⟨v, hI, hv⟩ := checkInt_flex m.loc ca cb T hT env s2 hta htb
  refine ⟨v, ?_, hv⟩
  have hcfg : (configWith fr false).lanes = [Control.lane, Methods.lane, Memory.lane, Simd.lane,
      GC.lane false, Handlers.laneWith (customDescriptors := false), Calls.laneWith fr] := rfl
  have ha' : (((hooksOf (configWith fr false) (elabAt (configWith fr false) n)
      (elabCheckedAt (configWith fr false) n)).elabInstr ia).run env).run s = .ok (a', s1) := ha
  have hb' : (((hooksOf (configWith fr false) (elabAt (configWith fr false) n)
      (elabCheckedAt (configWith fr false) n)).elabInstr ib).run env).run s1 = .ok (b', s2) := hb
  generalize hh : hooksOf (configWith fr false) (elabAt (configWith fr false) n)
    (elabCheckedAt (configWith fr false) n) = h at ha' hb'
  have h1 := control_decline_method h ia ib m finfo fhints info hints env s
  simp only [ReaderT.run, StateT.run] at h1 ha' hb' hI
  have hone : ∀ (x : TypedInstr) (c : Nat) (σ : State), x.info.cells = #[c] →
      one x env σ = .ok (c, σ) := by
    intro x c σ hx; simp only [one, hx]; rfl
  have hnr : ∀ w, TorFlex T w → Methods.isRefT w = false := by
    intro w hw
    obtain ⟨typ, al⟩ := T
    simp only at hT
    rcases hw with rfl | rfl | rfl <;> rcases hT with rfl | rfl <;> rfl
  have hna : ∀ w, TorFlex T w → w.isAbstract = false := by
    intro w hw; rcases hw with rfl | rfl | rfl <;> rfl
  have hbin : ("rotl" ∈ ["rotl", "rotr", "min", "max", "copysign"]) ∧
      ("rotr" ∈ ["rotl", "rotr", "min", "max", "copysign"]) := by decide
  have hun : ("rotl" ∉ ["clz", "ctz", "popcnt", "extend8_s", "extend16_s", "abs", "ceil", "floor",
      "trunc", "nearest", "sqrt", "to_bits", "from_bits"]) ∧ ("rotr" ∉ ["clz", "ctz", "popcnt",
      "extend8_s", "extend16_s", "abs", "ceil", "floor", "trunc", "nearest", "sqrt", "to_bits",
      "from_bits"]) := by decide
  simp only [elabAt, elabDescWith, Instr.desc, hcfg, hh, List.forIn_cons, bind, ReaderT.bind,
    StateT.bind, Except.bind, ReaderT.run, StateT.run, h1, pure, ReaderT.pure, StateT.pure,
    Except.pure]
  simp only [Methods.lane, Methods.elabLane, Methods.elabMethod, Instr.desc]
  rcases hm with hm | hm <;>
  simp [hm, ha', hb', hone _ _ _ hca, hone _ _ _ hcb, getT, hnr _ hta1, hna _ hta, hna _ htb,
    hI, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, ReaderT.pure, StateT.pure, Except.pure, List.mapM_cons, List.mapM_nil, liftM,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift, hbin, hun]

theorem checkWith_flex (h : Hooks) (loc : Loc) (c : Nat) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (env : ModuleEnv) (σ : State)
    (hc : FlexInt (σ.store.get c)) :
    ((checkWith h loc c T).run env).run σ =
      .ok ((), { σ with store := σ.store.set c (.valtype T) }) := by
  rcases T with ⟨tt, ta⟩
  simp only at hT
  rcases hc with hc | hc <;> rcases hT with rfl | rfl <;>
  simp [checkWith, check, getT, hc, setT, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, ReaderT.run, StateT.run]

/-- Check position, given what the final check does. -/
theorem elabCheckedAt_of (fr : List (String × String × Bool)) (n : Nat) (T : IValType)
    (x : Instr Loc) (env : ModuleEnv) (s s' s'' : State) (x' : TypedInstr) (c : Nat)
    (hck : ∀ h, ∀ ck ∈ (configWith fr false).checked, ((ck h T x).run env).run s = .ok (none, s))
    (hx : ((elabAt (configWith fr false) n x).run env).run s = .ok (x', s'))
    (hc : x'.info.cells = #[c])
    (hw : ∀ h, ((checkWith h x.info c T).run env).run s' = .ok ((), s'')) :
    ((elabCheckedAt (configWith fr false) (n + 1) T x).run env).run s = .ok (x', s'') := by
  have hcfg : (configWith fr false).checked =
      [Control.checked, GC.checkedMode false, Handlers.checked] := rfl
  generalize hh : hooksOf (configWith fr false) (elabAt (configWith fr false) n)
    (elabCheckedAt (configWith fr false) n) = h
  have h1 := hck h Control.checked (by simp [hcfg])
  have h2 := hck h (GC.checkedMode false) (by simp [hcfg])
  have h3 := hck h Handlers.checked (by simp [hcfg])
  have hw := hw h
  simp only [ReaderT.run, StateT.run] at h1 h2 h3 hx hw
  have hone : ((one x').run env).run s' = .ok (c, s') := by
    simp only [one, hc]; rfl
  simp only [ReaderT.run, StateT.run] at hone
  simp only [elabCheckedAt, elabCheckedDescWith, hcfg, hh, List.forIn_cons, List.forIn_nil, bind,
    ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run, h1, h2, h3, pure,
    ReaderT.pure, StateT.pure, Except.pure]
  rw [← hh] at hw ⊢
  simp only [hooksOf] at hw ⊢
  simp only [hx, hone, hw]

/-- **Check position on an operand typed `T` or flexible**: a flexible cell is set to `T`. -/
theorem elabCheckedAt_flex (fr : List (String × String × Bool)) (n : Nat) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (x : Instr Loc) (env : ModuleEnv) (s s' : State)
    (x' : TypedInstr) (c : Nat) (hx0 : KCallArg x.desc)
    (hx : ((elabAt (configWith fr false) n x).run env).run s = .ok (x', s'))
    (hc : x'.info.cells = #[c]) (ht : TorFlex T (s'.store.get c)) :
    ((elabCheckedAt (configWith fr false) (n + 1) T x).run env).run s =
      .ok (x', { s' with store := if s'.store.get c = .valtype T then s'.store
                                  else s'.store.set c (.valtype T) }) := by
  have hck : ∀ h, ∀ ck ∈ (configWith fr false).checked,
      ((ck h T x).run env).run s = .ok (none, s) := by
    intro h
    rcases x with ⟨d, i, hs⟩
    exact checked_decline fr h T d i hs env s hx0
  apply elabCheckedAt_of fr n T x env s s' _ x' c hck hx hc
  intro h
  rcases ht with ht | ht
  · simp only [ht, ↓reduceIte]
    exact Param.KTreesCallElab.checkWith_settled h x.info c T hT env s' ht
  · have hne : s'.store.get c ≠ .valtype T := by
      rcases ht with ht | ht <;> rw [ht] <;> simp
    simp only [hne, ↓reduceIte]; exact checkWith_flex h x.info c T hT env s' ht

/-- A flexible integer literal cell. -/
theorem elabAt_int (cfg : Config) (n : Nat) (s : String) (info : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (v : InferredType)
    (ht : Literal.intType s = v) (hv : v = .number ∨ v = .largeInt) :
    ((elabAt cfg (n + 1) (.mk (.int s) info hints)).run env).run st =
      .ok (.mk (.int s) ⟨#[st.store.nodes.size], info⟩ hints,
        { st with store := (st.store.make v).2 }) :=
  elab_int_numeric_stage cfg _ _ s info hints env st v ht hv

theorem elabAt_neg (cfg : Config) (n : Nat) (op : Located UnOp) (a : Instr Loc) (info : Loc)
    (hints : Hints) (env : ModuleEnv) (s s1 : State) (a' : TypedInstr) (c : Nat)
    (hop : op.desc = .neg)
    (ha : ((elabAt cfg n a).run env).run s = .ok (a', s1)) (hc : a'.info.cells = #[c])
    (hv : s1.store.get c = .number ∨ s1.store.get c = .largeInt) :
    ((elabAt cfg (n + 1) (.mk (.unOp op a) info hints)).run env).run s =
      .ok (.mk (.unOp op a') ⟨#[c], info⟩ hints, s1) := by
  simp only [ReaderT.run, StateT.run] at ha
  have hone : one a' env s1 = .ok (c, s1) := by simp only [one, hc]; rfl
  rcases op with ⟨od, ol⟩
  simp only at hop; subst hop
  rcases hv with hv | hv <;>
  simp [elabAt, elabDescWith, Instr.desc, Instr.info, ha, hone, typeUnOp, getT, hv, bind,
    ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, annot, ReaderT.run, StateT.run, Instr.hints]

theorem resolveValType_i64 (loc : Loc) (env : ModuleEnv) (s : State) :
    resolveValType loc .i64 env s = .ok (i64, s) := by
  simp [resolveValType, resolveValType.go, read, readThe, MonadReaderOf.read,
    MonadReader.read, ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, i64]

theorem elabAt_i64Lit_cast (fr : List (String × String × Bool)) (n : Nat) (b : BitVec 64)
    (lo lop li lc : Loc) (env : ModuleEnv) (s s1 : State) (v' : TypedInstr) (c : Nat)
    (hv : ((elabAt (configWith fr false) n (intLitAt64 b lo lop li)).run env).run s = .ok (v', s1))
    (hc : v'.info.cells = #[c])
    (ht : s1.store.get c = .number ∨ s1.store.get c = .largeInt) :
    ((elabAt (configWith fr false) (n + 1) (i64LitAt b lo lop li lc)).run env).run s =
      .ok (.mk (.cast v' (.ascribed .i64)) ⟨#[s1.store.nodes.size], lc⟩ {},
        { s1 with store := ((s1.store.set c (.valtype i64)).make (.valtype i64)).2 }) := by
  have hoff := i64CastOfferNone fr (elabAt (configWith fr false) n)
    (elabCheckedAt (configWith fr false) n) env s b lo lop li lc
  simp only [ReaderT.run, StateT.run] at hv hoff
  have hone : one v' env s1 = .ok (c, s1) := by simp only [one, hc]; rfl
  have hsz : (s1.store.set c (.valtype i64)).nodes.size = s1.store.nodes.size := by
    simp only [Store.set]; split <;> simp
  simp only [elabAt, elabDescWith, i64LitAt, Instr.desc, Instr.info, Instr.hints]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run]
  rw [show (i64LitAt b lo lop li lc) = .mk (.cast (intLitAt64 b lo lop li) (.ascribed .i64)) lc {}
    from rfl] at hoff
  erw [hoff]
  simp only [typeConversion, check, resolveValType_i64, hv, hone, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  simp only [i64] at hsz
  rcases ht with ht | ht <;>
  simp [getT, ht, setT, i64, fresh, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify,
    get, getThe, MonadStateOf.get, StateT.get, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, annot, Store.make, hsz]

theorem Int.natAbs_eq_toNat_neg_of_neg_aux {z : Int} (h : z < 0) :
    toString z.natAbs = toString (-z).toNat := by
  congr 1; omega

theorem Int.natAbs_eq_toNat_of_nonneg_aux {z : Int} (h : ¬ z < 0) :
    toString z.natAbs = toString z.toNat := by
  congr 1; omega

theorem kLitAt_i64 (b : BitVec 64) (lo lop li lc : Loc) :
    kLitAt .i64 b lo lop li lc = i64LitAt b lo lop li lc := by
  simp only [kLitAt, i64LitAt, intLitAt64, litCoreAt]
  by_cases h : b.toInt < 0
  · simp only [h, ↓reduceIte]
    split
    · congr 5; exact congrArg InstrDesc.int (Int.natAbs_eq_toNat_neg_of_neg_aux ‹_›)
    · contradiction
  · simp only [h, ↓reduceIte]
    split
    · contradiction
    · congr 3; exact congrArg InstrDesc.int (Int.natAbs_eq_toNat_of_nonneg_aux ‹_›)

/-- Setting a fresh root replaces its value. -/
theorem set_make_new (st : Store) (v w : InferredType) :
    (st.make v).2.set st.nodes.size w = (st.make w).2 := by
  have hf : (st.make v).2.find st.nodes.size = st.nodes.size :=
    find_root _ _ v (by simp [Store.make])
  simp only [Store.set, hf]
  simp only [Store.make, Array.set!_eq_setIfInBounds, Array.size_push, Nat.lt_succ_self,
    ↓reduceIte]
  congr 1
  simp [Array.setIfInBounds_def, Array.set_push]

theorem get_make_size (st : Store) (v : InferredType) :
    (st.make v).2.get st.nodes.size = v := get_make_new st v

theorem make_size (st : Store) (v : InferredType) :
    (st.make v).2.nodes.size = st.nodes.size + 1 := by simp [Store.make]

theorem make_find_new (st : Store) (v : InferredType) :
    (st.make v).2.find st.nodes.size = st.nodes.size :=
  find_root _ _ v (by simp [Store.make])

theorem i32_mag_le (b : BitVec 32) : b.toInt.natAbs ≤ 0xFFFFFFFF := by
  have h1 := BitVec.le_toInt (x := b)
  have h2 := BitVec.toInt_lt (x := b)
  omega

theorem i64_intType (z : Int) (h : z.natAbs < 2 ^ 64) :
    Literal.intType (toString z.natAbs) = .number ∨
      Literal.intType (toString z.natAbs) = .largeInt := by
  unfold Literal.intType
  rw [Literal.int64_repr h]
  simp only
  split <;> simp

theorem elabAt_kLit64 (fr : List (String × String × Bool)) (n : Nat) (b : BitVec 64)
    (lo lop li lc : Loc) (hn : litDepth .i64 b ≤ n) (env : ModuleEnv)
    (s : State) (hds : StoreDesc s.store) :
    ∃ st', ((elabAt (configWith fr false) (n + 1) (kLitAt .i64 b lo lop li lc)).run env).run s =
        .ok (litTypedOf (kLitAt .i64 b lo lop li lc) s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + litCells .i64 ∧
      StoreInvS st' s.store.nodes.size (kVal .i64)
        [st'.find (s.store.nodes.size + litCells .i64 - 1)] ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? := by
  have hw : @BitVec.toInt (Silmaril.Wasm.IntType.width .i64) b = @BitVec.toInt 64 b := rfl
  have hn' : (if @BitVec.toInt 64 b < 0 then 2 else 1) ≤ n := by
    simp only [litDepth] at hn; rw [hw] at hn; exact hn
  clear hn
  rw [kLitAt_i64]
  have h1 := BitVec.le_toInt (x := b)
  have h2 := BitVec.toInt_lt (x := b)
  have hmag : b.toInt.natAbs < 2 ^ 64 := by omega
  obtain ⟨v, hv, hv'⟩ : ∃ v, Literal.intType (toString b.toInt.natAbs) = v ∧
      (v = .number ∨ v = .largeInt) := ⟨_, rfl, i64_intType _ hmag⟩
  let T : IValType := kVal .i64
  have hT : T = i64 := rfl
  refine ⟨((s.store.make (.valtype T)).2.make (.valtype T)).2, ?_, ?_, ?_, fun i hi => ?_⟩
  ·
    have hcore : ((elabAt (configWith fr false) n (intLitAt64 b lo lop li)).run env).run s =
        .ok (litTypedOf (intLitAt64 b lo lop li) s.store.nodes.size,
          { s with store := (s.store.make v).2 }) := by
      simp only [intLitAt64]
      split
      · rename_i hneg
        simp only [hneg, ↓reduceIte] at hn'
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
        have e : (-b.toInt).toNat = b.toInt.natAbs := by omega
        rw [e]
        have hi := elabAt_int (configWith fr false) m (toString b.toInt.natAbs) li {} env s _ hv
          hv'
        rw [elabAt_neg (configWith fr false) (m + 1) ⟨.neg, lop⟩ _ lo {} env s _ _ _ rfl hi rfl
          (by simp only [get_make_size]; exact hv')]
        rfl
      · rename_i hneg
        simp only [hneg, ↓reduceIte] at hn'
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have e : b.toInt.toNat = b.toInt.natAbs := by omega
        rw [e, elabAt_int (configWith fr false) m _ lo {} env s _ hv hv']
        rfl
    have hcell : (litTypedOf (intLitAt64 b lo lop li) s.store.nodes.size).info.cells =
        #[s.store.nodes.size] := by
      simp only [intLitAt64]; split <;> rfl
    rw [elabAt_i64Lit_cast fr n b lo lop li lc env s _ _ _ hcore hcell
      (by simp only [get_make_size]; exact hv')]
    simp only [set_make_new, make_size]
    by_cases hneg : b.toInt < 0 <;>
      simp only [i64LitAt, intLitAt64, hneg, ↓reduceIte, litTypedOf] <;> rfl
  · simp [make_size, litCells]
  · have h0 := invS_empty s.store T hds
    have h1 := make_invS _ _ T [] h0 (.valtype T) (Or.inl rfl)
    have h2 := make_invS _ _ T _ h1 (.valtype T) (Or.inl rfl)
    have hdrop : StoreInvS ((s.store.make (.valtype T)).2.make (.valtype T)).2
        s.store.nodes.size T [] := by
      refine ⟨h2.1, h2.2.1, fun c w hc hw => ?_⟩
      rcases h2.2.2 c w hc hw with h | ⟨hm, hf⟩
      · exact Or.inl h
      · exfalso
        have hT' : w = .valtype T := by
          have hlt := ParamOpTreeElabInt.lt_of_getElem?_some hw
          simp only [Store.make, Array.size_push] at hlt hw
          have : c = s.store.nodes.size ∨ c = s.store.nodes.size + 1 := by omega
          rcases this with rfl | rfl <;>
            simp [Array.getElem?_push, Array.getElem_push] at hw <;> exact hw.symm
        subst hT'
        rcases hf with h | h <;> cases h
    exact StoreInvS.mono hdrop (by simp)
  · simp [Store.make, Array.getElem?_push, hi, Nat.ne_of_lt hi,
      Nat.ne_of_lt (Nat.lt_succ_of_lt hi)]


/-- **A literal leaf.** An `i32` literal makes one flexible cell, the exception. An `i64` literal
makes two cells, both `i64`. -/
theorem elabAt_kLit (fr : List (String × String × Bool)) (n : Nat) (t : Silmaril.Wasm.IntType)
    (b : BitVec t.width) (lo lop li lc : Loc) (hn : litDepth t b ≤ n) (env : ModuleEnv)
    (s : State) (hds : StoreDesc s.store) :
    ∃ st', ((elabAt (configWith fr false) (n + 1) (kLitAt t b lo lop li lc)).run env).run s =
        .ok (litTypedOf (kLitAt t b lo lop li lc) s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + litCells t ∧
      StoreInvS st' s.store.nodes.size (kVal t) [st'.find (s.store.nodes.size + litCells t - 1)] ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? := by
  cases t with
  | i32 =>
    have hv : Literal.intType (toString b.toInt.natAbs) = .number :=
      Literal.intType_toString_of_le_i32 (i32_mag_le b)
    refine ⟨(s.store.make .number).2, ?_, make_size _ _, ?_, fun i hi => ?_⟩
    · simp only [kLitAt, litCoreAt]
      split
      · rename_i hneg
        simp only [litDepth, hneg, ↓reduceIte] at hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hi := elabAt_int (configWith fr false) m (toString b.toInt.natAbs) li {} env s _ hv
          (Or.inl rfl)
        rw [elabAt_neg (configWith fr false) (m + 1) ⟨.neg, lop⟩ _ lo {} env s _ _ _ rfl hi rfl
          (Or.inl (get_make_new _ _))]
        rfl
      · rw [elabAt_int (configWith fr false) n _ lo {} env s _ hv (Or.inl rfl)]
        rfl
    · have h := make_invS s.store s.store.nodes.size (kVal .i32) [] (invS_empty _ _ hds) .number
        (Or.inr (Or.inl rfl))
      simp only [litCells, Nat.add_sub_cancel, make_find_new]
      exact h
    · simp only [Store.make]; rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
  | i64 => exact elabAt_kLit64 fr n b lo lop li lc hn env s hds

/-- The function end's check on a flexible value: the value's root is set to `T`. -/
theorem checkValues_flex (h : Hooks) (loc : Loc) (v r : Nat) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (env : ModuleEnv) (s : State)
    (hr : s.store.get r = .valtype T) (hv : FlexInt (s.store.get v)) :
    ((checkValues h loc #[v] #[r]).run env).run s =
      .ok ((), { s with store := s.store.set v (.valtype T) }) := by
  have hw := checkWith_flex h loc v T hT env s hv
  simp only [ReaderT.run, StateT.run] at hw
  simp [checkValues, getT, hr, hw, forIn, ForIn.forIn, bind, ReaderT.bind, StateT.bind,
    Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure,
    Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, ReaderT.run,
    StateT.run]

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

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab
