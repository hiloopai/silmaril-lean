module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Typing.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-! # Proofs: the full elaborator's synthesis invariant on the scalar subprofile

See `Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Typing.Thms` for the statements.

* `UF`: the union-find store.
  - `root_within`: `find` reaches a root within the store's size, by a pigeonhole argument on
    the walk.
  - `make_get_old`/`make_get_new`: a fresh cell does not disturb settled cells.
  - `merge_get`: after a merge, a cell of either merged class reads the new value, and every
    other settled cell keeps its value.
* The typing functions on settled scalar cells: `checkNum`, `checkInt`, `checkFloat`,
  `typeBinOp`, `typeUnOp`.
* `elab_scalar`: by induction on fuel, `Elab.elabAt` builds a `Settled` tree and a framing
  store.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Proofs

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Fragment
open Silmaril.Wasm.Wax.Full.Elab

namespace UF

/-- One step of `find`: follow a link, stay at a root. -/
def step (s : Store) (c : Cell) : Cell :=
  match s.nodes[c]? with
  | some (.link d) => d
  | _ => c

def IsRoot (s : Store) (c : Cell) : Prop := ∃ v, s.nodes[c]? = some (.root v)

theorem step_root {s : Store} {c : Cell} (h : IsRoot s c) : step s c = c := by
  obtain ⟨v, hv⟩ := h; simp [step, hv]

theorem go_eq_iter (s : Store) : ∀ n c, Store.find.go s n c = (step s)^[n] c
  | 0, c => rfl
  | n + 1, c => by
    simp only [Store.find.go, Function.iterate_succ, Function.comp]
    cases h : s.nodes[c]? with
    | none =>
      have hs : step s c = c := by simp [step, h]
      simp [hs, Function.iterate_fixed hs]
    | some nd =>
      cases nd with
      | link d => simp [step, h, go_eq_iter s n]
      | root v =>
        have hs : step s c = c := by simp [step, h]
        simp [hs, Function.iterate_fixed hs]

theorem iter_root_stable {s : Store} {x : Cell} {n : Nat} (h : IsRoot s ((step s)^[n] x)) :
    ∀ m, (step s)^[n + m] x = (step s)^[n] x
  | 0 => rfl
  | m + 1 => by
    rw [← Nat.add_assoc, Function.iterate_succ_apply', iter_root_stable h m, step_root h]

theorem lt_of_some {s : Store} {c : Cell} {nd : Node} (h : s.nodes[c]? = some nd) :
    c < s.nodes.size := by
  by_contra hc
  rw [Array.getElem?_eq_none (Nat.le_of_not_lt hc)] at h; cases h

/-- **A root is reached within `size - 1` links** (the pigeonhole argument behind `find`'s
fuel). -/
theorem root_within (s : Store) (x : Cell) (k : Nat) (hk : IsRoot s ((step s)^[k] x)) :
    ∃ j, j < s.nodes.size ∧ IsRoot s ((step s)^[j] x) := by
  classical
  let p : ℕ → Prop := fun j => IsRoot s ((step s)^[j] x)
  have hex : ∃ j, p j := ⟨k, hk⟩
  obtain ⟨j, hj, hmin⟩ : ∃ j, p j ∧ ∀ i < j, ¬ p i :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  refine ⟨j, ?_, hj⟩
  by_contra hN'
  have hN := Nat.le_of_not_lt hN'
  set N := s.nodes.size
  -- every visited cell before `j` is a link
  have hlink : ∀ i < j, ∃ d, s.nodes[(step s)^[i] x]? = some (.link d) := by
    intro i hi
    have hnr := hmin i hi
    cases h : s.nodes[(step s)^[i] x]? with
    | none =>
      exfalso
      have hs : step s ((step s)^[i] x) = (step s)^[i] x := by simp [step, h]
      have : (step s)^[j] x = (step s)^[i] x := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hi
        rw [ht, show i + t + 1 = (t + 1) + i by omega, Function.iterate_add_apply,
          Function.iterate_fixed hs]
      obtain ⟨v, hv⟩ := hj
      rw [this, h] at hv; cases hv
    | some nd =>
      cases nd with
      | link d => exact ⟨d, rfl⟩
      | root v => exact absurd ⟨v, h⟩ hnr
  -- the first `N + 1` visited cells are valid and distinct
  have hvalid : ∀ i ≤ N, (step s)^[i] x < N := by
    intro i hi
    rcases Nat.lt_or_ge i j with h | h
    · obtain ⟨d, hd⟩ := hlink i h; exact lt_of_some hd
    · have : i = j := by omega
      subst this; obtain ⟨v, hv⟩ := hj; exact lt_of_some hv
  have hinj : ∀ a ≤ N, ∀ b ≤ N, (step s)^[a] x = (step s)^[b] x → a = b := by
    intro a ha b hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (Ne.symm hne) (by omega)
    -- the walk is periodic from `a` with period `b - a`, so `j` would repeat an earlier link
    have hper : ∀ t, (step s)^[a + t] x = (step s)^[b + t] x := by
      intro t
      rw [Nat.add_comm a t, Nat.add_comm b t, Function.iterate_add_apply,
        Function.iterate_add_apply, hab]
    have hjb : b ≤ j := by omega
    have := hper (j - b)
    rw [show b + (j - b) = j by omega] at this
    have hlt' : a + (j - b) < j := by omega
    obtain ⟨d, hd⟩ := hlink _ hlt'
    obtain ⟨v, hv⟩ := hj
    rw [this, hv] at hd; cases hd
  have := Finset.card_le_card_of_injOn (fun i => (step s)^[i] x) (s := Finset.range (N + 1))
    (t := Finset.range N)
    (by intro i hi; simp only [Finset.coe_range, Set.mem_Iio] at hi ⊢; exact hvalid i (by omega))
    (by intro a ha b hb hab; simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        exact hinj a (by omega) b (by omega) hab)
  simp only [Finset.card_range] at this
  omega

theorem find_eq {s : Store} {x : Cell} {j : Nat} (h : IsRoot s ((step s)^[j] x))
    (hj : j ≤ s.nodes.size) : s.find x = (step s)^[j] x := by
  rw [Store.find, go_eq_iter]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hj
  rw [ht, iter_root_stable h]

/-- `x` reaches the root `r`, holding `v`, within the store's size. -/
def Reaches (s : Store) (x r : Cell) (v : InferredType) : Prop :=
  ∃ j, j < s.nodes.size ∧ (step s)^[j] x = r ∧ s.nodes[r]? = some (.root v)

theorem Reaches.find {s : Store} {x r : Cell} {v : InferredType} (h : Reaches s x r v) :
    s.find x = r := by
  obtain ⟨j, hj, rfl, hr⟩ := h
  exact find_eq ⟨v, hr⟩ (by omega)

theorem Reaches.get {s : Store} {x r : Cell} {v : InferredType} (h : Reaches s x r v) :
    s.get x = v := by
  have hf := h.find
  obtain ⟨j, -, rfl, hr⟩ := h
  simp [Store.get, hf, hr]

theorem reaches_of_get {s : Store} {x : Cell} {v : InferredType} (h : s.get x = v)
    (hv : v ≠ .error) : Reaches s x (s.find x) v := by
  have hr : s.nodes[s.find x]? = some (.root v) := by
    unfold Store.get at h
    split at h
    · next w hw => subst h; exact hw
    · exact absurd h.symm hv
  have hroot : IsRoot s ((step s)^[s.nodes.size] x) := by
    rw [Store.find, go_eq_iter] at hr; exact ⟨v, hr⟩
  obtain ⟨j, hj, hjr⟩ := root_within s x _ hroot
  have hf := find_eq hjr (by omega)
  exact ⟨j, hj, hf.symm, hr⟩

/-- The first arrival: before reaching its root, the walk from `x` crosses only links. -/
theorem reaches_links {s : Store} {x r : Cell} {w : InferredType} (h : Reaches s x r w) :
    ∃ j, j < s.nodes.size ∧ (step s)^[j] x = r ∧
      ∀ i < j, ∃ d, s.nodes[(step s)^[i] x]? = some (.link d) := by
  classical
  obtain ⟨k, hk, hkr, hr⟩ := h
  have hex : ∃ j, (step s)^[j] x = r := ⟨k, hkr⟩
  obtain ⟨j, hj, hmin, hjk⟩ : ∃ j, (step s)^[j] x = r ∧ (∀ i < j, (step s)^[i] x ≠ r) ∧ j ≤ k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi, Nat.find_min' hex hkr⟩
  refine ⟨j, lt_of_le_of_lt hjk hk, hj, fun i hi => ?_⟩
  cases hc : s.nodes[(step s)^[i] x]? with
  | none =>
    exfalso
    have hs : step s ((step s)^[i] x) = (step s)^[i] x := by simp [step, hc]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hi
    have : (step s)^[j] x = (step s)^[i] x := by
      rw [ht, show i + t + 1 = (t + 1) + i by omega, Function.iterate_add_apply,
        Function.iterate_fixed hs]
    exact hmin i hi (this ▸ hj)
  | some nd =>
    cases nd with
    | link d => exact ⟨d, rfl⟩
    | root u =>
      exfalso
      have hs : step s ((step s)^[i] x) = (step s)^[i] x := step_root ⟨u, hc⟩
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hi
      have : (step s)^[j] x = (step s)^[i] x := by
        rw [ht, show i + t + 1 = (t + 1) + i by omega, Function.iterate_add_apply,
          Function.iterate_fixed hs]
      exact hmin i hi (this ▸ hj)

/-- Two stores whose steps agree along a path have the same path. -/
theorem iter_congr {s s' : Store} {x : Cell} :
    ∀ j, (∀ i < j, step s' ((step s)^[i] x) = step s ((step s)^[i] x)) →
      (step s')^[j] x = (step s)^[j] x
  | 0, _ => rfl
  | j + 1, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iter_congr j (fun i hi => h i (by omega)), h j (by omega)]

theorem get_of_root {s : Store} {x : Cell} {j : Nat} {v : InferredType}
    (h : s.nodes[(step s)^[j] x]? = some (.root v)) (hj : j ≤ s.nodes.size) : s.get x = v := by
  simp [Store.get, find_eq ⟨v, h⟩ hj, h]

/-- `make` keeps every settled cell's value. -/
theorem make_get_old {s : Store} {x : Cell} {w v : InferredType} (hx : s.get x = w)
    (hw : w ≠ .error) : (s.make v).2.get x = w := by
  obtain ⟨j, hj, hjr, hlinks⟩ := reaches_links (reaches_of_get hx hw)
  obtain ⟨-, -, -, hr⟩ := reaches_of_get hx hw
  have hsz : (s.make v).2.nodes.size = s.nodes.size + 1 := by simp [Store.make]
  have hget : ∀ c, c < s.nodes.size → (s.make v).2.nodes[c]? = s.nodes[c]? := by
    intro c hc; simp [Store.make, Array.getElem?_push, show c ≠ s.nodes.size by omega]
  have hpath : (step (s.make v).2)^[j] x = (step s)^[j] x := by
    refine iter_congr j fun i hi => ?_
    obtain ⟨d, hd⟩ := hlinks i hi
    simp [step, hget _ (lt_of_some hd), hd]
  have hrv : (s.make v).2.nodes[(step (s.make v).2)^[j] x]? = some (.root w) := by
    rw [hpath, hjr, hget _ (lt_of_some hr), hr]
  exact get_of_root hrv (by omega)

theorem make_get_new (s : Store) (v : InferredType) : (s.make v).2.get (s.make v).1 = v := by
  have h : (s.make v).2.nodes[(step (s.make v).2)^[0] (s.make v).1]? = some (.root v) := by
    simp [Store.make]
  exact get_of_root h (by omega)

theorem find_root {s : Store} {c : Cell} {v : InferredType} (h : s.nodes[c]? = some (.root v)) :
    s.find c = c := by
  simpa using find_eq (s := s) (x := c) (j := 0) ⟨v, h⟩ (by omega)

/-- The nodes after merging two settled classes. -/
theorem merge_nodes {s : Store} {a b : Cell} {va vb v : InferredType}
    (hra : s.nodes[s.find a]? = some (.root va)) (hrb : s.nodes[s.find b]? = some (.root vb))
    (c : Cell) :
    (s.merge a b v).nodes[c]? =
      if c = s.find a then some (.root v)
      else if c = s.find b then some (.link (s.find a)) else s.nodes[c]? := by
  have hraN := lt_of_some hra
  have hrbN := lt_of_some hrb
  unfold Store.merge Store.set
  by_cases hab : s.find a = s.find b
  · have hfind : s.find (s.find a) = s.find a := find_root hra
    simp only [hab, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hfind ⊢
    rw [hfind]
    simp only [show s.find b < s.nodes.size from hrbN, ↓reduceIte]
    by_cases hc : c = s.find b
    · subst hc; simp [hrbN]
    · simp [hc, Ne.symm hc]
  · have hroot : (({ s with nodes := s.nodes.set! (s.find b) (.link (s.find a)) } : Store)).nodes[s.find a]? =
        some (.root va) := by
      simp [show s.find b ≠ s.find a from Ne.symm hab, hra]
    have hs1 := find_root hroot
    have hne : (s.find a != s.find b) = true := by simpa using hab
    simp only [hne, Bool.true_and, decide_eq_true hrbN, ↓reduceIte] at hs1 ⊢
    rw [hs1]
    simp only [Array.size_set!, hraN, ↓reduceIte]
    by_cases hc : c = s.find a
    · subst hc; simp [hraN]
    · by_cases hc' : c = s.find b
      · subst hc'; simp [hc, Ne.symm hc, hrbN]
      · simp [hc, hc', Ne.symm hc, Ne.symm hc']

theorem merge_size (s : Store) (a b : Cell) (v : InferredType) :
    (s.merge a b v).nodes.size = s.nodes.size := by
  unfold Store.merge Store.set
  dsimp only
  split <;> split <;> simp

/-- **`merge` on settled cells**: a cell in either merged class reads the new value, and every
other settled cell keeps its value. -/
theorem merge_get {s : Store} {a b x : Cell} {va vb w v : InferredType} (ha : s.get a = va)
    (hva : va ≠ .error) (hb : s.get b = vb) (hvb : vb ≠ .error) (hx : s.get x = w)
    (hw : w ≠ .error) :
    (s.merge a b v).get x = if s.find x = s.find a ∨ s.find x = s.find b then v else w := by
  obtain ⟨ja, hja, hjra, hra⟩ := reaches_of_get ha hva
  obtain ⟨jb, hjb, hjrb, hrb⟩ := reaches_of_get hb hvb
  obtain ⟨j, hj, hjr, hlinks⟩ := reaches_links (reaches_of_get hx hw)
  obtain ⟨-, -, -, hr⟩ := reaches_of_get hx hw
  set ra := s.find a
  set rb := s.find b
  set r := s.find x
  have hraN := lt_of_some hra
  have hrbN := lt_of_some hrb
  have hnodes : ∀ c, (s.merge a b v).nodes[c]? =
      if c = ra then some (.root v) else if c = rb then some (.link ra) else s.nodes[c]? :=
    merge_nodes hra hrb
  have hsize := merge_size s a b v
  -- the path to `r` is unchanged: it crosses only links, never the roots `ra`, `rb`
  have hpath : (step (s.merge a b v))^[j] x = (step s)^[j] x := by
    refine iter_congr j fun i hi => ?_
    obtain ⟨d, hd⟩ := hlinks i hi
    have h1 : (step s)^[i] x ≠ ra := fun h => by rw [h, hra] at hd; cases hd
    have h2 : (step s)^[i] x ≠ rb := fun h => by rw [h, hrb] at hd; cases hd
    simp [step, hnodes, h1, h2, hd]
  by_cases hxa : r = ra
  · have hv : (s.merge a b v).nodes[(step (s.merge a b v))^[j] x]? = some (.root v) := by
      rw [hpath, hjr, hnodes]; simp [hxa]
    rw [get_of_root hv (by omega)]; simp [hxa]
  · by_cases hxb : r = rb
    · have hv : (s.merge a b v).nodes[(step (s.merge a b v))^[j + 1] x]? = some (.root v) := by
        rw [Function.iterate_succ_apply', hpath, hjr]
        have : step (s.merge a b v) r = ra := by
          have hba : rb ≠ ra := fun h => hxa (hxb.trans h)
          simp [step, hnodes, hxb, hba]
        rw [this, hnodes]; simp
      rw [get_of_root hv (by omega)]; simp [hxb]
    · have hv : (s.merge a b v).nodes[(step (s.merge a b v))^[j] x]? = some (.root w) := by
        rw [hpath, hjr, hnodes]; simp [hxa, hxb, hr]
      rw [get_of_root hv (by omega)]; simp [hxa, hxb]

/-! ## Settled scalar cells -/

theorem frame_refl (S : Store) : Frame S S := fun x t h => ⟨t.alias, by rw [h]⟩

theorem frame_trans {S1 S2 S3 : Store} (h12 : Frame S1 S2) (h23 : Frame S2 S3) : Frame S1 S3 := by
  intro x t h
  obtain ⟨al, h2⟩ := h12 x t h
  obtain ⟨al', h3⟩ := h23 x _ h2
  exact ⟨al', h3⟩

theorem cellTy_frame {S S' : Store} {c : Cell} {k : Scalar} (h : CellTy S c k) (hf : Frame S S') :
    CellTy S' c k := by
  obtain ⟨al, hc⟩ := h
  obtain ⟨al', hc'⟩ := hf c _ hc
  exact ⟨al', hc'⟩

theorem make_frame (S : Store) (v : InferredType) : Frame S (S.make v).2 := by
  intro x t h
  exact ⟨t.alias, by rw [make_get_old h (by simp)]⟩

theorem make_cellTy (S : Store) (k : Scalar) (al : Option String) :
    CellTy (S.make (.valtype ⟨k.full, al⟩)).2 (S.make (.valtype ⟨k.full, al⟩)).1 k :=
  ⟨al, make_get_new _ _⟩

theorem get_eq_of_find {S : Store} {x y : Cell} (h : S.find x = S.find y) : S.get x = S.get y := by
  simp [Store.get, h]

/-- Merging two cells of the same scalar type, at a value of that type, keeps every settled
cell's type. -/
theorem merge_frame {S : Store} {a b : Cell} {k : Scalar} (ha : CellTy S a k) (hb : CellTy S b k)
    (al : Option String) : Frame S (S.merge a b (.valtype ⟨k.full, al⟩)) := by
  obtain ⟨al1, ha⟩ := ha
  obtain ⟨al2, hb⟩ := hb
  intro x t hx
  rw [merge_get ha (by simp) hb (by simp) hx (by simp)]
  split
  · next h =>
    rcases h with h | h
    · rw [get_eq_of_find h, ha] at hx; cases hx; exact ⟨al, rfl⟩
    · rw [get_eq_of_find h, hb] at hx; cases hx; exact ⟨al, rfl⟩
  · exact ⟨t.alias, rfl⟩

theorem merge_cellTy {S : Store} {a b : Cell} {k : Scalar} (ha : CellTy S a k) (hb : CellTy S b k)
    (al : Option String) : CellTy (S.merge a b (.valtype ⟨k.full, al⟩)) a k := by
  obtain ⟨al1, ha'⟩ := ha
  obtain ⟨al2, hb'⟩ := hb
  refine ⟨al, ?_⟩
  rw [merge_get ha' (by simp) hb' (by simp) ha' (by simp)]
  simp

end UF

open UF



macro "unfold_e" : tactic => `(tactic| simp [ReaderT.run, StateT.run, read, readThe,
  MonadReaderOf.read, ReaderT.read, get, getThe, MonadStateOf.get, StateT.get, bind, ReaderT.bind,
  StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
  MonadLift.monadLift, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, getT, fresh,
  mergeT, setT, Functor.map, StateT.map, Except.map, MonadState.modifyGet] at *)


theorem checkNum_same {menv : ModuleEnv} {σ : State} {c1 c2 : Cell} {k : Scalar} {al1 al2}
    (h1 : σ.store.get c1 = .valtype ⟨k.full, al1⟩) (h2 : σ.store.get c2 = .valtype ⟨k.full, al2⟩)
    (loc : Loc) : ((checkNum loc c1 c2).run menv).run σ = .ok ((), σ) := by
  cases k <;> simp [checkNum, h1, h2, isI32, isI64, isF32, isF64, Scalar.full] <;> unfold_e <;>
    simp [h1, h2, isI32, isI64, isF32, isF64, Scalar.full] <;> rfl

theorem checkNum_same' {menv : ModuleEnv} {σ : State} {c1 c2 : Cell} {k : Scalar} {al1 al2}
    (h1 : σ.store.get c1 = .valtype ⟨k.full, al1⟩) (h2 : σ.store.get c2 = .valtype ⟨k.full, al2⟩)
    (loc : Loc) : checkNum loc c1 c2 menv σ = .ok ((), σ) := checkNum_same h1 h2 loc

theorem checkInt_same {menv : ModuleEnv} {σ : State} {c1 c2 : Cell} {k : Scalar} {al1 al2}
    (hk : k = .i32 ∨ k = .i64)
    (h1 : σ.store.get c1 = .valtype ⟨k.full, al1⟩) (h2 : σ.store.get c2 = .valtype ⟨k.full, al2⟩)
    (loc : Loc) : checkInt loc c1 c2 menv σ =
      .ok ((), { σ with store := σ.store.merge c1 c2 (.valtype ⟨k.full, al1⟩) }) := by
  rcases hk with rfl | rfl <;> simp [checkInt, h1, h2, isI32, isI64, isIntVT, Scalar.full] <;>
    unfold_e <;> simp [h1, h2, isI32, isI64, isIntVT, Scalar.full] <;> rfl

theorem checkFloat_same {menv : ModuleEnv} {σ : State} {c1 c2 : Cell} {k : Scalar} {al1 al2}
    (hk : k = .f32 ∨ k = .f64)
    (h1 : σ.store.get c1 = .valtype ⟨k.full, al1⟩) (h2 : σ.store.get c2 = .valtype ⟨k.full, al2⟩)
    (loc : Loc) : checkFloat loc c1 c2 menv σ =
      .ok ((), { σ with store := σ.store.merge c1 c2 (.valtype ⟨k.full, al1⟩) }) := by
  rcases hk with rfl | rfl <;> simp [checkFloat, h1, h2, isF32, isF64, isFloatVT, Scalar.full] <;>
    unfold_e <;> simp [h1, h2, isF32, isF64, isFloatVT, Scalar.full] <;> rfl

theorem typeBinOp_scalar {menv : ModuleEnv} {σ : State} {c1 c2 : Cell} {k : Scalar} {al1 al2}
    (h1 : σ.store.get c1 = .valtype ⟨k.full, al1⟩) (h2 : σ.store.get c2 = .valtype ⟨k.full, al2⟩)
    (o : Wax.Binop) (w : Silmaril.Wasm.Instr) (hw : specBinop o k = some w) (l : Loc) :
    typeBinOp ⟨embedBinop o, l⟩ c1 c2 menv σ =
      let S := binopStore σ.store c1 c2 o k al1
      if Wax.Elab.isComparison o then
        .ok ((S.make (.valtype i32)).1, { σ with store := (S.make (.valtype i32)).2 })
      else .ok (c1, { σ with store := S }) := by
  rcases o with _ | _ | _ | (_ | (_ | _)) | (_ | _) | _ | _ | _ | _ | (_ | _) | _ | _ |
    (_ | (_ | _)) | (_ | (_ | _)) | (_ | (_ | _)) | (_ | (_ | _)) <;> cases k <;>
    simp [specBinop] at hw <;>
    simp [typeBinOp, embedBinop, Wax.Elab.isComparison, InferredType.isAbstract, isRefVT,
      binopStore] <;>
    unfold_e
  all_goals first
    | (simp [h1, h2, InferredType.isAbstract, isRefVT, Scalar.full, isIntVT, isFloatVT, isI32,
        isI64, isF32, isF64, i32Cell, bind, monadLift, MonadLift.monadLift, liftM, StateT.map, Except.map, StateT.bind, Except.bind, fresh, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, ReaderT.bind, ReaderT.pure, StateT.pure, Except.pure, checkNum_same' h1 h2] <;> rfl)
    | (simp [h1, h2, InferredType.isAbstract, isRefVT, Scalar.full, isIntVT, isFloatVT, isI32,
        isI64, isF32, isF64, i32Cell, bind, monadLift, MonadLift.monadLift, liftM, StateT.map, Except.map, StateT.bind, Except.bind, fresh, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, ReaderT.bind, ReaderT.pure, StateT.pure, Except.pure, checkInt_same (by simp) h1 h2] <;> rfl)
    | (simp [h1, h2, InferredType.isAbstract, isRefVT, Scalar.full, isIntVT, isFloatVT, isI32,
        isI64, isF32, isF64, i32Cell, bind, monadLift, MonadLift.monadLift, liftM, StateT.map, Except.map, StateT.bind, Except.bind, fresh, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, ReaderT.bind, ReaderT.pure, StateT.pure, Except.pure, checkFloat_same (by simp) h1 h2] <;> rfl)

theorem typeUnOp_not {menv : ModuleEnv} {σ : State} {c : Cell} {k : Scalar} {al}
    (h : σ.store.get c = .valtype ⟨k.full, al⟩) (hk : k = .i32 ∨ k = .i64) (l : Loc) :
    typeUnOp ⟨.not, l⟩ c menv σ =
      .ok ((σ.store.make (.valtype i32)).1, { σ with store := (σ.store.make (.valtype i32)).2 }) := by
  rcases hk with rfl | rfl <;> simp [typeUnOp, h, Scalar.full, isIntVT, isI32, isI64, isRefVT] <;>
    unfold_e <;> simp [h, Scalar.full, isIntVT, isI32, isI64, isRefVT, i32Cell, bind, fresh,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, monadLift, MonadLift.monadLift] <;> rfl

theorem typeUnOp_neg {menv : ModuleEnv} {σ : State} {c : Cell} {k : Scalar} {al}
    (h : σ.store.get c = .valtype ⟨k.full, al⟩) (l : Loc) :
    typeUnOp ⟨.neg, l⟩ c menv σ = .ok (c, σ) := by
  cases k <;> simp [typeUnOp, h, Scalar.full, isIntVT, isFloatVT, isI32, isI64, isF32, isF64] <;>
    unfold_e <;> simp [h, Scalar.full] <;> rfl


theorem settled_frame {S S' : Store} {Γ : ScalarLocals} (hf : Frame S S') :
    ∀ (e : Wax.Instr) (τ : TypedInstr), Settled S Γ e τ → Settled S' Γ e τ := by
  have hn : ∀ e τ, NodeOk S Γ e τ → NodeOk S' Γ e τ := fun e τ h c k hc => by
    obtain ⟨cell, h1, h2⟩ := h c k hc; exact ⟨cell, h1, cellTy_frame h2 hf⟩
  intro e
  induction e using Wax.Instr.rec
    (motive_2 := fun _ => True) (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (motive_5 := fun _ => True) (motive_6 := fun _ => True) with
  | get x => intro τ h; exact ⟨h.1, h.2.1, hn _ _ h.2.2⟩
  | binop o a b iha ihb =>
    intro τ h
    obtain ⟨h1, ⟨l, τa, τb, hd, ha, hb⟩, h3⟩ := h
    exact ⟨h1, ⟨l, τa, τb, hd, iha τa ha, ihb τb hb⟩, hn _ _ h3⟩
  | unop op a iha =>
    intro τ h
    obtain ⟨h1, ⟨l, τa, hd, ha⟩, h3⟩ := h
    exact ⟨h1, ⟨l, τa, hd, iha τa ha⟩, hn _ _ h3⟩
  | _ => first | trivial | (intro τ h; simp [Settled] at h)

theorem envOk_frame {Γ : ScalarLocals} {σ : State} {S' : Store} (h : EnvOk Γ σ)
    (hf : Frame σ.store S') : EnvOk Γ { σ with store := S' } := by
  intro x i k hx
  obtain ⟨li, h1, h2, h3⟩ := h x i k hx
  exact ⟨li, h1, cellTy_frame h2 hf, h3⟩

theorem binopStore_frame {S : Store} {c1 c2 : Cell} {k : Scalar} (h1 : CellTy S c1 k)
    (h2 : CellTy S c2 k) (o : Wax.Binop) (al : Option String) :
    Frame S (binopStore S c1 c2 o k al) := by
  unfold binopStore; split
  · exact frame_refl S
  · exact merge_frame h1 h2 al

theorem binopStore_cell {S : Store} {c1 c2 : Cell} {k : Scalar} (h1 : CellTy S c1 k)
    (h2 : CellTy S c2 k) (o : Wax.Binop) (al : Option String) :
    CellTy (binopStore S c1 c2 o k al) c1 k := by
  unfold binopStore; split
  · exact h1
  · exact merge_cellTy h1 h2 al

theorem elab_scalar (cfg : Config) (menv : ModuleEnv) (Γ : ScalarLocals) (l : Loc) :
    ∀ n (e : Wax.Instr) c k, scalarCode Γ e = some (c, k) → scalarDepth e < n →
      ∀ σ, EnvOk Γ σ → ∃ τ S', elabAt cfg n (embedInstr l e) menv σ = .ok (τ, { σ with store := S' }) ∧
        Settled S' Γ e τ ∧ Frame σ.store S' := by
  intro n
  induction n with
  | zero => intro e c k _ h; omega
  | succ n ih =>
    intro e c k he hd σ henv
    match e with
    | .get x =>
      simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨i, k'⟩, hx, he⟩ := he
      split at he
      · cases he
        obtain ⟨li, hli, ⟨al, hcell⟩, hun⟩ := henv x i k' hx
        let v : InferredType := .valtype ⟨k'.full, al⟩
        refine ⟨.mk (.get ⟨x, l⟩) (annot #[(σ.store.make v).1] l) {}, (σ.store.make v).2, ?_, ?_,
          make_frame σ.store _⟩
        · have hd : (Wax.Full.Instr.mk (InstrDesc.get ⟨x, l⟩) l ({} : Hints)).desc =
              .get ⟨x, l⟩ := rfl
          simp only [elabAt, elabDescWith, embedInstr, node, ident]
          rw [hd]
          simp [resolveVariable, Wax.Full.Instr.info, Wax.Full.Instr.hints]
          unfold_e
          simp [hli, hun, hcell, ReaderT.pure, StateT.pure, Except.pure, ReaderT.bind, StateT.bind,
            StateT.get, StateT.map, StateT.modifyGet, Except.bind, Except.map, v]
          simp [hli, hun, hcell, pure, ReaderT.pure, StateT.pure, Except.pure, ReaderT.bind,
            StateT.bind, StateT.get, StateT.map, StateT.modifyGet, Except.bind, Except.map, bind]
        · refine ⟨rfl, ⟨l, rfl⟩, ?_⟩
          intro c0 k0 h0
          rename_i hi
          simp only [scalarCode, hx, Option.bind_eq_bind, Option.bind_some, hi, dite_true,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h0
          obtain ⟨-, rfl⟩ := h0
          exact ⟨_, rfl, make_cellTy σ.store k' al⟩
      · cases he
    | .binop o a b =>
      simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨ca, ka⟩, ha, ⟨cb, kb⟩, hb, he⟩ := he
      split at he
      · rename_i hk
        subst hk
        cases hw : specBinop o ka with
        | none => simp [hw] at he
        | some w =>
          simp only [hw, Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [scalarDepth] at hd
          obtain ⟨τa, Sa, hra, hsa, hfa⟩ := ih a ca ka ha (by omega) σ henv
          obtain ⟨τb, Sb, hrb, hsb, hfb⟩ :=
            ih b cb ka hb (by omega) { σ with store := Sa } (envOk_frame henv hfa)
          -- the operands' cells
          have hna : NodeOk Sa Γ a τa := by
            cases a <;> simp only [Settled] at hsa <;> exact hsa.2.2
          have hnb : NodeOk Sb Γ b τb := by
            cases b <;> simp only [Settled] at hsb <;> exact hsb.2.2
          obtain ⟨cella, hca, hta⟩ := hna ca ka ha
          obtain ⟨cellb, hcb, htb⟩ := hnb cb ka hb
          obtain ⟨al1, hta'⟩ := cellTy_frame hta hfb
          obtain ⟨al2, htb'⟩ := htb
          let S1 := binopStore Sb cella cellb o ka al1
          let res : Cell × Store := if Wax.Elab.isComparison o then
              ((S1.make (.valtype i32)).1, (S1.make (.valtype i32)).2) else (cella, S1)
          have htyp := typeBinOp_scalar (menv := menv) (σ := { σ with store := Sb }) hta' htb' o w hw l
          refine ⟨.mk (.binOp ⟨embedBinop o, l⟩ τa τb) (annot #[res.1] l) {}, res.2, ?_, ?_, ?_⟩
          · have hd : (Wax.Full.Instr.mk (InstrDesc.binOp ⟨embedBinop o, l⟩ (embedInstr l a)
                (embedInstr l b)) l ({} : Hints)).desc =
                .binOp ⟨embedBinop o, l⟩ (embedInstr l a) (embedInstr l b) := rfl
            simp only [elabAt, elabDescWith, embedInstr, node, ident]
            rw [hd]
            simp [Wax.Full.Instr.info, Wax.Full.Instr.hints]
            unfold_e
            simp [hra, hrb, one, hca, hcb, pure, ReaderT.pure, StateT.pure, Except.pure]
            simp [hta', htb']
            generalize hop : embedBinop o = op at htyp ⊢
            cases ka <;> simp only [Scalar.full] at hta' htb' htyp ⊢ <;> cases op <;>
              simp [htyp, StateT.map, Except.map] <;>
              exact ⟨res.1, by simp only [res, S1]; split <;> rfl, rfl⟩
          · have hS1 : Frame Sb S1 := binopStore_frame (cellTy_frame hta hfb) ⟨al2, htb'⟩ o al1
            have hres : Frame S1 res.2 := by
              simp only [res]; split
              · exact make_frame S1 _
              · exact frame_refl S1
            refine ⟨rfl, ⟨l, τa, τb, rfl, settled_frame (frame_trans hfb (frame_trans hS1 hres)) a τa hsa,
              settled_frame (frame_trans hS1 hres) b τb hsb⟩, ?_⟩
            intro c0 k0 h0
            simp only [scalarCode, ha, hb, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, hw,
              Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h0
            obtain ⟨-, rfl⟩ := h0
            refine ⟨res.1, rfl, ?_⟩
            simp only [res, binopResult]
            split
            · exact make_cellTy S1 .i32 none
            · exact binopStore_cell (cellTy_frame hta hfb) ⟨al2, htb'⟩ o al1
          · refine frame_trans hfa (frame_trans hfb (frame_trans
              (binopStore_frame (cellTy_frame hta hfb) ⟨al2, htb'⟩ o al1) ?_))
            simp only [res]; split
            · exact make_frame S1 _
            · exact frame_refl S1
      · cases he
    | .unop op a =>
      simp only [scalarDepth] at hd
      have hd' : scalarDepth a < n := by omega
      cases op with
      | pos => simp [scalarCode] at he
      | not =>
        simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨⟨ca, ka⟩, ha, he⟩ := he
        obtain ⟨τa, Sa, hra, hsa, hfa⟩ := ih a ca ka ha hd' σ henv
        have hna : NodeOk Sa Γ a τa := by
          cases a <;> simp only [Settled] at hsa <;> exact hsa.2.2
        obtain ⟨cella, hca, al1, hta⟩ := hna ca ka ha
        have hint : ka = .i32 ∨ ka = .i64 := by
          cases ka <;> simp [Option.pure_def] at he <;> simp
        have hk : k = .i32 := by
          rcases hint with rfl | rfl <;> simp [Option.pure_def] at he <;> exact he.2.symm
        subst hk
        have hty := typeUnOp_not (menv := menv) (σ := { σ with store := Sa }) hta hint l
        refine ⟨.mk (.unOp ⟨.not, l⟩ τa) (annot #[(Sa.make (.valtype i32)).1] l) {},
          (Sa.make (.valtype i32)).2, ?_, ?_, frame_trans hfa (make_frame Sa _)⟩
        · have hdesc : (Wax.Full.Instr.mk (InstrDesc.unOp ⟨embedUnop .not, l⟩ (embedInstr l a)) l
              ({} : Hints)).desc = .unOp ⟨.not, l⟩ (embedInstr l a) := rfl
          simp only [elabAt, elabDescWith, embedInstr, node, ident]
          rw [hdesc]
          simp [Wax.Full.Instr.info, Wax.Full.Instr.hints]
          unfold_e
          simp [hra, one, hca, pure, ReaderT.pure, StateT.pure, Except.pure, hty, StateT.map,
            Except.map]
        · refine ⟨rfl, ⟨l, τa, rfl, settled_frame (make_frame Sa _) a τa hsa⟩, ?_⟩
          intro c0 k0 h0
          rw [show scalarCode Γ (.unop .not a) = some (c, .i32) from by
            simp only [scalarCode, ha, Option.bind_eq_bind, Option.bind_some]; exact he] at h0
          cases h0
          exact ⟨_, rfl, make_cellTy Sa .i32 none⟩
      | neg =>
        simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨⟨ca, ka⟩, ha, he⟩ := he
        obtain ⟨τa, Sa, hra, hsa, hfa⟩ := ih a ca ka ha hd' σ henv
        have hna : NodeOk Sa Γ a τa := by
          cases a <;> simp only [Settled] at hsa <;> exact hsa.2.2
        obtain ⟨cella, hca, al1, hta⟩ := hna ca ka ha
        have hk : k = ka := by cases ka <;> simp [Option.pure_def] at he <;> exact he.2.symm
        subst hk
        have hty := typeUnOp_neg (menv := menv) (σ := { σ with store := Sa }) hta l
        refine ⟨.mk (.unOp ⟨.neg, l⟩ τa) (annot #[cella] l) {}, Sa, ?_, ?_, hfa⟩
        · have hdesc : (Wax.Full.Instr.mk (InstrDesc.unOp ⟨embedUnop .neg, l⟩ (embedInstr l a)) l
              ({} : Hints)).desc = .unOp ⟨.neg, l⟩ (embedInstr l a) := rfl
          simp only [elabAt, elabDescWith, embedInstr, node, ident]
          rw [hdesc]
          simp [Wax.Full.Instr.info, Wax.Full.Instr.hints]
          unfold_e
          simp [hra, one, hca, pure, ReaderT.pure, StateT.pure, Except.pure, hty, StateT.map,
            Except.map]
        · refine ⟨rfl, ⟨l, τa, rfl, hsa⟩, ?_⟩
          intro c0 k0 h0
          rw [show scalarCode Γ (.unop .neg a) = some (c, k) from by
            simp only [scalarCode, ha, Option.bind_eq_bind, Option.bind_some]; exact he] at h0
          cases h0
          exact ⟨_, rfl, al1, hta⟩
    | .int _ | .float _ | .char _ | .block .. | .loop .. | .while_ .. | .if_ .. | .unreachable
    | .nop | .hole | .null | .set .. | .tee .. | .call .. | .tailCall .. | .string .. | .cast ..
    | .test .. | .nonNull _ | .struct .. | .structDefault _ | .structGet .. | .structSet ..
    | .array .. | .arrayDefault .. | .arrayFixed .. | .arrayGet .. | .arraySet .. | .let_ ..
    | .br .. | .brIf .. | .brTable .. | .brOnNull .. | .brOnNonNull .. | .brOnCast ..
    | .brOnCastFail .. | .return_ _ | .sequence _ | .select .. => simp [scalarCode] at he

theorem valType_of_node {S : Store} {info : TypeInfo} {Γ : ScalarLocals} {e : Wax.Instr}
    {τ : TypedInstr} (h : NodeOk S Γ e τ) : TypedAs.TypeOk ⟨S, info⟩ Γ e τ := by
  intro c k hc
  obtain ⟨cell, hcells, al, hget⟩ := h c k hc
  simp [Typing.valType?, Typing.types, hcells, hget, InferredType.default?, Typing.unpack]

/-- The synthesis invariant implies typing agreement. -/
theorem settled_typedAs {S : Store} {info : TypeInfo} {Γ : ScalarLocals} :
    ∀ (e : Wax.Instr) (τ : TypedInstr), Settled S Γ e τ → TypedAs ⟨S, info⟩ Γ e τ := by
  intro e
  induction e using Wax.Instr.rec
    (motive_2 := fun _ => True) (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (motive_5 := fun _ => True) (motive_6 := fun _ => True) with
  | get x => intro τ h; exact ⟨h.1, h.2.1, valType_of_node h.2.2⟩
  | binop o a b iha ihb =>
    intro τ h
    obtain ⟨h1, ⟨l, τa, τb, hd, ha, hb⟩, h3⟩ := h
    exact ⟨h1, ⟨l, τa, τb, hd, iha τa ha, ihb τb hb⟩, valType_of_node h3⟩
  | unop op a iha =>
    intro τ h
    obtain ⟨h1, ⟨l, τa, hd, ha⟩, h3⟩ := h
    exact ⟨h1, ⟨l, τa, hd, iha τa ha⟩, valType_of_node h3⟩
  | _ => first | trivial | (intro τ h; simp [Settled] at h)

end Silmaril.Wasm.Wax.Full.Fragment.Proofs
