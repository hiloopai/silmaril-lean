module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Semantics
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Layout

/-! # Stability of calls, back edges and saved returns across append -/

namespace Silmaril.Wasm.Execution.ForthEngine.Source.Proofs

variable {p q : Program} {old new : Resident} {i : Nat} {k : Cont}

private theorem read_prefix {A : Type} {xs ys : List A} (h : xs <+: ys) {a : A}
    (hx : xs[i]? = some a) : ys[i]? = some a := by
  obtain ⟨zs, rfl⟩ := h
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).choose).trans hx

private theorem size_le (h : Extends old new) : old.directory.size ≤ new.directory.size := by
  simpa using h.directory.length_le

private theorem same_pos (h : Extends old new) (hi : i < old.directory.size) :
    position new.directory i = position old.directory i := by
  have ho := Array.getElem?_eq_getElem hi
  have hn := read_prefix h.directory (by simpa only [Array.getElem?_toList] using ho)
  simp only [Array.getElem?_toList] at hn
  simp only [position, hn, ho]

private theorem stable_block (h : Extends old new) (b : Block)
    (ok : b.check old.directory.size = .ok ()) :
    b.check new.directory.size = .ok () ∧ ∀ j, b.emit new.directory j = b.emit old.directory j := by
  induction b with
  | empty | act | exit => exact ⟨rfl, fun _ => rfl⟩
  | call n =>
    simp [Block.check] at ok
    simp [Block.check, Nat.lt_of_lt_of_le ok (size_le h), Block.emit, same_pos h ok]
  | «until» a ih | again a ih =>
    obtain ⟨hc, he⟩ := ih ok
    exact ⟨hc, by simp [Block.emit, he]⟩
  | seq a b ia ib | branch a b ia ib | whileDo a b ia ib =>
    obtain ⟨ha, hb⟩ := splitCheck ok
    obtain ⟨ca, ea⟩ := ia ha
    obtain ⟨cb, eb⟩ := ib hb
    simp [Block.check, ca, cb, Block.emit, ea, eb]
    rfl

private theorem stable_span (h : Extends old new) {b : Block}
    (hs : Span old i (b.emit old.directory i)) (ok : b.check old.directory.size = .ok ()) :
    Span new i (b.emit new.directory i) := by
  rw [(stable_block h b ok).2]
  exact fun j w hw => read_prefix h.code (hs j w hw)

public theorem extend_located (h : Extends old new) (l : Located old k i) : Located new k i := by
  induction l with
  | ret hf => exact .ret (read_prefix h.code hf)
  | act hf _ ih => exact .act (read_prefix h.code hf) ih
  | call hf valid _ ih =>
    rw [← same_pos h valid] at hf
    exact .call (read_prefix h.code hf) (Nat.lt_of_lt_of_le valid (size_le h)) ih
  | choose hf _ _ y n => exact .choose (read_prefix h.code hf) y n
  | join hf _ ih => exact .join (read_prefix h.code hf) ih
  | back hf hs ok _ ih =>
    exact .back (read_prefix h.code hf) (stable_span h hs ok) (stable_block h _ ok).1 ih
  | test hf hs ok _ _ ih next =>
    exact .test (read_prefix h.code hf) (stable_span h hs ok) (stable_block h _ ok).1 ih next

private theorem extend_installed (h : Extends old new) {bs ds}
    (l : Installed old bs ds) : Installed new bs ds := by
  induction l with
  | nil => exact .nil
  | cons hb _ ih => exact .cons (extend_located h hb) ih

public theorem assembleMore_sound {limit : Nat} {x : Extension} (l : Layout p old)
    (ok : old.assembleMore q limit = .ok x) : Appended p q old x limit := by
  simp only [Resident.assembleMore] at ok
  split at ok
  · cases ok
  rename_i small
  let d := old.directory ++ (offsets old.code.length q.blocks).toArray
  let delta := emitAll d old.code.length q.blocks
  let r : Resident := ⟨old.code ++ delta, d⟩
  let x' : Extension := ⟨r, delta, addr old.code.length⟩
  change (checkAll d.size q.blocks >>= fun _ => .ok x') = .ok x at ok
  cases hc : checkAll d.size q.blocks with
  | error e => rw [hc] at ok; cases ok
  | ok t =>
    rw [hc] at ok
    have he : x' = x := Except.ok.inj ok
    rw [← he]
    have dir : r.directory.toList = old.directory.toList ++ offsets old.code.length q.blocks := by
      simp [r, d]
    have ext : Extends old r := ⟨List.prefix_append _ _, dir ▸ List.prefix_append _ _⟩
    have blocks : (p.join q).blocks = p.blocks ++ q.blocks := rfl
    have sz : r.code.length = old.code.length + q.size := by
      simp [r, delta, length_all, Program.size]
    have size : r.code.length = (p.join q).size := by
      rw [sz, l.size]
      simp only [Program.size, blocks, List.map_append, List.sum_append]
    have span : Span r old.code.length delta := by
      intro j w hw
      change (old.code ++ delta)[old.code.length + j]? = some w
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact hw
    have ins := installed_start q.blocks span hc
    have entry : Located r (q.main.start .ret) old.code.length := by
      cases ins with | cons e _ => exact e
    have defs : Installed r (p.join q).blocks r.directory.toList := by
      rw [blocks, dir]
      exact installed_append (extend_installed ext l.definitions) ins
    have layout : Layout (p.join q) r :=
      ⟨size, by omega, extend_located ext l.main, defs⟩
    have ha := addr_nat layout entry
    exact ⟨layout, ext, rfl, show r.code.length ≤ limit by omega, ha, by simpa only [x', ha] using entry⟩

public theorem extend_sound {ws : Words.Table} {text : String} {limit : Nat} {x : Extension}
    (l : Layout p old) (h : old.extend ws text limit = .ok x) :
    ∃ q, readAfter (old.directory.toList.map Prod.fst) ws text = .ok q ∧ Appended p q old x limit := by
  unfold Resident.extend at h
  cases he : readAfter (old.directory.toList.map Prod.fst) ws text with
  | error e => rw [he] at h; cases h
  | ok q => rw [he] at h; exact ⟨q, rfl, assembleMore_sound l h⟩

public theorem load_result (b : Bounds) (env : Machine.State → Machine.Env) (t : Machine.State)
    (ws : List InstrPair) : LoadResult t ws (load b env t ws) := by
  induction ws generalizing t with
  | nil => left; simp [load]
  | cons w ws ih =>
    simp only [load, Machine.append]
    by_cases full : b.code.toNat ≤ t.code.length
    · simp only [ite_eq_left full]
      right
      exact ⟨[], w, ws, rfl, by simp, Or.inl rfl⟩
    simp only [ite_eq_right full]
    by_cases granted : (env t).need (t.code.length + 1) = true
    · simp only [ite_eq_left granted, ↓reduceIte]
      rcases ih { t with code := t.code ++ [w] } with ok | ⟨done, v, tail, he, hs, hf⟩
      · left; simpa only [List.append_assoc, List.singleton_append] using ok
      · right
        exact ⟨w :: done, v, tail, by simp [he],
          by simpa only [List.append_assoc, List.singleton_append] using hs, hf⟩
    · simp only [ite_eq_right granted]
      right
      exact ⟨[], w, ws, rfl, by simp, Or.inr rfl⟩

public theorem load_ok {b : Bounds} {env : Machine.State → Machine.Env} {t u : Machine.State}
    {ws : List InstrPair} (ok : load b env t ws = (u, .ok)) : u = { t with code := t.code ++ ws } := by
  have h := load_result b env t ws
  rw [ok] at h
  rcases h with eq | ⟨_, _, _, _, _, bad⟩
  · exact congrArg Prod.fst eq
  · simp at bad

end Silmaril.Wasm.Execution.ForthEngine.Source.Proofs
