module

public import Silmaril.Computability.BusyBeaver.Uniform.Bootstrap.Defs
import Mathlib.Computability.Primrec.List

public section

namespace Silmaril.Computability.BusyBeaver.TableCode.Proofs

open Primrec

private theorem loadedEntry_prim (body : TableCode) (start : Nat) :
    Primrec fun v : (List Nat × Nat) × Nat => body.loadedEntry start v.1.1 v.1.2 v.2 := by
  have word : Primrec fun v : (List Nat × Nat) × Nat => v.1.1 := fst.comp fst
  have len := list_length.comp word
  have off := nat_add.comp len len
  have q : Primrec fun v : (List Nat × Nat) × Nat => v.1.2 := snd.comp fst
  have a : Primrec fun v : (List Nat × Nat) × Nat => v.2 := snd
  have next := succ.comp q
  have late : Primrec fun v : (List Nat × Nat) × Nat =>
      body.entry (v.1.2 - (v.1.1.length + v.1.1.length)) v.2 :=
    (list_getD none).comp ((list_getD []).comp (Primrec.const body.2.2) (nat_sub.comp q off)) a
  have translated : Primrec fun x : ((List Nat × Nat) × Nat) × InstructionCode =>
      (x.2.1, x.2.2.1, (x.1.1.1.length + x.1.1.1.length) + x.2.2.2 % (body.1 + 1)) :=
    (fst.comp snd).pair ((fst.comp (snd.comp snd)).pair
      (nat_add.comp (off.comp fst) (nat_mod.comp (snd.comp (snd.comp snd)) (Primrec.const _))))
  exact Primrec.ite (nat_lt.comp q len)
    (option_some.comp (((list_getD 0).comp word q).pair ((Primrec.const true).pair next)))
    (Primrec.ite (nat_lt.comp q off)
      (option_some.comp (a.pair ((Primrec.const false).pair
        (Primrec.ite (nat_lt.comp next off) next (nat_add.comp off (Primrec.const start))))))
      (late.option_map translated.to₂))

theorem load_prim (body : TableCode) (start : Nat) : Primrec (body.load start) := by
  have maxState : Primrec fun w : List Nat => w.length + w.length + body.1 :=
    nat_add.comp (nat_add.comp list_length list_length) (Primrec.const _)
  have hrows : Primrec₂ fun (w : List Nat) q =>
      (List.range (body.2.1 + 1)).map (body.loadedEntry start w q) :=
    list_map (Primrec.const _) (loadedEntry_prim body start).to₂
  exact maxState.pair ((Primrec.const body.2.1).pair (list_map (list_range.comp
    (succ.comp maxState)) hrows))

private theorem load_entry (b : TableCode) (s : Nat) (w : List Nat) {q a : Nat}
    (hq : q < w.length + w.length + b.1 + 1) (ha : a < b.2.1 + 1) :
    (b.load s w).entry q a = b.loadedEntry s w q a := by
  simp only [entry, load, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hq, List.getElem?_range ha, Option.map_some, Option.getD_some]

theorem runFrom_add (b : TableCode) (c : Cfg) (i j : Nat) :
    b.runFrom c (i + j) = (b.runFrom c i).bind (fun d => b.runFrom d j) := by
  induction j with
  | zero => simp [runFrom]
  | succ j ih =>
    change (b.runFrom c (i + j)).bind b.step = _
    rw [ih, Option.bind_assoc]
    rfl

private theorem runFrom_succ_first (b : TableCode) (c : Cfg) (k : Nat) :
    b.runFrom c (k + 1) = (b.step c).bind (fun d => b.runFrom d k) := by
  rw [Nat.add_comm, runFrom_add]
  rfl

private theorem write_prefix (b : TableCode) (s : Nat) (w pref rest : List Nat)
    (hw : w = pref ++ rest) (valid : ∀ x ∈ w, x < b.2.1 + 1) :
    (b.load s w).runFrom (pref.length, pref.reverse, 0, []) rest.length =
      some (w.length, w.reverse, 0, []) := by
  induction rest generalizing pref with
  | nil => subst w; simp [runFrom]
  | cons a rest ih =>
    rw [List.length_cons, runFrom_succ_first]
    have hlen : pref.length < w.length := by rw [hw, List.length_append, List.length_cons]; omega
    have ha : a < b.2.1 + 1 := valid a (by simp [hw])
    have hread : w.getD pref.length 0 = a := by
      rw [hw, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
      simp
    have hstep :
        (b.load s w).step (pref.length, pref.reverse, 0, []) =
        some ((pref ++ [a]).length, (pref ++ [a]).reverse, 0, []) := by
      have hq : pref.length < w.length + w.length + b.1 + 1 := by omega
      have hn : pref.length + 1 < w.length + w.length + b.1 + 1 := by omega
      change ((b.load s w).entry (pref.length % (w.length + w.length + b.1 + 1))
        (0 % (b.2.1 + 1))).map _ = _
      rw [Nat.mod_eq_of_lt hq, Nat.zero_mod, load_entry b s w hq (Nat.zero_lt_succ _)]
      have hcell : b.loadedEntry s w pref.length 0 = some (a, true, pref.length + 1) := by
        unfold loadedEntry
        rw [ite_eq_left hlen, hread]
      rw [hcell]
      change some ((pref.length + 1) % (w.length + w.length + b.1 + 1),
        a % (b.2.1 + 1) :: pref.reverse, 0, []) = _
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hn]
      simp [List.reverse_append]
    rw [hstep]
    exact ih (pref ++ [a]) (by simpa [List.append_assoc] using hw)

private def rewindState (size start : Nat) (left : List Nat) : Nat :=
  if left.isEmpty then size + size + start else size + size - left.length

private theorem rewind_prefix (b : TableCode) (s : Nat) (w l : List Nat) (d : Nat) (r : List Nat)
    (hl : l.length ≤ w.length) (hs : s < b.1 + 1)
    (hv : ∀ x ∈ l, x < b.2.1 + 1) (hd : d < b.2.1 + 1) :
    (b.load s w).runFrom (rewindState w.length s l, l, d, r) l.length =
      some (init (w.length + w.length + s) (l.reverse ++ d :: r)) := by
  induction l generalizing d r with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, runFrom_succ_first]
    have hpos : w.length ≤ w.length + w.length - (x :: l).length := by
      simp only [List.length_cons] at hl ⊢
      omega
    have hlt : w.length + w.length - (x :: l).length < w.length + w.length := by
      simp only [List.length_cons] at hl ⊢
      omega
    have hstate : w.length + w.length - (x :: l).length <
        w.length + w.length + b.1 + 1 := by omega
    have hnext : rewindState w.length s l < w.length + w.length + b.1 + 1 := by
      cases l <;> simp [rewindState] <;> omega
    have heq :
        (if w.length + w.length - (x :: l).length + 1 < w.length + w.length then
          w.length + w.length - (x :: l).length + 1 else w.length + w.length + s) =
          rewindState w.length s l := by
      cases l with
      | nil => simp [rewindState]; omega
      | cons y l =>
        simp only [List.length_cons] at hl ⊢
        have h : w.length + w.length - (l.length + 1 + 1) + 1 < w.length + w.length := by omega
        simp [h, rewindState]
        omega
    have hstep : (b.load s w).step (rewindState w.length s (x :: l), x :: l, d, r) =
        some (rewindState w.length s l, l, x, d :: r) := by
      change ((b.load s w).entry
        ((w.length + w.length - (x :: l).length) % (w.length + w.length + b.1 + 1))
        (d % (b.2.1 + 1))).map _ = _
      rw [Nat.mod_eq_of_lt hstate, Nat.mod_eq_of_lt hd, load_entry b s w hstate hd]
      have hcell : b.loadedEntry s w (w.length + w.length - (x :: l).length) d =
          some (d, false, rewindState w.length s l) := by
        unfold loadedEntry
        rw [ite_eq_right (Nat.not_lt.mpr hpos), ite_eq_left hlt, heq]
      rw [hcell]
      change some (rewindState w.length s l % (w.length + w.length + b.1 + 1),
        l, x, d % (b.2.1 + 1) :: r) = _
      rw [Nat.mod_eq_of_lt hnext, Nat.mod_eq_of_lt hd]
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using
      ih x (d :: r) (by simp only [List.length_cons] at hl; omega) (by
        intro y hy
        exact hv y (List.mem_cons_of_mem _ hy)) (hv x (by simp))

theorem load_prefix (b : TableCode) (s : Nat) (w : List Nat) (hn : w ≠ [])
    (hs : s < b.1 + 1) (valid : ∀ x ∈ w, x < b.2.1 + 1) :
    (b.load s w).runFrom (init 0 []) (w.length + w.length) =
      some (init (w.length + w.length + s) (w ++ [0])) := by
  rw [runFrom_add]
  have hwrite := write_prefix b s w [] w rfl valid
  change (b.load s w).runFrom (init 0 []) w.length =
    some (w.length, w.reverse, 0, []) at hwrite
  rw [hwrite]
  have ht := rewind_prefix b s w w.reverse 0 [] (by simp) hs
    (fun x hx => valid x (List.mem_reverse.mp hx)) (Nat.zero_lt_succ _)
  simpa [rewindState, hn] using ht

private def shiftCfg (k : Nat) (c : Cfg) : Cfg := (k + c.1, c.2)

private theorem step_state_bound (b : TableCode) (c d : Cfg) (h : b.step c = some d) :
    d.1 < b.1 + 1 := by
  unfold step at h
  obtain ⟨⟨w, dir, target⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
  cases dir <;> exact Nat.mod_lt _ (Nat.zero_lt_succ _)

private theorem load_body_step (b : TableCode) (s : Nat) (w : List Nat) (c : Cfg)
    (hc : c.1 < b.1 + 1) :
    (b.load s w).step (shiftCfg (w.length + w.length) c) =
      (b.step c).map (shiftCfg (w.length + w.length)) := by
  rcases c with ⟨q, l, a, r⟩
  change q < b.1 + 1 at hc
  let k := w.length + w.length
  have hq : k + q < k + b.1 + 1 := by omega
  have ha : a % (b.2.1 + 1) < b.2.1 + 1 := Nat.mod_lt _ (Nat.zero_lt_succ _)
  change ((b.load s w).entry ((k + q) % (k + b.1 + 1)) (a % (b.2.1 + 1))).map _ =
    ((b.entry (q % (b.1 + 1)) (a % (b.2.1 + 1))).map _).map _
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hq, load_entry b s w hq ha]
  have hcell : b.loadedEntry s w (k + q) (a % (b.2.1 + 1)) =
      (b.entry q (a % (b.2.1 + 1))).map (fun (v, dir, t) => (v, dir, k + t % (b.1 + 1))) := by
    unfold loadedEntry
    change (if k + q < w.length then _ else if k + q < k then _ else _) = _
    rw [ite_eq_right (by dsimp [k]; omega), ite_eq_right (by omega)]
    rw [Nat.add_sub_cancel_left]
  rw [hcell]
  rcases b.entry q (a % (b.2.1 + 1)) with _ | ⟨v, dir, t⟩
  · rfl
  have ht : k + t % (b.1 + 1) < k + b.1 + 1 := by
    have hmod : t % (b.1 + 1) < b.1 + 1 := Nat.mod_lt _ (by omega)
    omega
  cases dir <;>
    dsimp only [Option.map, advance, shiftCfg, Prod.fst, Prod.snd, _root_.cond] <;>
    change some ((k + t % (b.1 + 1)) % (k + b.1 + 1), _) = some (k + t % (b.1 + 1), _) <;>
    rw [Nat.mod_eq_of_lt ht] <;> rfl

private theorem load_body_run (b : TableCode) (s : Nat) (w : List Nat) (c : Cfg)
    (hc : c.1 < b.1 + 1) (n : Nat) :
    (b.load s w).runFrom (shiftCfg (w.length + w.length) c) n =
      (b.runFrom c n).map (shiftCfg (w.length + w.length)) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [runFrom_succ_first, runFrom_succ_first, load_body_step b s w c hc]
    rcases e : b.step c with _ | d
    · rfl
    exact ih d (step_state_bound b c d e)

theorem load_halt_iff (b : TableCode) (s : Nat) (w : List Nat) (hn : w ≠ [])
    (hs : s < b.1 + 1) (valid : ∀ x ∈ w, x < b.2.1 + 1) :
    (∃ n, (b.load s w).runFrom (init 0 []) n = none) ↔
      ∃ n, b.runFrom (init s (w ++ [0])) n = none := by
  let k := w.length + w.length
  have hprefix := load_prefix b s w hn hs valid
  have suffix (n : Nat) : (b.load s w).runFrom (init 0 []) (k + n) =
      (b.runFrom (init s (w ++ [0])) n).map (shiftCfg k) := by
    rw [runFrom_add, hprefix]
    exact load_body_run b s w (init s (w ++ [0])) hs n
  constructor
  · rintro ⟨n, h⟩
    have hn : k ≤ n := by
      by_contra! hlt
      have heq : k = n + (k - n) := by omega
      have hp : (b.load s w).runFrom (init 0 []) k ≠ none := by simp [k, hprefix]
      apply hp
      rw [heq, runFrom_add, h]
      rfl
    have heq : k + (n - k) = n := by omega
    have he := suffix (n - k)
    rw [heq, h] at he
    exact ⟨n - k, Option.map_eq_none_iff.mp he.symm⟩
  · rintro ⟨n, h⟩
    exact ⟨k + n, by rw [suffix, h]; rfl⟩

end Silmaril.Computability.BusyBeaver.TableCode.Proofs
