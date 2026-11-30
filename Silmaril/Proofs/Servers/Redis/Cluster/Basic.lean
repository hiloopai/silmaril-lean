module

public import Silmaril.Servers.Redis.Cluster.Defs
import Silmaril.Servers.Redis.Thms
import Mathlib.Data.List.TakeDrop

public section

namespace Silmaril.Proofs.Servers.Redis.Cluster

open Silmaril.Servers.Redis Silmaril.Servers.Redis.Cluster

private theorem dropBeforeBrace {brace : UInt8} {pre post : Bytes} (h : brace ∉ pre) :
    (pre ++ brace :: post).dropWhile (· != brace) = brace :: post := by
  have hpre : ∀ byte ∈ pre, (byte != brace) = true := by
    intro byte hm
    simpa using fun heq : byte = brace => h (heq ▸ hm)
  rw [List.dropWhile_append_of_pos hpre]
  simp

private theorem dropWithoutBrace {brace : UInt8} {bytes : Bytes} (h : brace ∉ bytes) :
    bytes.dropWhile (· != brace) = [] := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    have hbyte : byte ≠ brace := fun heq => h (heq ▸ List.mem_cons_self)
    simp [hbyte, ih (fun hm => h (List.mem_cons_of_mem _ hm))]

theorem hashTag_first_braces {pre tag post : Bytes}
    (hopen : (0x7b : UInt8) ∉ pre) (hclose : (0x7d : UInt8) ∉ tag) (hne : tag ≠ []) :
    hashTag? (pre ++ 0x7b :: (tag ++ 0x7d :: post)) = some tag := by
  have htag : ∀ byte ∈ tag, (byte != (0x7d : UInt8)) = true := by
    intro byte hm
    simpa using fun heq : byte = (0x7d : UInt8) => hclose (heq ▸ hm)
  unfold hashTag?
  rw [dropBeforeBrace hopen]
  simp only [List.span_eq_takeWhile_dropWhile, List.takeWhile_append_of_pos htag, dropBeforeBrace hclose]
  cases tag with
  | nil => exact (hne rfl).elim
  | cons byte tail => simp

theorem hashInput_no_open {key : Key} (h : (0x7b : UInt8) ∉ key) :
    hashInput key = key := by
  simp [hashInput, hashTag?, dropWithoutBrace h]

theorem hashInput_no_close {pre rest : Bytes}
    (hopen : (0x7b : UInt8) ∉ pre) (hclose : (0x7d : UInt8) ∉ rest) :
    hashInput (pre ++ 0x7b :: rest) = pre ++ 0x7b :: rest := by
  simp only [hashInput, hashTag?, dropBeforeBrace hopen, List.span_eq_takeWhile_dropWhile, dropWithoutBrace hclose]
  cases rest.takeWhile (· != (0x7d : UInt8)) <;> rfl

theorem hashInput_empty_tag {pre post : Bytes} (h : (0x7b : UInt8) ∉ pre) :
    hashInput (pre ++ 0x7b :: 0x7d :: post) = pre ++ 0x7b :: 0x7d :: post := by
  simp [hashInput, hashTag?, dropBeforeBrace h, List.span_eq_takeWhile_dropWhile]

theorem commonSlot_eq_some_iff {command : Command} {slot : Slot} :
    commonSlot command = some slot ↔
      keySlot (commandKeys command).1 = slot ∧
        ∀ key ∈ (commandKeys command).2, keySlot key = slot := by
  simp only [commonSlot, List.all_eq_true, decide_eq_true_eq]
  split
  · rename_i hall
    constructor
    · intro heq
      have hs := Option.some.inj heq
      exact ⟨hs, fun key hm => (hall key hm).trans hs⟩
    · exact fun h => congrArg some h.1
  · simp only [reduceCtorEq, false_iff]
    rintro ⟨rfl, hall⟩
    contradiction

theorem commonSlot_eq_none_iff {command : Command} :
    commonSlot command = none ↔
      ∃ key ∈ (commandKeys command).2, keySlot key ≠ keySlot (commandKeys command).1 := by
  simp only [commonSlot, List.all_eq_true, decide_eq_true_eq]
  split
  · rename_i hall
    simp only [reduceCtorEq, false_iff]
    rintro ⟨key, hm, hne⟩
    exact hne (hall key hm)
  · rename_i hn
    simp only [true_iff]
    push Not at hn
    exact hn

variable {Node : Type} [DecidableEq Node]

theorem dispatch_rejected_preserves_stores {owners : Owners Node} {addressed : Node}
    {stores : Stores Node} {command : Command} {reason : RoutingError Node}
    (h : (dispatch owners addressed stores command).1 = .rejected reason) :
    (dispatch owners addressed stores command).2 = stores := by
  cases hr : route owners addressed command with
  | error err => simp [dispatch, hr]
  | ok slot => simp [dispatch, hr] at h

theorem dispatch_local {owners : Owners Node} {stores : Stores Node} {command : Command}
    {slot : Slot} (h : commonSlot command = some slot) :
    let node := owners slot
    let result := dispatch owners node stores command
    (result.1, result.2 node) =
      (.executed (Silmaril.Servers.Redis.step (stores node) command).1, (Silmaril.Servers.Redis.step (stores node) command).2) := by
  simp [dispatch, route, h]

theorem dispatch_core_error_preserves_stores {owners : Owners Node} {addressed : Node}
    {stores : Stores Node} {command : Command} {reason : ExecutionError}
    (h : (dispatch owners addressed stores command).1 = .executed (.error reason)) :
    (dispatch owners addressed stores command).2 = stores := by
  cases hr : route owners addressed command with
  | error err => simp [dispatch, hr] at h
  | ok slot =>
    have hreply : (Silmaril.Servers.Redis.step (stores addressed) command).1 = .error reason := by
      simpa [dispatch, hr] using h
    have hstore := Silmaril.Servers.Redis.error_preserves_store (next := (Silmaril.Servers.Redis.step (stores addressed) command).2)
      (Prod.ext hreply rfl)
    funext node
    by_cases hn : node = addressed
    · subst node
      simpa [dispatch, hr] using hstore
    · simp [dispatch, hr, hn]

theorem dispatch_other_store {owners : Owners Node} {addressed other : Node}
    (h : other ≠ addressed) (stores : Stores Node) (command : Command) :
    (dispatch owners addressed stores command).2 other = stores other := by
  cases hr : route owners addressed command <;> simp [dispatch, hr, h]

/-- Both local observations depend only on the addressed node's initial store. -/
private theorem dispatch_congr_at (owners : Owners Node) (addressed : Node)
    {stores stores' : Stores Node} (command : Command) (h : stores addressed = stores' addressed) :
    let result := dispatch owners addressed stores command
    let result' := dispatch owners addressed stores' command
    (result.1, result.2 addressed) = (result'.1, result'.2 addressed) := by
  cases hr : route owners addressed command <;> simp [dispatch, hr, h]

theorem dispatch_other_reply (owners : Owners Node) {addressed other : Node}
    (h : other ≠ addressed) (stores : Stores Node) (first second : Command) :
    (dispatch owners other (dispatch owners addressed stores first).2 second).1 =
      (dispatch owners other stores second).1 :=
  congrArg (fun observation : DispatchReply Node × Store => observation.1)
    (dispatch_congr_at owners other second (dispatch_other_store h stores first))

theorem dispatch_commutes (owners : Owners Node) {first second : Node} (h : first ≠ second)
    (stores : Stores Node) (a b : Command) :
    (dispatch owners second (dispatch owners first stores a).2 b).2 =
      (dispatch owners first (dispatch owners second stores b).2 a).2 := by
  funext node
  by_cases hf : node = first
  · subst node
    rw [dispatch_other_store h]
    exact (congrArg Prod.snd
      (dispatch_congr_at owners first a (dispatch_other_store h stores b))).symm
  by_cases hs : node = second
  · subst node
    rw [dispatch_other_store hf]
    exact congrArg Prod.snd
      (dispatch_congr_at owners second b (dispatch_other_store hf stores a))
  rw [dispatch_other_store hs, dispatch_other_store hf,
    dispatch_other_store hf, dispatch_other_store hs]

end Silmaril.Proofs.Servers.Redis.Cluster

end
