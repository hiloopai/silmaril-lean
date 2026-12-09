module

public import Silmaril.Formats.Tokenization.BPE.Defs
import all Silmaril.Formats.Tokenization.BPE.Defs
import Silmaril.Proofs.Formats.Tokenization.BPE.Selection

public section

namespace Silmaril.Proofs.Formats.Tokenization.BPE

open Silmaril.Formats.Tokenization (Bytes)
open Silmaril.Formats.Tokenization.BPE

private def Known (ranks : RankLookup) (chunks : List Bytes) : Prop :=
  ∀ chunk ∈ chunks, ∃ rank, ranks chunk = some rank

private theorem mergeAt?_spec {ranks : RankLookup} {chunks : List Bytes} {i : Nat} {rank : UInt32}
    (hit : rankAt? ranks chunks i = some rank) :
    ∃ next, mergeAt? chunks i = some next ∧ next.val.length + 1 = chunks.length ∧
      next.val.flatten = chunks.flatten ∧ (Known ranks chunks → Known ranks next.val) := by
  induction chunks generalizing i with
  | nil => simp [rankAt?] at hit
  | cons left rest ih =>
    cases i with
    | zero =>
      cases rest with
      | nil => simp [rankAt?] at hit
      | cons right rest =>
        have merged : ranks (left ++ right) = some rank := Option.eq_some_of_filter_eq_some hit
        refine ⟨_, rfl, rfl, by simp [List.append_assoc], ?_⟩
        intro known chunk mem
        rcases List.mem_cons.mp mem with rfl | inRest
        · exact ⟨rank, merged⟩
        · exact known chunk (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inRest))
    | succ i =>
      obtain ⟨next, chosen, length, bytes, knownNext⟩ :=
        ih (i := i) (by simpa only [rankAt?] using hit)
      refine ⟨⟨left :: next.val, by simpa using next.property⟩, ?_, ?_, ?_, ?_⟩
      · simp [mergeAt?, chosen]
      · simpa only [List.length_cons, Nat.add_right_comm] using congrArg Nat.succ length
      · simp [bytes]
      · intro known chunk mem
        rcases List.mem_cons.mp mem with rfl | inNext
        · exact known chunk (by simp)
        · exact knownNext (fun ch m => known ch (List.mem_cons_of_mem _ m)) chunk inNext

private theorem mergeStep?_spec (ranks : RankLookup) (chunks : List Bytes) :
    match mergeStep? ranks chunks with
    | none => ∀ i, rankAt? ranks chunks i = none
    | some next => next.val.length + 1 = chunks.length ∧ next.val.flatten = chunks.flatten ∧
        (Known ranks chunks → Known ranks next.val) := by
  cases h : chooseMerge? ranks chunks with
  | none => simpa only [mergeStep?, h, Option.bind_none] using chooseMerge?_none_iff.mp h
  | some m =>
    obtain ⟨next, merged, length, bytes, known⟩ := mergeAt?_spec (chooseMerge?_some h).1
    simpa only [mergeStep?, h, Option.bind_some, merged] using And.intro length ⟨bytes, known⟩

theorem mergeStep?_some {ranks : RankLookup} {chunks : List Bytes}
    {next : {next : List Bytes // next.length < chunks.length}}
    (h : mergeStep? ranks chunks = some next) :
    next.val.length + 1 = chunks.length ∧ next.val.flatten = chunks.flatten := by
  have step := mergeStep?_spec ranks chunks
  rw [h] at step
  exact ⟨step.1, step.2.1⟩

private theorem mergeAll_spec (ranks : RankLookup) (chunks : List Bytes) :
    (mergeAll ranks chunks).flatten = chunks.flatten ∧
      (∀ i, rankAt? ranks (mergeAll ranks chunks) i = none) ∧
      (Known ranks chunks → Known ranks (mergeAll ranks chunks)) := by
  induction chunks using mergeAll.induct ranks with
  | case1 chunks h =>
    have step := mergeStep?_spec ranks chunks
    rw [h] at step
    rw [mergeAll, h]
    exact ⟨rfl, step, id⟩
  | case2 chunks next h ih =>
    have step := mergeStep?_spec ranks chunks
    rw [h] at step
    rw [mergeAll, h]
    exact ⟨ih.1.trans step.2.1, ih.2.1, fun start => ih.2.2 (step.2.2 start)⟩

theorem segment_flatten (ranks : RankLookup) (piece : Bytes) :
    (segment ranks piece).flatten = piece := by
  unfold segment
  rw [(mergeAll_spec ranks (piece.map fun b => [b])).1]
  induction piece with
  | nil => rfl
  | cons byte rest ih => simp [ih]

theorem segment_stopped (ranks : RankLookup) (piece : Bytes) (i : Nat) :
    rankAt? ranks (segment ranks piece) i = none :=
  (mergeAll_spec ranks _).2.1 i

private theorem mapM_some_of_known {α β : Type} (f : α → Option β) (xs : List α)
    (known : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨y, head⟩ := known x (by simp)
    obtain ⟨ys, tail⟩ := ih fun x mem => known x (List.mem_cons_of_mem _ mem)
    exact ⟨y :: ys, by simp [List.mapM_cons, head, tail]⟩

theorem encodeMerges?_total {ranks : RankLookup} {piece : Bytes}
    (covered : ∀ byte ∈ piece, ∃ rank, ranks [byte] = some rank) :
    ∃ ids, encodeMerges? ranks piece = some ids := by
  apply mapM_some_of_known
  apply (mergeAll_spec ranks _).2.2
  intro chunk mem
  obtain ⟨byte, inPiece, rfl⟩ := List.mem_map.mp mem
  exact covered byte inPiece

theorem encodePiece?_total {ranks : RankLookup} {piece : Bytes}
    (covered : ∀ byte ∈ piece, ∃ rank, ranks [byte] = some rank) :
    ∃ ids, encodePiece? ranks piece = some ids := by
  cases piece with
  | nil => exact ⟨[], rfl⟩
  | cons byte rest =>
    cases hit : ranks (byte :: rest) with
    | some rank => exact ⟨[rank], by simp [encodePiece?, hit]⟩
    | none => simpa [encodePiece?, hit] using encodeMerges?_total covered

private theorem mapM_inverse {α β : Type} {f : α → Option β} {g : β → Option α}
    (agree : ∀ ⦃x y⦄, f x = some y → g y = some x) {xs : List α} {ys : List β}
    (hit : xs.mapM f = some ys) : ys.mapM g = some xs := by
  induction xs generalizing ys with
  | nil =>
    have eq : ys = [] := (Option.some.inj hit).symm
    subst ys
    rfl
  | cons x xs ih =>
    cases head : f x with
    | none => simp [List.mapM_cons, head] at hit
    | some y =>
      cases tail : xs.mapM f with
      | none => simp [List.mapM_cons, head, tail] at hit
      | some rest =>
        have eq : y :: rest = ys := by simpa [List.mapM_cons, head, tail] using hit
        subst ys
        simp [List.mapM_cons, agree head, ih tail]

theorem decode?_encodeMerges? {ranks : RankLookup} {spellings : ByteLookup}
    (agree : ∀ ⦃bytes rank⦄, ranks bytes = some rank → spellings rank = some bytes)
    {piece : Bytes} {ids : List UInt32} (h : encodeMerges? ranks piece = some ids) :
    decode? spellings ids = some piece := by
  rw [decode?, mapM_inverse agree h, Option.map_some, segment_flatten]

theorem decode?_encodePiece? {ranks : RankLookup} {spellings : ByteLookup}
    (agree : ∀ ⦃bytes rank⦄, ranks bytes = some rank → spellings rank = some bytes)
    {piece : Bytes} {ids : List UInt32} (h : encodePiece? ranks piece = some ids) :
    decode? spellings ids = some piece := by
  cases piece with
  | nil =>
    have eq : ids = [] := (Option.some.inj h).symm
    subst ids
    rfl
  | cons byte rest =>
    cases hit : ranks (byte :: rest) with
    | none => exact decode?_encodeMerges? agree (by simpa [encodePiece?, hit] using h)
    | some rank =>
      have eq : ids = [rank] := by simpa [encodePiece?, hit] using h.symm
      subst ids
      simp [decode?, List.mapM_cons, agree hit]

end Silmaril.Proofs.Formats.Tokenization.BPE
