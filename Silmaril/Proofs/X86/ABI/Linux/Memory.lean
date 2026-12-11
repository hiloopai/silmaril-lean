module

public import Silmaril.X86.ABI.Linux.Defs

public section

namespace Silmaril.X86.ABI.Linux.Proofs

theorem shorten_capacity (vs : List Iovec) (n : Nat) :
    Iovec.capacity (Iovec.shorten vs n) = min (Iovec.capacity vs) n := by
  induction vs generalizing n with
  | nil => simp [Iovec.capacity, Iovec.shorten]
  | cons v vs ih =>
    simp only [Iovec.shorten, Iovec.capacity, List.map_cons, List.sum_cons] at *
    rw [ih]
    omega

theorem shorten_bases (vs : List Iovec) (n : Nat) :
    (Iovec.shorten vs n).map Iovec.base = vs.map Iovec.base := by
  induction vs generalizing n with
  | nil => rfl
  | cons v vs ih => simp [Iovec.shorten, ih]

theorem shorten_full (vs : List Iovec) (n : Nat) (h : Iovec.capacity vs ≤ n) :
    Iovec.shorten vs n = vs := by
  induction vs generalizing n with
  | nil => rfl
  | cons v vs ih =>
    change v.length + Iovec.capacity vs ≤ n at h
    rw [Iovec.shorten, ih _ (by omega), min_eq_left (by omega)]

theorem first_nul {s : Signature} (q : Query s) (p fuel k n : Nat)
    (h : q.stringSize p fuel k = .ok n) :
    k < n ∧ n ≤ k + fuel ∧ q.scalar q.before (p + (n - 1)) 1 = some 0 ∧
      ∀ j, k ≤ j → j + 1 < n → ∃ v, q.scalar q.before (p + j) 1 = some v ∧ v ≠ 0 := by
  induction fuel generalizing k with
  | zero => simp [Query.stringSize] at h
  | succ fuel ih =>
    simp only [Query.stringSize] at h
    split at h
    · contradiction
    cases hs : q.scalar q.before (p + k) 1 with
    | none => simp [hs] at h
    | some v =>
      cases v with
      | zero =>
        simp [hs] at h
        subst n
        exact ⟨by omega, by omega, hs, fun _ _ _ => by omega⟩
      | succ v =>
        simp only [hs] at h
        obtain ⟨lo, hi, last, earlier⟩ := ih (k+1) h
        refine ⟨by omega, by omega, last, ?_⟩
        intro j hj hj'
        by_cases he : j = k
        · subst j
          exact ⟨_, hs, by omega⟩
        · exact earlier j (by omega) hj'

private theorem rule_pending {s : Signature} (q : Query s) {rule : Rule} {issue : Obligation}
    (hr : rule ∈ s.rules) (h : Effect.pending issue ∈ q.applyRule rule) :
    issue ∈ q.footprint.issues := by
  apply List.mem_flatMap.mpr
  refine ⟨.pending issue, ?_, by simp [Effect.issues]⟩
  unfold Query.footprint Query.evaluate
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨rule, hr, h⟩

theorem recvfrom_overlap {s : Signature} (q : Query s)
    (hr : Rule.socketOutput 4 5 true ∈ s.rules) (hn : s.name = "recvfrom")
    (addr : q.args.nat 4 ≠ 0)
    (hazard : Iovec.overlaps ⟨q.args.nat 5, 4⟩ ⟨q.args.nat 1, q.args.nat 2⟩ = true) :
    ⟨some 5, some (q.args.nat 5), .metadataOverlap⟩ ∈ q.footprint.issues := by
  apply rule_pending q hr
  simp [Query.applyRule, Query.socketOutput, addr, hn, hazard, Query.pending]

theorem short_batch {s : Signature} (q : Query s) (receive : Bool) (n : Nat)
    (hr : Rule.messages receive ∈ s.rules) (result : q.success? = some n)
    (short : n < q.messageLimit receive) :
    ⟨some 1, some (q.args.nat 1 + n * (8 * s.mode.pointerBytes)), .possibleAttempt n⟩ ∈
      q.footprint.issues := by
  apply rule_pending q hr
  simp [Query.applyRule, Query.messages, Query.transferred, result, min_eq_right short.le,
    short, Query.possibleMessage, Query.pending]

theorem uncovered_pending {s : Signature} (q : Query s) (rules : List Rule) (i : Slot)
    (h : i ∈ s.uncovered rules) :
    Effect.pending ⟨some i, some (q.args.nat i), .external (s.field i).cType⟩ ∈ q.evaluate rules := by
  unfold Query.evaluate
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨i, h, by simp [Query.pending]⟩

theorem fetch_permitted {s : Signature} (q : Query s) (mem : Process.Memory)
    (access : Process.Access) (p n : Nat) (data : Payload n)
    (h : q.fetch (.ofMemory mem access) p n = some data) :
    mem.Permitted access p n ∧ mem.readWith access p n = some data.val := by
  unfold Query.fetch at h
  split at h
  · unfold Snapshot.ofMemory Snapshot.ofReader at h
    cases hb : mem.readWith access p n with
    | none => simp [hb] at h
    | some bs =>
      have hn := Process.Memory.readWith_length hb
      simp [hb, hn] at h
      subst data
      exact ⟨Process.Memory.readWith_permitted hb, rfl⟩
  · contradiction

theorem fetch_written {s : Signature} (q : Query s) (pre post : Process.Memory)
    (p n : Nat) (data : Payload n) (h : q.fetch (.written pre post) p n = some data) :
    pre.Permitted .write p n ∧ Process.Memory.readBacking post.bytes p n = some data.val := by
  obtain ⟨ok, read⟩ := fetch_permitted q { pre with bytes := post.bytes } .write p n data h
  change pre.checkSpan .write p n = true at ok
  change (if pre.checkSpan .write p n then Process.Memory.readBacking post.bytes p n
    else none) = some data.val at read
  exact ⟨ok, by simpa only [ok, ↓reduceIte] using read⟩

theorem reply_projection (req : Call Arguments) (rax : Word) (pre post : Snapshot)
    (limits : Limits) :
    ((enrich req pre limits).replyWith? rax pre post limits).map
      ((withMemory pre limits).response req) = req.reply? rax := by
  cases req with
  | unknown => rfl
  | known s a =>
    change ((decodeReturn s rax).map (fun r => a.post r pre post limits)).map
      Postcondition.result = decodeReturn s rax
    cases decodeReturn s rax <;> rfl

end Silmaril.X86.ABI.Linux.Proofs
