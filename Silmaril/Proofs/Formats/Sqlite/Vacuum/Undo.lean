module

public import Silmaril.Formats.Sqlite.Vacuum.Undo.Spec
import Silmaril.Formats.Sqlite.File.Thms
import Silmaril.Formats.Sqlite.File.View.Materialize.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Vacuum.Undo

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Vacuum.Undo

private theorem size_bounds {n : Nat} (h : File.validPageSize n = true) :
    512 ≤ n ∧ n ≤ 65536 := by
  simp [File.validPageSize] at h
  omega

private theorem parsed_size {source : Bytes} {hdr : File.Header}
    (h : File.parseHeader? source = some hdr) : File.validPageSize hdr.pageSize = true := by
  have h := ((Option.ite_none_left_eq_some (p := source.length < 100)).mp h).2
  simp only [bind, Option.bind_eq_some_iff, ite_eq_iff,
    reduceCtorEq, and_false, false_or, pure, Option.some.injEq] at h
  grind

private theorem parsed {source : Bytes} {db : File.Image}
    (h : File.parse? source = some db) (complete : db.pageCount = db.physicalPageCount) :
    db.source = source ∧ File.validPageSize db.header.pageSize = true ∧
    0 < db.pageCount ∧ db.pageCount < 4294967295 ∧ source.length = db.pageCount * db.header.pageSize := by
  simp only [File.parse?, bind, Option.bind_eq_some_iff, ite_eq_iff,
    reduceCtorEq, and_false, false_or, Option.some.injEq] at h
  obtain ⟨hdr, ok, rem, guards, rfl⟩ := h
  simp at rem guards
  dsimp only at complete ⊢
  refine ⟨rfl, parsed_size ok, by omega, by omega, ?_⟩
  rw [complete, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero rem)]

private theorem page_data {db : File.Image} {p : File.View} {k : Nat}
    (h : db.page? (k + 1) = some p) :
    p.materialize.toList = (db.source.toList.drop (k * db.header.pageSize)).take db.header.pageSize := by
  obtain ⟨_, _, src, off, len⟩ := db.page?_spec _ p h
  simp [File.View.materialize, Bytes.toList, ByteArray.data_extract, Array.toList_extract,
    src, off, len]

private theorem checksum_samples (seed : UInt32) (p : File.View) :
    checksum seed p =
      (List.range' 1 ((p.length - 1) / 200)).foldl
        (fun s i => s + ((p.get? (p.length - 200 * i)).getD 0).toUInt32) seed := by
  simp [checksum, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl]

theorem sample_bounds {i length : Nat}
    (hi : i ∈ List.range' 1 ((length - 1) / 200)) :
    0 < length - 200 * i ∧ length - 200 * i < length := by
  simp [List.mem_range'] at hi
  omega

private theorem fold_sum (p : File.View) (seed : UInt32) (is : List Nat)
    (inside : ∀ i ∈ is, p.length - 200 * i < p.length) :
    (is.foldl (fun s i => s + ((p.get? (p.length - 200 * i)).getD 0).toUInt32) seed).toNat =
      (seed.toNat + (is.map (fun i =>
        (p.materialize.toList[p.length - 200 * i]?.getD 0).toNat)).sum) % 2^32 := by
  induction is generalizing seed with
  | nil => simp [Nat.mod_eq_of_lt seed.toNat_lt]
  | cons i xs ih =>
    have hi := inside i (by simp)
    have rest : ∀ j ∈ xs, p.length - 200 * j < p.length := fun j hj => inside j (by simp [hj])
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih _ rest, UInt32.toNat_add, File.View.materialize_get? p _ hi]
    simp [Nat.add_assoc]

theorem checksum_eq_sum (nonce : UInt32) (p : File.View) :
    (checksum nonce p).toNat = sampledSum nonce p.materialize.toList := by
  rw [checksum_samples, sampledSum, Bytes.length_toList, File.View.materialize_length]
  exact fold_sum p nonce _ (fun _ hi => (sample_bounds hi).2)

private theorem word (out : Bytes) (pre post : List UInt8) (value : Nat)
    (fits : value < 4294967296)
    (h : out.toList = pre ++ File.Write.be 4 value ++ post) :
    (File.View.ofBytes out).be? pre.length 4 = some value := by
  let v := File.View.ofBytes out
  have get (i : Nat) (hi : i < 4) :
      v.get? (pre.length + i) = (File.Write.be 4 value)[i]? := by
    have bounded : pre.length + i < out.length := by
      rw [Bytes.length_eq_toList_length, h]
      simp only [List.length_append, File.Write.be_length]
      omega
    simp only [v, File.View.ofBytes, File.View.get?, bounded, ↓reduceIte, Nat.zero_add]
    have eq : out.data[pre.length + i]? = out.toList[pre.length + i]? := by
      rw [Bytes.toList, Array.getElem?_toList, getElem?_pos out.data _ bounded,
        getElem?_pos out.data.data _ bounded]
      rfl
    rw [eq]
    rw [h, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using hi)]
  have a := get 0 (by decide)
  rw [Nat.add_zero] at a
  have b := get 1 (by decide)
  have c := get 2 (by decide)
  have d := get 3 (by decide)
  change v.be? pre.length 4 = some value
  simp [File.View.be?, show List.range 4 = [0, 1, 2, 3] by rfl, List.foldlM,
    a, b, c, d, File.Write.be, UInt8.toNat_ofNat']
  omega

private def recordBytes (nonce : UInt32) (n : Nat) (p : File.View) :=
  File.Write.be 4 n ++ p.materialize.toList ++ File.Write.be 4 (checksum nonce p).toNat

/-- Induction invariant for the encoder loop. Each successful step appends one
record and advances the page number by one. -/
private inductive Records (db : File.Image) (nonce : UInt32) : Nat → Nat → List UInt8 → Prop
  | nil (n) : Records db nonce n 0 []
  | cons {n count p rest} (read : db.page? n = some p) (more : Records db nonce (n + 1) count rest) :
      Records db nonce n (count + 1) (recordBytes nonce n p ++ rest)

variable {db : File.Image} {nonce : UInt32}

private def step (db : File.Image) (nonce : UInt32) (n : Nat) (acc : ByteArray) :
    Option (ForInStep ByteArray) := do
  let page ← db.page? n
  return .yield (acc ++ (Bytes.ofList (File.Write.be 4 n)).data ++ page.materialize.data ++
    (Bytes.ofList (File.Write.be 4 (checksum nonce page).toNat)).data)

private theorem loop {first count : Nat} {init out : ByteArray}
    (h : forIn (List.range' first count) init (step db nonce) = some out) :
    ∃ body, Records db nonce first count body ∧ out.data.toList = init.data.toList ++ body := by
  induction count generalizing first init with
  | zero =>
      have e : init = out := Option.some.inj h
      exact ⟨[], .nil _, by simp [e]⟩
  | succ n ih =>
      rw [List.range'_succ, List.forIn_cons] at h
      cases hp : db.page? first with
      | none => simp [step, hp] at h
      | some page =>
        simp only [step, hp, bind, Option.bind_some, pure] at h
        obtain ⟨rest, hs, e⟩ := ih h
        refine ⟨_, .cons hp hs, ?_⟩
        simpa [recordBytes, ByteArray.data_append, Bytes.toList, Bytes.ofList, List.append_assoc] using e

private theorem record_length {n : Nat} {p : File.View} (hp : db.page? n = some p) :
    (recordBytes nonce n p).length = db.header.pageSize + 8 := by
  simp [recordBytes, File.View.materialize_length, (db.page?_spec n p hp).2.2.2.2]
  omega

private theorem body_length {n count : Nat} {xs : List UInt8} (h : Records db nonce n count xs) :
    xs.length = count * (db.header.pageSize + 8) := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    rw [List.length_append, record_length hp, ih, Nat.succ_mul]
    omega

/-- Split a run at the requested slot to identify the exact byte offset. -/
private theorem member {n count : Nat} {xs : List UInt8} (h : Records db nonce n count xs)
    (i : Nat) (hi : i < count) :
    ∃ page pre post, db.page? (n + i) = some page ∧ pre.length = i * (db.header.pageSize + 8) ∧
      xs = pre ++ recordBytes nonce (n + i) page ++ post := by
  induction h generalizing i with
  | nil => omega
  | cons hp rest ih =>
    cases i with
    | zero => exact ⟨_, [], _, hp, by simp, rfl⟩
    | succ i =>
      obtain ⟨page, pre, post, he, hl, e⟩ := ih i (by omega)
      rename_i n count p restBytes
      have shift : n + 1 + i = n + (i + 1) := by omega
      rw [shift] at he e
      refine ⟨page, recordBytes nonce n p ++ pre, post, he, ?_, ?_⟩
      · rw [List.length_append, record_length hp, hl, Nat.succ_mul]
        omega
      · simp only [e, List.append_assoc]

private theorem words (out : Bytes) (pre post : List UInt8) (ns : List Nat)
    (fits : ∀ n ∈ ns, n < 4294967296)
    (h : out.toList = pre ++ ns.flatMap (File.Write.be 4) ++ post) :
    (List.range' pre.length ns.length 4).map (fun off => (File.View.ofBytes out).be? off 4)
      = ns.map some := by
  induction ns generalizing pre with
  | nil => simp
  | cons n ns ih =>
    simp only [List.length_cons, List.range'_succ, List.map_cons]
    have first := word out pre (ns.flatMap (File.Write.be 4) ++ post) n (fits n (by simp))
      (by simpa [List.append_assoc] using h)
    rw [first]
    have rest := ih (pre ++ File.Write.be 4 n) (fun a ha => fits a (by simp [ha]))
      (by simpa [List.append_assoc] using h)
    simpa using rest

private theorem window (a b c : List UInt8) :
    ((a ++ b ++ c).drop a.length).take b.length = b := by simp

private theorem framing {source journal : Bytes} {sector : Nat}
    (h : encode? source sector nonce = some journal) :
    ∃ db body, File.parse? source = some db ∧
      db.header.readVersion = 1 ∧ db.header.writeVersion = 1 ∧
      db.pageCount = db.physicalPageCount ∧ db.pageCount < db.header.lockPage ∧
      File.validPageSize sector = true ∧ Records db nonce 1 db.pageCount body ∧
      journal.toList = (header db.pageCount db.header.pageSize sector nonce).toList ++
        body ++ List.replicate 8 0 := by
  simp only [encode?, bind, Option.bind_eq_some_iff] at h
  obtain ⟨im, hp, _, ver, _, cnt, _, sec, raw, hs, hout⟩ := h
  simp [guard] at ver cnt sec
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hs
  simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one] at hs
  obtain ⟨body, recs, he⟩ := loop (db := im) (nonce := nonce) hs
  refine ⟨im, body, hp, ver.1, ver.2, cnt.1, cnt.2, sec, recs, ?_⟩
  rw [← Option.some.inj hout]
  simp [Bytes.toList, Bytes.ofList, ByteArray.data_append, he]

private theorem entry (sector : Nat) (journal : Bytes) (k : Nat) (p : File.View)
    (hp : db.page? (k + 1) = some p) (hk : k + 1 < 4294967296) (pre post : List UInt8)
    (atSlot : pre.length = sector + k * (db.header.pageSize + 8))
    (bytes : journal.toList = pre ++ recordBytes nonce (k + 1) p ++ post) :
    RecordAt db sector nonce journal k := by
  have len := (db.page?_spec _ p hp).2.2.2.2
  have payload := page_data hp
  let key := File.Write.be 4 (k + 1)
  let sum := (checksum nonce p).toNat
  have num := word journal pre (p.materialize.toList ++ File.Write.be 4 sum ++ post) (k + 1) hk
    (by simpa [recordBytes, sum, List.append_assoc] using bytes)
  have check := word journal (pre ++ key ++ p.materialize.toList) post sum
    (UInt32.toNat_lt _) (by simpa [recordBytes, sum, key, List.append_assoc] using bytes)
  refine ⟨p, hp, payload, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← payload, Bytes.length_toList, File.View.materialize_length, len]
  · rw [← payload, checksum_eq_sum]
  · have part := window pre (recordBytes nonce (k + 1) p) post
    rw [← bytes, atSlot, record_length hp] at part
    simpa only [recordBytes, payload] using part
  · simpa only [atSlot] using num
  · simpa only [List.length_append, key, File.Write.be_length, Bytes.length_toList,
      File.View.materialize_length, len, atSlot] using check

theorem encode_layout {source journal : Bytes} {sector : Nat}
    (h : encode? source sector nonce = some journal) :
    ∃ db, Layout source sector nonce journal db := by
  obtain ⟨db, body, hp, r, w, complete, lock, hs, recs, he⟩ := framing h
  obtain ⟨orig, valid, pos, small, sz⟩ := parsed hp complete
  have sb := size_bounds hs
  have pb := size_bounds valid
  let head := (header db.pageCount db.header.pageSize sector nonce).toList
  let tail : List UInt8 := List.replicate 8 0
  change journal.toList = head ++ body ++ tail at he
  have hl : head.length = sector := by
    simp [head, header, magic]
    omega
  have bl := body_length recs
  refine ⟨db, hp, orig, ⟨r, w⟩, ⟨hs, valid⟩, ⟨pos, small, lock⟩, complete, sz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change journal.toList.take sector = head
    rw [he, List.append_assoc, ← hl]
    simp
  · simp [he, head, header, magic]
  · let ns := [db.pageCount, nonce.toNat, db.pageCount, sector, db.header.pageSize]
    have fits : ∀ n ∈ ns, n < 4294967296 := by
      have := nonce.toNat_lt
      simp [ns]
      omega
    exact words journal magic (List.replicate (sector - 28) 0 ++ body ++ tail) ns fits
      (by simpa only [head, header, Bytes.toList_ofList, List.append_assoc] using he)
  · intro k hk
    obtain ⟨p, pre, post, read, off, e⟩ := member recs k hk
    rw [Nat.add_comm 1 k] at read e
    exact entry sector journal k p read (by omega) (head ++ pre) (post ++ tail)
      (by simp [hl, off]) (by simp only [he, e, List.append_assoc])
  · rw [he, ← bl, ← hl, ← List.length_append]
    simp [tail]
  · rw [Bytes.length_eq_toList_length, he, List.length_append, List.length_append, hl, bl]
    rfl

theorem truncated {source journal : Bytes} {sector cut : Nat}
    (l : Layout source sector nonce journal db) (h : cut < source.length) :
    let first := cut / db.header.pageSize
    first < db.pageCount ∧
      ∀ j < db.pageCount - first, RecordAt db sector nonce journal (first + j) := by
  have pos : 0 < db.header.pageSize := Nat.lt_of_lt_of_le (by decide) (size_bounds l.geometry.2).1
  rw [l.sourceSize] at h
  have first := (Nat.div_lt_iff_lt_mul pos).2 h
  exact ⟨first, fun j hj => l.records _ (by omega)⟩

end Silmaril.Proofs.Formats.Sqlite.Vacuum.Undo
