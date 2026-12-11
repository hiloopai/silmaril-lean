module

public import Silmaril.Apps.Sqlar.Parents
public import Silmaril.Formats.Sqlite.Sqlar.Native.Image
import Silmaril.Formats.Sqlite.Sqlar.Native.Thms
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.Front
import Silmaril.Proofs.Apps.Sqlar.Replay
import Silmaril.Proofs.Apps.Sqlar.Put
import Silmaril.Proofs.Apps.Sqlar.Frames
import Silmaril.Proofs.Apps.Sqlar.OneFile
import Silmaril.Proofs.Apps.Sqlar.FlatFiles
import Silmaril.Proofs.Apps.Sqlar.OneDir
import Silmaril.Proofs.Apps.Sqlar.Parents

public section
namespace Silmaril.Apps.Sqlar
open Formats.Sqlite.Sqlar

/-! ## From argument tokens to a call -/

theorem no_environment (sh : Bool) : (grammar sh).envVars = [] := by
  cases sh <;> decide

theorem translate_iff (sh : Bool) (m : Cli.Matches) (c : Call) :
    translate sh m = .ok c ↔ Translates sh m c :=
  Proofs.Apps.Sqlar.translate_iff sh m c

theorem parse_iff (argv : List String) (c : Call) :
    parse argv = .run c ↔ Accepted argv c :=
  Proofs.Apps.Sqlar.parse_iff argv c

theorem refusal {argv : List String} {text : Option (Cli.Channel × String)} {code : UInt32}
    (h : parse argv = .stop text code) : ¬∃ c, Accepted argv c := by
  rintro ⟨c, hc⟩
  rw [(parse_iff argv c).mpr hc] at h
  cases h

theorem translation_error {sh : Bool} {m : Cli.Matches} {reason : String}
    (h : translate sh m = .error reason) :
    dispatch sh (.run m) = .stop (some (.stderr, "sqlar-lean: " ++ reason)) 2 := by
  simp [dispatch, h]

theorem resolved_options {sh : Bool} {m : Cli.Matches} {c : Call} (h : Translates sh m c) :
    c.q.dryrun = (sh && m.flag "dryrun") ∧ c.compress = (sh || !m.flag "no-compress") ∧
    c.native = m.flag "native" ∧ c.q.names = operands sh c.q.op m := by
  obtain ⟨_, _, _, _, _, _, eq⟩ := h
  rw [eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem native_only_list {argv : List String} {c : Call}
    (h : Accepted argv c) (hn : c.native) : c.q.op = .list :=
  Proofs.Apps.Sqlar.native_only_list h hn

theorem dialect_policy {argv : List String} {c : Call} (h : Accepted argv c) :
    c.q.shell = dialect argv ∧
    (c.q.shell → c.compress) ∧ (¬c.q.shell → ¬c.q.dryrun ∧ c.q.glob) ∧
    (c.q.op = .remove → c.q.names ≠ []) :=
  Proofs.Apps.Sqlar.dialect_policy h

/-! ## Listing and removal -/

theorem slice_input (c : Call) (ho : Slice c.q) :
    c.input.adds = false ∧ c.input.sources = [] ∧ c.input.confirm = c.input.edit ∧
    (c.input.edit ↔ c.q.op = .remove ∧ ¬c.q.dryrun) :=
  Proofs.Apps.Sqlar.slice_input c ho

theorem slice_ready (q : Request) (a : Archive) (ho : Slice q) :
    (∃ p, plan q a [] = .ok p) ↔ Tree a ∧ selectorsOK q a :=
  Proofs.Apps.Sqlar.slice_ready q a ho

theorem slice_plan {q : Request} {a disk : Archive} {p : Plan}
    (op : Slice q) (h : plan q a disk = .ok p) :
    p.edit = ⟨keys q a, []⟩ ∧ p.write = [] ∧ p.lines = lines q a :=
  Proofs.Apps.Sqlar.slice_plan op h

/-! ## Transaction replay -/

theorem deleteKeys_apply (ks : List String) (a : Archive) :
    deleteKeys ks (a.map Member.row) = ((Edit.mk ks []).apply a).map Member.row :=
  Proofs.Apps.Sqlar.deleteKeys_apply ks a

theorem slice_replay {q : Request} {a : Archive} {p : Plan} (ho : Slice q)
    (h : plan q a [] = .ok p) :
    effects p = packet (keys q a) [] [] ∧
    deleteKeys (keys q a) (a.map Member.row) = (p.edit.apply a).map Member.row ∧
    stdout p = (String.join ((lines q a).map (· ++ "\n"))).toUTF8 :=
  Proofs.Apps.Sqlar.slice_replay ho h

theorem commit_iff (a seen : Archive) (p : Plan) :
    answer a p seen = "commit" ↔ seen = expected a p.edit :=
  Proofs.Apps.Sqlar.commit_iff a seen p

theorem atomic_outcome {Extra : Type} (db : Database Extra) (stage : Stage)
    {q : Request} {p : Plan} (ho : Slice q) (h : plan q db.archive [] = .ok p) :
    let o := observe db (keys q db.archive) (stdout p) stage
    o.unrelated = db.unrelated ∧
      (o.rows = db.archive.map Member.row ∨ o.rows = (db.apply p.edit).archive.map Member.row) ∧
      (o.status = 0 → o.rows = (db.apply p.edit).archive.map Member.row ∧ o.out = stdout p) :=
  Proofs.Apps.Sqlar.atomic_outcome db stage ho h

theorem output_failure {Extra : Type} (db : Database Extra) (n : Nat)
    {q : Request} {p : Plan} (ho : Slice q) (h : plan q db.archive [] = .ok p) :
    observe db (keys q db.archive) (stdout p) (.outputError n) =
      ⟨(db.apply p.edit).archive.map Member.row, db.unrelated, (stdout p).extract 0 n, 1⟩ := by
  simp [observe, observeRows, (slice_replay ho h).2.1, Database.apply]

/-! ## Composition -/

theorem accepted_plan (argv : List String) (c : Call) (a : Archive) (ho : Slice c.q) :
    (parse argv = .run c ∧ ∃ p, plan c.q a [] = .ok p) ↔
      Accepted argv c ∧ Tree a ∧ selectorsOK c.q a := by
  rw [parse_iff, slice_ready _ _ ho]

theorem native_output {argv : List String} {c : Call} {bytes : Formats.Bytes}
    {rows : List Native.Slots} {a : Archive} {p : Plan}
    (hc : parse argv = .run c) (hn : c.native) (hs : Native.Source bytes rows)
    (hr : Native.read? bytes = some a) (hp : plan c.q a [] = .ok p) :
    (Native.projection a).Perm rows ∧ p.edit = {} ∧ p.write = [] ∧
      p.lines = (a.filter (selected c.q)).map (listing c.q) :=
  Native.native_listing hs hr (native_only_list ((parse_iff ..).mp hc) hn) hp

/-- No assumption that the host ran the correct DELETE sequence is needed
to characterize an authorized readback. The readback must be faithful. -/
theorem accepted_commit {argv : List String} {c : Call} {a seen : Archive} {p : Plan}
    (parsed : parse argv = .run c) (op : Slice c.q) (gate : c.input.confirm)
    (planned : plan c.q a [] = .ok p) (ack : answer a p seen = "commit") :
    Accepted argv c ∧ c.q.op = .remove ∧ ¬c.q.dryrun ∧ ¬c.native ∧
    seen.map Member.row = deleteKeys (keys c.q a) (a.map Member.row) ∧
    (∀ m, m ∈ seen ↔ m ∈ a ∧ selected c.q m = false) ∧
    p.write = [] ∧ p.lines = lines c.q a :=
  Proofs.Apps.Sqlar.accepted_commit parsed op gate planned ack

/-! ## Source admission, edit instructions and transaction readback -/

theorem adds_input (c : Call) (ho : c.q.op.adds) :
    c.input.adds ∧ c.input.sources = c.q.names ∧ c.input.compress = c.compress ∧
    (c.input.confirm ↔ ¬c.q.dryrun) :=
  Proofs.Apps.Sqlar.adds_input c ho

theorem adds_ready (q : Request) (a disk : Archive) (ho : q.op.adds) :
    (∃ p, plan q a disk = .ok p) ↔ Tree a ∧ Tree disk ∧ Tree ((edits q a disk).apply a) :=
  Proofs.Apps.Sqlar.adds_ready q a disk ho

theorem duplicate_refusal (q : Request) (a disk : Archive)
    (h : ¬(a.map Member.name).Nodup ∨ ¬(disk.map Member.name).Nodup) :
    plan q a disk = .error "invalid archive or source tree" :=
  Proofs.Apps.Sqlar.duplicate_refusal q a disk h

theorem adds_plan {q : Request} {a disk : Archive} {p : Plan}
    (ho : q.op.adds) (hp : plan q a disk = .ok p) :
    let e := edits q a disk
    p.edit = (if q.dryrun then {} else e) ∧ p.write = [] ∧
    effects p = packet p.edit.erase (instructions p.edit.put) [] ∧
    p.lines = (if q.dryrun then e.erase.map ("DELETE " ++ ·) ++ e.put.map (fun m => "PUT " ++ m.name)
      else if q.verbose then e.put.map (added q) else []) :=
  Proofs.Apps.Sqlar.adds_plan ho hp

theorem preview_replay {c : Call} {a disk : Archive} {p : Plan} (cache : Cache)
    (hd : c.q.dryrun) (hp : plan c.q a disk = .ok p) :
    ¬c.input.edit ∧ ¬c.input.confirm ∧ effects p = packet [] [] [] ∧
    replay cache p.edit.erase (instructions p.edit.put) (a.map Member.row) =
      some (a.map Member.row) :=
  Proofs.Apps.Sqlar.preview_replay cache hd hp

theorem source_binding {s : Source} {k : String} {compress : Bool} {m : Member}
    (h : fromDisk k s.mode s.mtime s.content s.candidate compress = .ok m) :
    m.content = s.content ∧ m.row = s.bindRow k (usePacked m) :=
  Proofs.Apps.Sqlar.source_binding h

/-- The logical replay keeps insertion order until the readback SELECT. -/
theorem put_replay {q : Request} {a disk : Archive} {p : Plan}
    {cache : Cache} {compress : Bool} (hc : Cached cache compress disk)
    (hp : plan q a disk = .ok p) :
    bindings cache (instructions p.edit.put) = some (p.edit.put.map Member.row) ∧
    replay cache p.edit.erase (instructions p.edit.put) (a.map Member.row) =
      some ((p.edit.apply a).map Member.row) :=
  Proofs.Apps.Sqlar.put_replay hc hp

theorem ordered_commit_iff {q : Request} {a disk seen : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (ha : a.Pairwise (fun m n => Native.byName m n)) :
    answer a p seen = "commit" ↔
      seen.Perm (p.edit.apply a) ∧ seen.Pairwise (fun m n => Native.byName m n) :=
  Proofs.Apps.Sqlar.ordered_commit_iff hp ha

/-- The gate needs a faithful readback even if the interpreter misapplied instructions.
The cache premise of `put_replay` is unnecessary for this result. -/
theorem accepted_put_commit {argv : List String} {c : Call} {a disk seen : Archive} {p : Plan}
    (parsed : parse argv = .run c) (adds : c.q.op.adds) (gate : c.input.confirm)
    (planned : plan c.q a disk = .ok p) (ack : answer a p seen = "commit") :
    Accepted argv c ∧ ¬c.q.dryrun ∧ ¬c.native ∧ p.write = [] ∧
    p.edit = edits c.q a disk ∧ seen.Perm (p.edit.apply a) ∧ (seen.map Member.name).Nodup ∧
    (∀ m, m ∈ seen ↔ (m ∈ a ∧ p.edit.keeps m.name) ∨ m ∈ p.edit.put) :=
  Proofs.Apps.Sqlar.accepted_put_commit parsed adds gate planned ack

/-- At a replaced key only the exact source member can survive. -/
theorem put_key {q : Request} {a disk seen : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (ack : answer a p seen = "commit")
    {src : Member} (hs : src ∈ p.edit.put) :
    ∀ m, m.name = src.name → (m ∈ seen ↔ m = src) :=
  Proofs.Apps.Sqlar.put_key hp ack hs

theorem update_skip {q : Request} {a disk seen : Archive} {p : Plan}
    (op : q.op = .update) (hp : plan q a disk = .ok p) (ack : answer a p seen = "commit")
    {src : Member} (hs : src ∈ disk) (skip : unchanged a src) :
    ∀ m, m.name = src.name → (m ∈ seen ↔ m ∈ a) :=
  Proofs.Apps.Sqlar.update_skip op hp ack hs skip

theorem authorized_outcome {Extra : Type} (db : Database Extra) (stage : Stage)
    {seen : Archive} {p : Plan} (ack : answer db.archive p seen = "commit") :
    let o := observeRows db (seen.map Member.row) (stdout p) stage
    let result := (expected db.archive p.edit).map Member.row
    o.unrelated = db.unrelated ∧ (o.rows = db.archive.map Member.row ∨ o.rows = result) ∧
    (o.status = 0 → o.rows = result ∧ o.out = stdout p) ∧
    (∀ n, stage = .outputError n → o.rows = result ∧ o.out = (stdout p).extract 0 n) :=
  Proofs.Apps.Sqlar.authorized_outcome db stage ack

/-! ## From the bounded snapshot bytes to the source cache -/

namespace Frames

theorem decode_sound {head body : ByteArray} {fs : List Frame}
    (h : decode? head body = some fs) : Snapshot head body fs :=
  Proofs.Apps.Sqlar.Frames.decode_sound h

theorem changed_extent {head body other : ByteArray} {fs : List Frame}
    (ok : decode? head body = some fs) (diff : other.size ≠ body.size) :
    decode? head other = none :=
  Proofs.Apps.Sqlar.Frames.changed_extent ok diff

theorem spans_member {b : ByteArray} {pos : Nat} {fs : List Frame} {f : Frame}
    (hs : Spans b pos fs) (hf : f ∈ fs) : ∃ lo hi, Span b lo f hi :=
  Proofs.Apps.Sqlar.Frames.spans_member hs hf

theorem span_sizes {b : ByteArray} {pos stop : Nat} {f : Frame}
    (h : Span b pos f stop) :
    pos < stop ∧ stop ≤ b.size ∧ f.raw.size = f.h.raw ∧ f.packed.size = f.h.packed :=
  Proofs.Apps.Sqlar.Frames.span_sizes h

theorem frame_binding {b : ByteArray} {lo hi : Nat} {f : Frame} {compress : Bool} {m : Member}
    (hs : Span b lo f hi) (hm : f.disk compress = .ok m) :
    m.content = f.source.content ∧ m.row = f.source.bindRow f.name (usePacked m) ∧
    m.row.sz = f.h.size :=
  Proofs.Apps.Sqlar.Frames.frame_binding hs hm

theorem lookup {fs : List Frame} {f : Frame} (hf : f ∈ fs)
    (unique : (fs.map Frame.name).Nodup) : cache fs f.name = some f.source :=
  Proofs.Apps.Sqlar.Frames.lookup hf unique

theorem sources_sound {i : Input} {head body : ByteArray} {disk : Archive}
    (h : sources? i head body = some disk) :
    ∃ fs, decode? head body = some fs ∧ Snapshot head body fs ∧ Blocks i.sources fs ∧
      fs.map (Frame.disk i.compress) = disk.map Except.ok ∧
      fs.map Frame.name = disk.map Member.name ∧ Cached (cache fs) i.compress disk :=
  Proofs.Apps.Sqlar.Frames.sources_sound h

theorem put_span {i : Input} {q : Request} {a disk : Archive} {head body : ByteArray}
    {p : Plan} {m : Member} (src : sources? i head body = some disk)
    (hp : plan q a disk = .ok p) (hm : m ∈ p.edit.put) :
    ∃ lo hi f, Span body lo f hi ∧ m.name = f.name ∧ m.row.sz = f.h.size ∧
      m.content = f.source.content ∧ m.row = f.source.bindRow f.name (usePacked m) :=
  Proofs.Apps.Sqlar.Frames.put_span src hp hm

theorem sources_replay {c : Call} {a disk : Archive} {head body : ByteArray} {p : Plan}
    (op : c.q.op.adds) (src : sources? c.input head body = some disk)
    (hp : plan c.q a disk = .ok p) :
    ∃ fs, decode? head body = some fs ∧ Snapshot head body fs ∧
      fs.map Frame.name = disk.map Member.name ∧
      effects p = packet p.edit.erase (instructions p.edit.put) [] ∧
      bindings (cache fs) (instructions p.edit.put) = some (p.edit.put.map Member.row) ∧
      replay (cache fs) p.edit.erase (instructions p.edit.put) (a.map Member.row) =
        some ((p.edit.apply a).map Member.row) :=
  Proofs.Apps.Sqlar.Frames.sources_replay op src hp

end Frames

/-! ## One regular file under the exclusive-create host contract -/

namespace OneFile

theorem unsafe_frame {frames : List Frames.Frame} {f : Frames.Frame}
    (hf : f ∈ frames) (unsafeName : ¬relative f.name) :
    ∃ err, frames.mapM Frames.Frame.archived = .error err :=
  Proofs.Apps.Sqlar.OneFile.unsafe_frame hf unsafeName

theorem file_frame {head body bytes : ByteArray} {frames : List Frames.Frame} {a : Archive}
    {m : Member} (dec : Frames.decode? head body = some frames)
    (adm : frames.mapM Frames.Frame.archived = .ok a) (hm : m ∈ a)
    (file : m.content = .file bytes) :
    ∃ lo hi f, Frames.Span body lo f hi ∧ f.name = m.name ∧ f.raw = bytes ∧
      m.row = ⟨f.name, f.h.mode, f.h.mtime, f.h.size, .blob f.packed⟩ ∧
      Frames.cache frames m.name = some ⟨m.row.mode, m.row.mtime, .file bytes, f.packed⟩ ∧
      (if usePacked m then Silmaril.Formats.Compression.zlibDecompress f.packed
        else some f.packed) = some bytes :=
  Proofs.Apps.Sqlar.OneFile.file_frame dec adm hm file

theorem one_iff {q : Request} {a disk : Archive} {p : Plan} {m : Member}
    (hp : plan q a disk = .ok p) :
    p.write = [m] ↔ q.op = .extract ∧ ¬q.dryrun ∧ a.filter (selected q) = [m] :=
  Proofs.Apps.Sqlar.OneFile.one_iff hp

theorem write_key {c : Call} {a disk : Archive} {p : Plan} {m : Member}
    (hp : plan c.q a disk = .ok p) (one : p.write = [m]) :
    c.q.op = .extract ∧ ¬c.q.dryrun ∧ ¬c.input.edit ∧ c.input.sources = [] ∧
    m ∈ a ∧ selected c.q m ∧ p.edit = {} ∧ effects p = packet [] [] [m.name] ∧
    p.lines = (if c.q.verbose then [m.name] else []) :=
  Proofs.Apps.Sqlar.OneFile.write_key hp one

/-- Exclusive creation cannot install any effects on an occupied key. -/
theorem exclusive (fs : Vfs) (k : String) (events : List Effect) (occupied : fs k ≠ none) :
    applyAt fs k events = fs := by
  funext n
  simp [applyAt, occupied]

theorem refusal (old : Cache) (fs : Vfs) (reserved : List String) (k : String)
    (stage : Progress) (bad : ¬component k ∨ k ∈ reserved ∨ fs k ≠ none ∨ stage = .beforeCreate) :
    trace old fs reserved k stage = [] ∧ applyAt fs k (trace old fs reserved k stage) = fs :=
  Proofs.Apps.Sqlar.OneFile.refusal old fs reserved k stage bad

theorem file_replay {head body bytes : ByteArray} {frames : List Frames.Frame}
    {c : Call} {a disk : Archive} {p : Plan} {m : Member}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan c.q a disk = .ok p) (one : p.write = [m]) (file : m.content = .file bytes)
    (flat : Flat m.name) (fs : Vfs) (reserved : List String)
    (fresh : fs m.name = none) (allowed : m.name ∉ reserved) (stage : Progress) :
    let events := trace (Frames.cache frames) fs reserved m.name stage
    let result := applyAt fs m.name events
    component m.name ∧ effects p = packet [] [] [m.name] ∧
    events = steps bytes m.row.mode m.row.mtime stage ∧
    (∀ n, n ≠ m.name → result n = fs n) ∧
    match stage with
    | .beforeCreate => result = fs
    | .writeError n => result m.name = some ⟨.file (bytes.extract 0 n), some 384, none⟩
    | .chmodError => result m.name = some ⟨.file bytes, some 384, none⟩
    | .timeError => result m.name = some ⟨.file bytes, some (m.row.mode % 512), none⟩
    | .installed => result m.name = some m.node ∧ result m.name = install fs p.write m.name :=
  Proofs.Apps.Sqlar.OneFile.file_replay dec adm hp one file flat fs reserved fresh allowed stage

end OneFile

/-! ## Extraction order, partial effects and CLI completion -/

namespace FlatFiles
open OneFile

theorem completion (fs : Vfs) (p : Plan) (reply : Option UInt32) (err : Option Nat) :
    let r := report fs p reply err
    r.fs = fs ∧ (r.status = 0 ↔ reply = some 0 ∧ err = none) ∧
    (reply ≠ some 0 → r.status = 1 ∧ r.out = .empty) ∧
    (reply = some 0 → match err with
      | none => r.out = stdout p
      | some n => r.status = 1 ∧ r.out = (stdout p).extract 0 n) :=
  Proofs.Apps.Sqlar.FlatFiles.completion fs p reply err

theorem planned {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a disk : Archive} {p : Plan} (dec : Frames.decode? head body = some frames)
    (adm : frames.mapM Frames.Frame.archived = .ok a) (hp : plan c.q a disk = .ok p)
    (op : c.q.op = .extract) (live : ¬c.q.dryrun) (files : regular p.write) :
    ¬c.input.edit ∧ c.input.sources = [] ∧ p.edit = {} ∧ p.write = a.filter (selected c.q) ∧
    p.lines = (if c.q.verbose then p.write.map Member.name else []) ∧
    Ready (Frames.cache frames) p :=
  Proofs.Apps.Sqlar.FlatFiles.planned dec adm hp op live files

theorem preflight {old : Cache} {fs : Vfs} {reserved : List String} {p : Plan}
    {m : Member} (hm : m ∈ p.write) (bad : fs m.name ≠ none ∨ m.name ∈ reserved)
    (stop : Option Visit) {reply : Option UInt32} (failed : reply ≠ some 0) :
    let log := schedule old fs reserved p stop
    log = [] ∧ report (run old reserved fs log) p reply none = ⟨fs, .empty, 1⟩ :=
  Proofs.Apps.Sqlar.FlatFiles.preflight hm bad stop failed

theorem finished {old : Cache} {fs : Vfs} {reserved : List String} {p : Plan}
    (ready : Ready old p) (ok : free fs reserved (p.write.map Member.name))
    (reply : Option UInt32) (err : Option Nat) :
    let log := schedule old fs reserved p none
    let r := report (run old reserved fs log) p reply err
    log = installed p.write ∧ (∀ m ∈ p.write, r.fs m.name = some m.node) ∧
      (∀ k, k ∉ p.write.map Member.name → r.fs k = fs k) :=
  Proofs.Apps.Sqlar.FlatFiles.finished ready ok reply err

theorem interrupted {old : Cache} {fs : Vfs} {reserved : List String} {p : Plan}
    (ready : Ready old p) (ok : free fs reserved (p.write.map Member.name))
    {pre post : Archive} {m : Member} {b : ByteArray} (cut : p.write = pre ++ m :: post)
    (file : m.content = .file b) (s : Progress) {reply : Option UInt32} (failed : reply ≠ some 0) :
    let log := schedule old fs reserved p (some (m.name, s))
    let r := report (run old reserved fs log) p reply none
    log = installed pre ++ [(m.name, s)] ∧ r.status = 1 ∧ r.out = .empty ∧
      (∀ x ∈ pre, r.fs x.name = some x.node) ∧ r.fs m.name = visible m b s ∧
      (∀ x ∈ post, x.name ∉ log.map Prod.fst ∧ r.fs x.name = fs x.name) ∧
      (∀ k, k ∉ log.map Prod.fst → r.fs k = fs k) :=
  Proofs.Apps.Sqlar.FlatFiles.interrupted ready ok cut file s failed

theorem success {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a disk : Archive} {p : Plan} (dec : Frames.decode? head body = some frames)
    (adm : frames.mapM Frames.Frame.archived = .ok a) (hp : plan c.q a disk = .ok p)
    (op : c.q.op = .extract) (live : ¬c.q.dryrun) (files : regular p.write)
    (fs : Vfs) (reserved : List String) (stop : Option Visit)
    (reply : Option UInt32) (err : Option Nat)
    (faithful : reply = some 0 → free fs reserved (p.write.map Member.name) ∧ stop = none) :
    let old := Frames.cache frames
    let log := schedule old fs reserved p stop
    let r := report (run old reserved fs log) p reply err
    r.status = 0 → log = installed p.write ∧ r.out = stdout p ∧
      ∀ m ∈ p.write, r.fs m.name = install fs p.write m.name :=
  Proofs.Apps.Sqlar.FlatFiles.success dec adm hp op live files fs reserved stop reply err faithful

end FlatFiles

/-! ## One explicit directory with direct regular-file children -/

namespace OneDir

theorem planned {head body : ByteArray} {frames : List Frames.Frame} {q : Request}
    {a disk : Archive} {p : Plan} {d : Member} {xs : Archive}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan q a disk = .ok p) (op : q.op = .extract) (live : ¬q.dryrun)
    (pick : a.filter (selected q) = d :: xs) (profile : Profile d xs) :
    p.write = d :: xs ∧ p.edit = {} ∧ effects p = packet [] [] ((d :: xs).map Member.name) ∧
    Ready (Frames.cache frames) d xs :=
  Proofs.Apps.Sqlar.OneDir.planned dec adm hp op live pick profile

theorem refusal {old : Cache} {d : Member} {xs : Archive} (ready : Ready old d xs)
    (fs : Vfs) (reserved : List String) (s : OneDir.Stage)
    (bad : fs d.name ≠ none ∨ d.name ∈ reserved ∨ s = .beforeCreate) :
    run old fs reserved ((d :: xs).map Member.name) s = fs :=
  Proofs.Apps.Sqlar.OneDir.refusal ready fs reserved s bad

theorem finalized {old : Cache} {d : Member} {xs : Archive} (ready : Ready old d xs)
    {q : Request} {a disk : Archive} {p : Plan} (hp : plan q a disk = .ok p)
    (write : p.write = d :: xs) (fs : Vfs) (reserved : List String)
    (fresh : Fresh fs p.write) (allowed : d.name ∉ reserved) (s : Finalize) :
    let result := run old fs reserved (p.write.map Member.name) (.finalize s)
    (∀ m ∈ xs, result m.name = install fs p.write m.name) ∧
    (∀ k, k ∉ p.write.map Member.name → result k = fs k) ∧
    result d.name = match s with
      | .chmodError => some privateDir
      | .timeError => some ⟨.directory, some (d.row.mode % 512), none⟩
      | .installed => install fs p.write d.name :=
  Proofs.Apps.Sqlar.OneDir.finalized ready hp write fs reserved fresh allowed s

theorem first_write_error {old : Cache} {d m : Member} {xs : Archive}
    (ready : Ready old d (m :: xs)) {bytes : ByteArray} (content : m.content = .file bytes)
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs (d :: m :: xs))
    (allowed : d.name ∉ reserved) (n : Nat) :
    let result := run old fs reserved ((d :: m :: xs).map Member.name) (.firstWriteError n)
    result d.name = some privateDir ∧
    result m.name = some ⟨.file (bytes.extract 0 n), some 384, none⟩ ∧
    (∀ x ∈ xs, result x.name = none) ∧
    (∀ k, k ≠ d.name → k ≠ m.name → result k = fs k) :=
  Proofs.Apps.Sqlar.OneDir.first_write_error ready content fs reserved fresh allowed n

theorem success {head body : ByteArray} {frames : List Frames.Frame} {q : Request}
    {a disk : Archive} {p : Plan} {d : Member} {xs : Archive}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan q a disk = .ok p) (op : q.op = .extract) (live : ¬q.dryrun)
    (pick : a.filter (selected q) = d :: xs) (profile : Profile d xs)
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write) (allowed : d.name ∉ reserved) :
    let result := run (Frames.cache frames) fs reserved (p.write.map Member.name) (.finalize .installed)
    result = install fs p.write ∧ (∀ m ∈ p.write, result m.name = some m.node) ∧
    (∀ k, k ∉ p.write.map Member.name → result k = fs k) :=
  Proofs.Apps.Sqlar.OneDir.success dec adm hp op live pick profile fs reserved fresh allowed

end OneDir

/-! ## Implicit parents of selected directories and regular files -/

namespace Parents
open OneDir

theorem parent_iff {name : String} (h : Spelling name) (k : String) :
    k ∈ parents (name.splitOn "/") ↔ name.startsWith (k ++ "/") :=
  Proofs.Apps.Sqlar.Parents.parent_iff h k

theorem planned {head body : ByteArray} {frames : List Frames.Frame} {q : Request}
    {a disk : Archive} {p : Plan}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan q a disk = .ok p) (op : q.op = .extract) (live : ¬q.dryrun)
    (regular : Regular (a.filter (selected q))) :
    let old := Frames.cache frames
    let keys := p.write.map Member.name
    p.write = a.filter (selected q) ∧ p.edit = {} ∧ effects p = packet [] [] keys ∧
      Layout old p.write (phases old keys) :=
  Proofs.Apps.Sqlar.Parents.planned dec adm hp op live regular

theorem order (old : Cache) (keys : List String) :
    let l := phases old keys
    l.mkdir.Pairwise (fun x y => x ≤ y ∧ ¬x.startsWith (y ++ "/")) ∧
    l.finalize.Pairwise (fun x y => y ≤ x ∧ ¬y.startsWith (x ++ "/")) :=
  Proofs.Apps.Sqlar.Parents.order old keys

theorem preflight {old : Cache} {ms : Archive}
    (h : Layout old ms (phases old (ms.map Member.name))) (fs : Vfs) (reserved : List String) :
    let free := FlatFiles.free fs reserved (phases old (ms.map Member.name)).top
    (free ↔ ∀ k, footprint ms k → '/' ∉ k.toList → fs k = none ∧ k ∉ reserved) ∧
      (¬free → ∀ s, run old fs reserved (ms.map Member.name) s = fs) :=
  Proofs.Apps.Sqlar.Parents.preflight h fs reserved

theorem implicit_iff {old : Cache} {ms : Archive}
    (h : Layout old ms (phases old (ms.map Member.name))) (k : String) :
    let l := phases old (ms.map Member.name)
    k ∈ l.mkdir ∧ k ∉ l.finalize ↔ footprint ms k ∧ k ∉ ms.map Member.name :=
  Proofs.Apps.Sqlar.Parents.implicit_iff h k

theorem success {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Layout old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top) :
    let result := run old fs reserved (p.write.map Member.name) (.finalize .installed)
    result = install fs p.write ∧
      (∀ k, footprint p.write k → k ∉ p.write.map Member.name → result k = some privateDir) :=
  Proofs.Apps.Sqlar.Parents.success hp h fs reserved fresh free

theorem first_write_error {old : Cache} {ms : Archive}
    (h : Layout old ms (phases old (ms.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs ms)
    (free : FlatFiles.free fs reserved (phases old (ms.map Member.name)).top)
    {m : Member} {rest : Archive} {b : ByteArray}
    (first : ms.filter Member.isFile = m :: rest) (content : m.content = .file b) (n : Nat) :
    let l := phases old (ms.map Member.name)
    let result := run old fs reserved (ms.map Member.name) (.firstWriteError n)
    result m.name = some ⟨.file (b.extract 0 n), some 384, none⟩ ∧
    (∀ k ∈ l.mkdir, result k = some privateDir) ∧
    (∀ k, k ∉ l.mkdir → k ≠ m.name → result k = fs k) :=
  Proofs.Apps.Sqlar.Parents.first_write_error h fs reserved fresh free first content n

end Parents
end Silmaril.Apps.Sqlar
