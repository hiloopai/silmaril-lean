module

public import Silmaril.Apps.Sqlar.OneFile
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.Frames

public section
namespace Silmaril.Proofs.Apps.Sqlar.OneFile
open Silmaril.Apps.Sqlar Silmaril.Apps.Sqlar.OneFile Silmaril.Formats.Sqlite.Sqlar

theorem archived_order {frames : List Frames.Frame} {a : Archive}
    (adm : frames.mapM Frames.Frame.archived = .ok a) :
    frames.map Frames.Frame.archived = a.map Except.ok := by
  induction frames generalizing a with
  | nil => cases adm; rfl
  | cons f fs ih =>
    rw [List.mapM_cons] at adm
    cases hf : f.archived <;> cases ht : fs.mapM Frames.Frame.archived <;>
      simp only [hf, ht] at adm <;> cases adm
    simp [hf, ih ht]

theorem unsafe_frame {frames : List Frames.Frame} {f : Frames.Frame}
    (hf : f ∈ frames) (unsafeName : ¬relative f.name) :
    ∃ err, frames.mapM Frames.Frame.archived = .error err := by
  cases adm : frames.mapM Frames.Frame.archived with
  | error msg => exact ⟨msg, rfl⟩
  | ok a =>
    have mem : f.archived ∈ a.map Except.ok := by
      rw [← archived_order adm]
      exact List.mem_map.mpr ⟨f, hf, rfl⟩
    obtain ⟨m, _, eq⟩ := List.mem_map.mp mem
    have row := (admit_preserves eq.symm).1
    have safe := m.valid.1
    rw [row] at safe
    exact False.elim (unsafeName safe)

theorem file_frame {head body bytes : ByteArray} {frames : List Frames.Frame} {a : Archive}
    {m : Member} (dec : Frames.decode? head body = some frames)
    (adm : frames.mapM Frames.Frame.archived = .ok a) (hm : m ∈ a)
    (file : m.content = .file bytes) :
    ∃ lo hi f, Frames.Span body lo f hi ∧ f.name = m.name ∧ f.raw = bytes ∧
      m.row = ⟨f.name, f.h.mode, f.h.mtime, f.h.size, .blob f.packed⟩ ∧
      Frames.cache frames m.name = some ⟨m.row.mode, m.row.mtime, .file bytes, f.packed⟩ ∧
      (if usePacked m then Silmaril.Formats.Compression.zlibDecompress f.packed
        else some f.packed) = some bytes := by
  have mem : Except.ok m ∈ frames.map Frames.Frame.archived := by
    rw [archived_order adm]
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  obtain ⟨f, hf, ok⟩ := List.mem_map.mp mem
  have snap := Frames.decode_sound dec
  obtain ⟨lo, hi, span⟩ := Frames.spans_member snap.2.2.2.1 hf
  have cached := Frames.lookup hf snap.2.2.2.2.1
  obtain ⟨row, content⟩ := admit_preserves ok
  have raw : f.h.target = none ∧ f.h.tag = "blob" ∧ f.raw = bytes := by
    cases tgt : f.h.target <;> by_cases tag : f.h.tag = "blob" <;>
      simp_all [Frames.Frame.source]
  obtain ⟨tgt, tag, payload⟩ := raw
  simp [tgt, tag] at row
  have key : m.name = f.name := by simp [Member.name, row]
  refine ⟨lo, hi, f, span, key.symm, payload, row, ?_, ?_⟩
  · simp [key, cached, row, Frames.Frame.source, tgt, tag, payload]
  · exact (file_readback m file (by simp [row])).2

theorem one_iff {q : Request} {a disk : Archive} {p : Plan} {m : Member}
    (hp : plan q a disk = .ok p) :
    p.write = [m] ↔ q.op = .extract ∧ ¬q.dryrun ∧ a.filter (selected q) = [m] := by
  obtain ⟨_, _, _, _, _, eq⟩ := (plan_iff ..).mp hp
  by_cases dry : q.dryrun <;> by_cases op : q.op = .extract <;>
    simp [eq, dry, op, proposal, preview, extracted]

theorem write_key {c : Call} {a disk : Archive} {p : Plan} {m : Member}
    (hp : plan c.q a disk = .ok p) (one : p.write = [m]) :
    c.q.op = .extract ∧ ¬c.q.dryrun ∧ ¬c.input.edit ∧ c.input.sources = [] ∧
    m ∈ a ∧ selected c.q m ∧ p.edit = {} ∧ effects p = packet [] [] [m.name] ∧
    p.lines = (if c.q.verbose then [m.name] else []) := by
  obtain ⟨op, live, picked⟩ := (one_iff hp).mp one
  obtain ⟨_, hm, sel, _⟩ := (plan_safe hp).2 m (by simp [one])
  have eq := ((plan_iff ..).mp hp).2.2.2.2.2
  simp only [ite_eq_right live] at eq
  simp [Call.input, op, live, Op.adds, hm, sel, effects, eq, proposal, extracted, picked,
    edits, instructions]

theorem refusal (old : Cache) (fs : Vfs) (reserved : List String) (k : String)
    (stage : Progress) (bad : ¬component k ∨ k ∈ reserved ∨ fs k ≠ none ∨ stage = .beforeCreate) :
    trace old fs reserved k stage = [] ∧ applyAt fs k (trace old fs reserved k stage) = fs := by
  have empty : trace old fs reserved k stage = [] := by
    rcases bad with bad | bad | bad | rfl
    · simp [trace, bad]
    · simp [trace, bad]
    · simp [trace, Option.isSome_iff_ne_none, bad]
    · unfold trace
      split
      · rfl
      · split <;> rfl
  refine ⟨empty, ?_⟩
  funext n
  by_cases e : n = k <;> simp [applyAt, empty, e]

private theorem low_bits (mode : Nat) : mode &&& 511 = mode % 512 :=
  Nat.and_two_pow_sub_one_eq_mod mode 9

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
    | .installed => result m.name = some m.node ∧ result m.name = install fs p.write m.name := by
  obtain ⟨_, _, _, _, hm, _, _, msg, _⟩ := write_key hp one
  obtain ⟨_, _, _, _, _, _, _, cache, _⟩ := file_frame dec adm hm file
  have safe := member_component m m.name (by rw [flat]; simp)
  have order : trace (Frames.cache frames) fs reserved m.name stage =
      steps bytes m.row.mode m.row.mtime stage := by
    simp [trace, flat, safe, fresh, allowed, cache]
  refine ⟨safe, msg, order, fun n hn => by simp [applyAt, hn], ?_⟩
  have full := install_member hp fs (m := m) (by simp [one])
  cases stage with
  | beforeCreate => exact (refusal _ _ _ _ _ (.inr (.inr (.inr rfl)))).2
  | writeError _ | chmodError | timeError | installed =>
    simp [order, steps, low_bits, applyAt, fresh, step, full, Member.node, file]

end Silmaril.Proofs.Apps.Sqlar.OneFile
