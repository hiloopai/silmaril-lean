module

public import Silmaril.Formats.Sqlite.Wal.Wire.Defs
import Silmaril.Formats.Sqlite.Wal.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Wal.Wire
open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Wal Silmaril.Formats.Sqlite.Wal.Wire

theorem unique {b : ByteArray} {l l' : Log} (v : Valid b l) (v' : Valid b l') : l = l' := by
  rcases l with ⟨h,n,m,d⟩
  rcases l' with ⟨h',n',m',d'⟩
  simp only [Valid] at v v'
  obtain ⟨_, rfl, _, _, hn, hm, rfl⟩ := v
  obtain ⟨_, rfl, _, _, hn', hm', rfl⟩ := v'
  rw [maxValidPrefix_unique _ _ _ _ hn hn', lastCommit_unique _ _ _ _ hm hm']

private theorem headerOnly {b : ByteArray} (sz : b.size = headerSize)
    (ok : headerOk b (Header.read b) = true) (ver : (Header.read b).version = formatVersion) :
    Valid b ⟨Header.read b, 0, 0, 0⟩ := by
  have bad : ¬ FrameValid b (Header.read b) 1 := by
    simp [FrameValid, frameCount, sz]
  unfold Valid
  dsimp only
  refine ⟨by omega, rfl, ok, ver, ⟨fun _ lo hi => by omega, bad⟩, ⟨.inl rfl, ?_⟩, rfl⟩
  rintro m (rfl | ⟨vp, _⟩)
  · exact Nat.le_refl _
  · by_contra hi
    exact bad (vp 1 (by omega) (by omega))

private theorem ofLog {b : ByteArray} {l : Log} (e : recover b = .log l) : Valid b l := by
  obtain ⟨sz, rest⟩ := recover_log_sound b l e
  exact ⟨Nat.le_of_lt sz, rest⟩

theorem recognize_iff (maxBytes : Nat) (b : ByteArray) (l : Log) :
    recognize? maxBytes b = some l ↔ b.size ≤ maxBytes ∧ Valid b l := by
  by_cases budget : b.size > maxBytes
  · simp [recognize?, budget, show ¬ b.size ≤ maxBytes by omega]
  simp only [recognize?, budget, ↓reduceIte, show b.size ≤ maxBytes by omega, true_and]
  by_cases sz : b.size = headerSize
  · simp only [sz, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
    split
    · next checks =>
        have v := headerOnly sz checks.1 checks.2
        exact ⟨fun e => Option.some.inj e ▸ v, fun w => congrArg some (unique v w)⟩
    · next bad =>
        constructor
        · intro e; cases e
        · rintro ⟨_, read, ok, ver, _⟩
          exact (bad ⟨read ▸ ok, read ▸ ver⟩).elim
  simp only [sz, ↓reduceIte]
  constructor
  · cases e : recover b <;> simp
    intro eq
    exact eq ▸ ofLog e
  · intro v
    have vCopy := v
    obtain ⟨ge, read, ok, ver, _⟩ := vCopy
    obtain ⟨r, e⟩ := recover_log_complete b (by omega) (read ▸ ok) (read ▸ ver)
    rw [e, unique (ofLog e) v]

private theorem preceding_spec (b : ByteArray) (h : Header) (n : Nat) :
    let i := preceding b h n
    i ≤ n ∧ (i = 0 ∨ IsCommit b h i) ∧ ∀ k, i < k → k ≤ n → ¬ IsCommit b h k := by
  induction n with
  | zero => simp [preceding]; omega
  | succ n ih =>
    simp only [preceding]
    split
    · next z =>
        refine ⟨by omega, ih.2.1, ?_⟩
        intro k lo hi
        by_cases e : k = n + 1
        · simp [IsCommit, e, z]
        · exact ih.2.2 k lo (by omega)
    · next nz => exact ⟨Nat.le_refl _, .inr nz, fun _ lo hi => by omega⟩

theorem transaction_iff {b : ByteArray} {l : Log} (v : Valid b l) (before mark : Nat) :
    transaction? b l mark = some before ↔ Transaction b l.header before mark := by
  obtain ⟨_, _, _, _, vp, _⟩ := v
  obtain ⟨le, point, gap⟩ := preceding_spec b l.header (mark - 1)
  unfold transaction?
  constructor
  · split
    · next bounds =>
        intro eq
        cases Option.some.inj eq
        have pref : ∀ i, i ≤ mark → ValidPrefix b l.header i :=
          fun _ hi _ lo upper => vp.1 _ lo (by omega)
        refine ⟨by omega, ?_, .inr ⟨pref mark (by omega), bounds.2.2⟩,
          fun k lo hi => gap k lo (by omega)⟩
        exact point.imp_right fun c => ⟨pref _ (by omega), c⟩
    · intro e; cases e
  · rintro ⟨lt, prev, endpt, noCommit⟩
    rcases endpt with z | ⟨pref, nz⟩
    · omega
    have bound : mark ≤ l.validFrames := by
      by_contra gt
      exact vp.2 (pref _ (by omega) (by omega))
    rw [ite_eq_left ⟨by omega, bound, nz⟩]
    congr 1
    rcases Nat.lt_trichotomy (preceding b l.header (mark - 1)) before with lo | eq | hi
    · rcases prev with z | ⟨_, c⟩
      · omega
      · exact (gap before lo (by omega) c).elim
    · exact eq
    · rcases point with z | c
      · omega
      · exact (noCommit _ hi (by omega) c).elim

theorem frame_iff (r : Raw) (k : Nat) :
    (r.frame? k).isSome ↔ 1 ≤ k ∧ k ≤ frameCount r.source (Header.read r.source) := by
  by_cases sz : headerSize ≤ r.source.size
  · cases k with
    | zero => simp [Raw.frame?, Raw.header?, guard, sz]; rfl
    | succ k =>
      have pos : 0 < frameSize (Header.read r.source) := by
        simp [frameSize, frameHeaderSize]
      simp only [frameCount, Nat.le_div_iff_mul_le pos, Nat.succ_mul]
      simp [Raw.frame?, Raw.header?, guard, sz, File.View.sub?, File.View.ofByteArray,
        File.View.ofBytes, Silmaril.Formats.Bytes.length, frameOffset]
      unfold frameSize
      split <;> simp <;> omega
  · simp [Raw.frame?, Raw.header?, guard, sz, frameCount, show r.source.size - headerSize = 0 by omega]
    omega

theorem frame_fields {r : Raw} {k : Nat} {f : Frame} (e : r.frame? k = some f) :
    let b := r.source
    let h := Header.read b
    let off := frameOffset h k
    f.pageNumber = pageNumber b h k ∧ f.commitSize = commitSize b h k ∧
      f.salt1 = be32 b (off + 8) ∧ f.salt2 = be32 b (off + 12) ∧
      f.stored = storedSum b h k ∧ f.page.source.data = b ∧
      f.page.start = off + frameHeaderSize ∧ f.page.length = h.pageSize := by
  simp [Raw.frame?, Raw.header?, Option.bind_eq_some_iff] at e
  obtain ⟨_, ⟨_, rfl⟩, _, page, sub, rfl⟩ := e
  simp [File.View.sub?, File.View.ofByteArray, File.View.ofBytes] at sub
  obtain ⟨_, rfl⟩ := sub
  simp

end Silmaril.Proofs.Formats.Sqlite.Wal.Wire
