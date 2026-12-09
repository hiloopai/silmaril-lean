module

public import Silmaril.Wasm.Binary.Names.Defs
public import Silmaril.Wasm.Binary.Core.DecodeSound

@[expose] public section

/-! # Proofs for the `name` section reader

Soundness of each reader against its grammar production, then the invariant of the
subsection loop: issues only accumulate, the entries kept stay well formed and in
increasing order of id, and a run that adds no issue reads exactly `Subsections`. -/

namespace Silmaril.Proofs.Wasm.Binary.Names

open Silmaril.Wasm.Binary Silmaril.Wasm.Binary.Core.Decode
open Silmaril.Wasm.Binary.Names

theorem readNameAssoc_sound : Sound NameAssoc readNameAssoc := by
  intro c a c' h
  obtain ⟨i, c₁, hi, h⟩ := bindOk h
  obtain ⟨s, c₂, hs, h⟩ := bindOk h
  cases h
  obtain ⟨hb₁, p₁, hr₁, hg₁⟩ := readU_sound 32 hi
  obtain ⟨hb₂, p₂, hr₂, hg₂⟩ := readName_sound hs
  exact ⟨hb₂.trans hb₁, p₁ ++ p₂, by simp [hr₁, hr₂], NameAssoc.mk hg₁ hg₂⟩

theorem readNameMap_sound : Sound NameMapG readNameMap := by
  intro c a c' h
  obtain ⟨m, c₁, hm, h⟩ := bindOk h
  split at h
  · rename_i hinc
    cases h
    obtain ⟨hb, p, hr, hg⟩ := readVec_sound readNameAssoc_sound hm
    exact ⟨hb, p, hr, hg, hinc⟩
  · exact (decodeError_ok h).elim

theorem readIndirectAssoc_sound : Sound IndirectAssoc readIndirectAssoc := by
  intro c a c' h
  obtain ⟨i, c₁, hi, h⟩ := bindOk h
  obtain ⟨m, c₂, hm, h⟩ := bindOk h
  cases h
  obtain ⟨hb₁, p₁, hr₁, hg₁⟩ := readU_sound 32 hi
  obtain ⟨hb₂, p₂, hr₂, hg₂⟩ := readNameMap_sound hm
  exact ⟨hb₂.trans hb₁, p₁ ++ p₂, by simp [hr₁, hr₂], IndirectAssoc.mk hg₁ hg₂⟩

theorem readIndirectNameMap_sound : Sound IndirectNameMapG readIndirectNameMap := by
  intro c a c' h
  obtain ⟨m, c₁, hm, h⟩ := bindOk h
  split at h
  · rename_i hinc
    cases h
    obtain ⟨hb, p, hr, hg⟩ := readVec_sound readIndirectAssoc_sound hm
    exact ⟨hb, p, hr, hg, hinc⟩
  · exact (decodeError_ok h).elim

/-- `readContent sh` reads contents of shape `sh`, by the grammar of that shape. -/
theorem readContent_sound (sh : Shape) :
    Sound (fun b v => ContentG b v ∧ v.shape = sh) (readContent sh) := by
  intro c a c' h
  cases sh with
  | name =>
    obtain ⟨s, c₁, hs, h⟩ := bindOk h
    cases h
    obtain ⟨hb, p, hr, hg⟩ := readName_sound hs
    exact ⟨hb, p, hr, ContentG.name hg, rfl⟩
  | map =>
    obtain ⟨m, c₁, hm, h⟩ := bindOk h
    cases h
    obtain ⟨hb, p, hr, hg⟩ := readNameMap_sound hm
    exact ⟨hb, p, hr, ContentG.map hg, rfl⟩
  | indirect =>
    obtain ⟨m, c₁, hm, h⟩ := bindOk h
    cases h
    obtain ⟨hb, p, hr, hg⟩ := readIndirectNameMap_sound hm
    exact ⟨hb, p, hr, ContentG.indirect hg, rfl⟩

/-- A cursor at the end of its input has nothing left. -/
theorem rest_eq_nil {c : Cursor} (h : c.pos = c.bytes.size) : c.rest = [] := by
  simp [Cursor.rest, h]

/-- `parseExact` succeeds only on a whole production. -/
theorem parseExact_sound {α : Type} {G : Bytes → α → Prop} {p : DecodeM α} (hp : Sound G p)
    {bs : ByteArray} {a : α} (h : parseExact p bs = .ok a) : G bs.data.toList a := by
  unfold parseExact at h
  split at h
  · rename_i a' c hrun
    split at h
    · rename_i hpos
      cases h
      obtain ⟨hb, pre, hr, hg⟩ := hp hrun
      have hnil : c.rest = [] := rest_eq_nil (by rw [hb]; exact hpos)
      rw [hnil, List.append_nil] at hr
      have h0 : (⟨bs, 0⟩ : Cursor).rest = bs.data.toList := by simp [Cursor.rest]
      rw [h0] at hr
      rw [hr]; exact hg
    · cases h
  · cases h

/-! ## One step of the subsection loop -/

/-- The entries kept are in increasing order of id, below `next`, and each is a
well-formed subsection. -/
def Good (st : ReadState) : Prop :=
  st.entries.Pairwise (fun a b => a.1 < b.1) ∧
    ∀ e ∈ st.entries, e.1 < st.next ∧ ∃ b, Subsection b e

theorem good_init : Good ({} : ReadState) := ⟨List.Pairwise.nil, by simp⟩

theorem step_issues_le (st : ReadState) (off id : Nat) (body : ByteArray) :
    st.issues.length ≤ (st.step off id body).issues.length := by
  unfold ReadState.step
  split
  · simp
  · split
    · simp
    · split <;> simp

/-- A step that records no issue keeps a well-formed subsection. -/
theorem step_clean {st : ReadState} {off id : Nat} {body : ByteArray}
    (h : (st.step off id body).issues.length = st.issues.length) :
    ∃ sh v, shapeOf? id = some sh ∧ st.next ≤ id ∧ parseExact (readContent sh) body = .ok v ∧
      st.step off id body = ReadState.mk (id + 1) (st.entries ++ [(id, v)]) st.issues := by
  unfold ReadState.step at h ⊢
  split at h
  · simp at h
  · rename_i sh hsh
    split at h
    · simp at h
    · rename_i hlt
      split at h
      · rename_i v hv
        refine ⟨sh, v, hsh, by omega, hv, ?_⟩
        simp [hlt]
      · simp at h

theorem step_good {st : ReadState} {off id : Nat} {body : ByteArray} (hg : Good st)
    (hid : id < 256) (hsz : body.size < 2 ^ 32) : Good (st.step off id body) := by
  obtain ⟨hp, he⟩ := hg
  unfold ReadState.step
  split
  · exact ⟨hp, he⟩
  · rename_i sh hsh
    split
    · exact ⟨hp, he⟩
    · rename_i hlt
      split
      · rename_i v hv
        have hc := parseExact_sound (readContent_sound sh) hv
        obtain ⟨lb, hlb⟩ := UN.exists_of_lt (N := 32) (by decide) hsz
        have hn : (UInt8.ofNat id).toNat = id := by
          exact Nat.mod_eq_of_lt hid
        have hsub : Subsection ([UInt8.ofNat id] ++ lb ++ body.data.toList) (id, v) := by
          have := Subsection.mk (n := UInt8.ofNat id) hlb Array.length_toList.symm
            (by rw [hn, hsh, hc.2]) hc.1
          rwa [hn] at this
        refine ⟨?_, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨hp, List.pairwise_singleton _ _, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at hb
          subst hb
          have := (he a ha).1
          simp only
          omega
        · intro e hmem
          rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | rfl
          · have := he e hmem
            exact ⟨by simp only; omega, this.2⟩
          · exact ⟨by simp, _, hsub⟩
      · refine ⟨hp, fun e hmem => ?_⟩
        have := he e hmem
        exact ⟨by simp only; omega, this.2⟩

/-! ## The subsection loop -/

theorem get_run (c : Cursor) : (get : DecodeM Cursor).run c = .ok (c, c) := rfl

/-- What a successful run of the loop guarantees. -/
theorem readSubsections_ok (fuel : Nat) :
    ∀ {st st' : ReadState} {c c' : Cursor}, (readSubsections fuel st).run c = .ok (st', c') →
      c'.bytes = c.bytes ∧ ∃ pre, c.rest = pre ++ c'.rest ∧
        st.issues.length ≤ st'.issues.length ∧ (Good st → Good st') ∧
        (st'.issues.length = st.issues.length →
          ∃ es, st'.entries = st.entries ++ es ∧ Subsections st.next pre es) := by
  induction fuel with
  | zero =>
    intro st st' c c' h
    cases h
    exact ⟨rfl, [], rfl, Nat.le_refl _, id, fun _ => ⟨[], by simp, Subsections.nil⟩⟩
  | succ fuel ih =>
    intro st st' c c' h
    obtain ⟨r, c₀, h₀, h⟩ := bindOk (show (remaining >>= _).run c = _ from h)
    rw [remaining_run] at h₀
    cases h₀
    split at h
    · cases h
      exact ⟨rfl, [], rfl, Nat.le_refl _, id, fun _ => ⟨[], by simp, Subsections.nil⟩⟩
    · obtain ⟨cg, c₁, hg, h⟩ := bindOk h
      rw [get_run] at hg
      cases hg
      obtain ⟨b, c₂, hb, h⟩ := bindOk h
      obtain ⟨size, c₃, hsize, h⟩ := bindOk h
      obtain ⟨body, c₄, hbody, h⟩ := bindOk h
      obtain ⟨hb₁, hr₁⟩ := readByte_ok hb
      obtain ⟨hb₂, p₂, hr₂, hg₂⟩ := readU_sound 32 hsize
      obtain ⟨hb₃, p₃, hr₃, hp₃, hl₃⟩ := readBytes_sound size hbody
      obtain ⟨hb₄, pre, hr₄, hle, hgood, hclean⟩ := ih h
      have hsz : body.size < 2 ^ 32 := by
        have := UN.lt_two_pow hg₂
        rw [← hl₃, hp₃, Array.length_toList] at this
        exact this
      have hid : b.toNat < 256 := b.toNat_lt
      refine ⟨by rw [hb₄, hb₃, hb₂, hb₁], [b] ++ p₂ ++ p₃ ++ pre,
        by simp [hr₁, hr₂, hr₃, hr₄], ?_, fun hg => hgood (step_good hg hid hsz), ?_⟩
      · exact Nat.le_trans (step_issues_le _ _ _ _) hle
      · intro heq
        have hs := step_issues_le st c.pos b.toNat body
        have hstep : (st.step c.pos b.toNat body).issues.length = st.issues.length := by omega
        obtain ⟨es, hes, hsubs⟩ := hclean (by omega)
        obtain ⟨sh, v, hsh, hk, hv, hst⟩ := step_clean hstep
        rw [hst] at hes hsubs
        have hc := parseExact_sound (readContent_sound sh) hv
        have hsub : Subsection ([b] ++ p₂ ++ body.data.toList) (b.toNat, v) :=
          Subsection.mk hg₂ (by rw [← hl₃, hp₃])
            (by rw [hsh, hc.2]) hc.1
        refine ⟨(b.toNat, v) :: es, by simp [hes], ?_⟩
        have := Subsections.cons hk hsub hsubs
        simpa [hp₃, List.append_assoc] using this

/-! ## The payload reader -/

theorem readNameData_run {p : ByteArray} {r : Report} (h : readNameData p = .ok r) :
    ∃ st c, (readSubsections p.size {}).run ⟨p, 0⟩ = .ok (st, c) ∧ c.pos = p.size ∧
      r = { entries := st.entries, issues := st.issues } := by
  unfold readNameData at h
  split at h
  · rename_i st c hrun
    split at h
    · cases h; exact ⟨st, c, hrun, by assumption, rfl⟩
    · cases h
  · cases h

theorem readNameData_good {p : ByteArray} {r : Report} (h : readNameData p = .ok r) :
    r.entries.Pairwise (fun a b => a.1 < b.1) ∧ ∀ e ∈ r.entries, ∃ b, Subsection b e := by
  obtain ⟨st, c, hrun, -, rfl⟩ := readNameData_run h
  obtain ⟨-, -, -, -, hgood, -⟩ := readSubsections_ok _ hrun
  obtain ⟨hp, he⟩ := hgood good_init
  exact ⟨hp, fun e hm => (he e hm).2⟩

theorem readNameData_clean {p : ByteArray} {r : Report} (h : readNameData p = .ok r)
    (hi : r.issues = []) : NameData p.data.toList r.entries := by
  obtain ⟨st, c, hrun, hpos, rfl⟩ := readNameData_run h
  obtain ⟨hb, pre, hr, -, -, hclean⟩ := readSubsections_ok _ hrun
  obtain ⟨es, hes, hsubs⟩ := hclean (by simp at hi; simp [hi])
  have hnil : c.rest = [] := rest_eq_nil (by rw [hb]; exact hpos)
  have h0 : (⟨p, 0⟩ : Cursor).rest = p.data.toList := by simp [Cursor.rest]
  rw [hnil, List.append_nil, h0] at hr
  simp only [List.nil_append] at hes
  rw [hr, hes]
  exact hsubs

theorem readNameData_standard {p : ByteArray} {r : Report} (h : readNameData p = .ok r)
    (hc : r.conformance = .standard) : StandardNameData p.data.toList r.entries := by
  unfold Report.conformance at hc
  split at hc
  · rename_i hi
    split at hc
    · rename_i hall
      refine ⟨readNameData_clean h (List.isEmpty_iff.mp hi), fun e he => ?_⟩
      have := List.all_eq_true.mp hall e he
      simpa using this
    · cases hc
  · cases hc

end Silmaril.Proofs.Wasm.Binary.Names
