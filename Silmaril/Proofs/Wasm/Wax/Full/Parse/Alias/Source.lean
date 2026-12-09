module

public import Silmaril.Wasm.Wax.Full.Parse.Alias.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.Alias

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse.Alias

variable {i : Nat} {cs : List Char} {ts : List LToken} {fs : Module Loc}

public theorem tokens (g : Source i cs ts fs) : Tokens ts fs := by
  induction g with
  | eof => exact .eof
  | semi _ _ _ ih => exact .semi ih
  | decl => apply Tokens.decl; assumption

private def ASCII (cs : List Char) := ∀ c ∈ cs, c.toNat < 128

private theorem ascii (g : Source i cs ts fs) : ASCII cs := by
  induction g with
  | eof => simp [ASCII, spaces]
  | semi _ _ _ ih => simp [ASCII, spaces, or_imp, forall_and] at *; assumption
  | decl i w u v y z x _ upper _ _ _ _ _ _ ih =>
    have hx : ASCII x := by
      intro c hc
      have h := (upper c hc).2
      change c.toNat ≤ 90 at h
      omega
    simp [ASCII, spaces, or_imp, forall_and] at *
    exact ⟨hx, ih⟩

private theorem encode (h : ASCII cs) :
    (String.ofList cs).toUTF8.data.toList = cs.map (fun c => c.toNat.toUInt8) := by
  simp only [String.toUTF8, String.toByteArray_ofList, List.utf8Encode]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (by simp)
    have enc : String.utf8EncodeChar c = [c.toNat.toUInt8] := by
      simp [String.utf8EncodeChar]; omega
    simp [enc, ih (fun d hd => h d (by simp [hd]))]

/-- ASCII decoding advances by exactly one byte per scalar. Adapted from
`LexInt.ConstLex.decode_off` to keep the parser proof independent of decompilation. -/
private theorem decode (i : Nat) {b : ByteArray} (h : ASCII cs)
    (hb : b.data.toList = cs.map (fun c => c.toNat.toUInt8)) (acc : Array (Char × Nat)) :
    decodeUtf8.go b i acc = .ok (acc.toList ++ (cs.drop i).zipIdx i).toArray := by
  have size : b.size = cs.length := by
    change b.data.size = _
    rw [← Array.length_toList, hb, List.length_map]
  unfold decodeUtf8.go
  by_cases hi : i < b.size
  · have hi' : i < cs.length := by omega
    have hget : b.get i hi = cs[i].toNat.toUInt8 := by
      have : b.data.toList[i]'(by simp; omega) =
          (cs.map (fun c => c.toNat.toUInt8))[i]'(by simp; omega) := by simp only [hb]
      simpa [ByteArray.get] using this
    have hc := h cs[i] (List.getElem_mem hi')
    have hn : (b.get i hi).toNat = cs[i].toNat := by rw [hget]; simp; omega
    have hw : Utf8.width cs[i].toNat = some 1 := by simp [Utf8.width]; omega
    have next : Utf8.next b i 1 = some cs[i].toNat := by
      have eq : b.get! i = b.get i hi := by simp [ByteArray.get!, ByteArray.get, hi]
      simp [Utf8.next, eq, hn]; omega
    simp only [dite_eq_left hi, hn, hw, next, Nat.zero_lt_succ, ↓reduceIte]
    rw [decode (i+1) h hb, Array.toList_push, List.append_assoc, Char.ofNat_toNat,
      List.singleton_append, List.drop_eq_getElem_cons hi', List.zipIdx_cons]
  · simp [hi, List.drop_eq_nil_of_le (show cs.length ≤ i by omega)]
termination_by b.size - i

private inductive Word : List Char → Token → Prop where
  | kw : Word "type".toList .type_
  | semi : Word [';'] .semi
  | eq : Word ['='] .equal
  | id {x} : x ≠ [] → Word x (.ident (String.ofList x))

private inductive Spells : Nat → List Char → List LToken → Prop where
  | eof (i w : Nat) : Spells i (spaces w) [⟨.eof, ⟨i+w,i+w⟩⟩]
  | cons {i x t cs ts} (w : Nat) (hx : Word x t) (rest : Spells (i+w+x.length) cs ts) :
      Spells i (spaces w ++ (x ++ cs)) (⟨t, ⟨i+w,i+w+x.length⟩⟩ :: ts)

private theorem spells (g : Source i cs ts fs) : Spells i cs ts := by
  induction g with
  | eof => exact .eof ..
  | semi i w _ ih => exact .cons w .semi ih
  | decl i w u v y z x ne _ ha hb hc hd he _ ih =>
    subst_vars
    simp only [List.append_assoc]
    exact .cons w .kw (.cons (u+1) (.id ne) (.cons v .eq
      (.cons y (.id (x := "i32".toList) (by decide)) (.cons z .semi ih))))

private theorem valid (h : ASCII cs) (k : Nat) (first : Bool) :
    Lex.invalidIdentChar.go cs k first = none := by
  induction cs generalizing k first with
  | nil => rfl
  | cons c cs ih =>
    simp [Lex.invalidIdentChar.go, h c (by simp), ih (fun d hd => h d (by simp [hd]))]

private def source (cs : List Char) : LexSource :=
  ⟨cs.toArray, (cs.zipIdx.map Prod.snd).toArray, cs.length⟩

private theorem offset (h : i ≤ cs.length) : (source cs).off i = i := by
  simp [source, LexSource.off]
  by_cases hi : i < cs.length
  · simp [hi]
  · have : i = cs.length := by omega
    simp [this]

private theorem emit {x rest : List Char} {t : Token} (word : Word x t)
    (h : cs.drop i = x ++ rest) (bound : i ≤ cs.length) (ha : ASCII cs)
    (win : Lex.best cs.toArray i = some (rule t, x.length)) :
    Lex.step (source cs) i = .ok (some ⟨t, ⟨i, i+x.length⟩⟩, i+x.length) := by
  have len := congrArg List.length h
  simp only [List.length_drop, List.length_append] at len
  have loc : (source cs).loc i (i+x.length) = ⟨i,i+x.length⟩ := by
    rw [LexSource.loc, offset bound, offset (by omega)]
  have ext : ((source cs).chars.extract i (i+x.length)).toList = x := by
    simp [source, h]
  have ok : Lex.invalidIdentChar x = none := valid (by
    intro c hc
    apply ha c
    apply List.mem_of_mem_drop (i := i)
    rw [h]; simp [hc]) 0 true
  change Lex.best (source cs).chars i = _ at win
  simp only [Lex.step, win]
  cases word <;> simp only [rule, loc, ext, ok]

private theorem gap (w n : Nat) (acc : Array LToken) (bound : w < n)
    (win : i < i+w → Lex.best cs.toArray i = some (.white, i+w-i)) :
    ∃ m, n ≤ m+w ∧ Lex.run (source cs) n i acc = Lex.run (source cs) m (i+w) acc := by
  cases w with
  | zero => exact ⟨n, by omega, rfl⟩
  | succ w =>
    have hw := win (by omega)
    have step : Lex.step (source cs) i = .ok (none,i+(w+1)) := by
      simp [Lex.step, source, hw]
    cases n with
    | zero => omega
    | succ n => exact ⟨n, by omega, by simp [Lex.run, step, bind, Except.bind]⟩

private theorem scan {tail : List Char} (g : Spells i tail ts) (ha : ASCII cs)
    (h : cs.drop i = tail) (bound : i ≤ cs.length) (win : Winners cs.toArray i ts)
    (n : Nat) (enough : tail.length < n) (acc : Array LToken) :
    Lex.run (source cs) n i acc = .ok (acc.toList ++ ts).toArray := by
  induction g generalizing n acc with
  | eof i w =>
    have len := congrArg List.length h
    simp [spaces] at len enough
    obtain ⟨m, hm, hr⟩ := gap w n acc enough win.1
    rw [hr]
    have hw : Lex.best (source cs).chars (i+w) = some (.eof,0) := by
      simpa [source, rule] using win.2.1
    cases m with
    | zero => omega
    | succ m =>
      simp [Lex.run, Lex.step, hw, LexSource.loc, offset (cs := cs) (i := i+w) (by omega),
        bind, Except.bind, ← Array.toList_push]
  | @cons i x t rest ts w word _ ih =>
    have len := congrArg List.length h
    simp only [spaces, List.length_drop, List.length_append, List.length_replicate] at len enough
    have pos : 0 < x.length := by cases word <;> simp_all [List.length_pos_iff]
    have ne : t ≠ .eof := by cases word <;> simp
    obtain ⟨m, hm, hr⟩ := gap w n acc (by omega) win.1
    rw [hr]
    have hx : cs.drop (i+w) = x ++ rest := by rw [← List.drop_drop, h]; simp [spaces]
    have hs := emit word hx (by omega) ha (by simpa using win.2.1)
    cases m with
    | zero => omega
    | succ m =>
      have next := ih (by rw [← List.drop_drop, hx]; simp) (by omega) win.2.2 m (by omega)
        (acc.push ⟨t,⟨i+w,i+w+x.length⟩⟩)
      simp [Lex.run, hs, ne, bind, Except.bind, next]

public theorem bytes (g : Source 0 cs ts fs) :
    (String.ofList cs).toUTF8.data.toList = cs.map (fun c => c.toNat.toUInt8) := encode (ascii g)

public theorem lex_eq {b : ByteArray} (g : Source 0 cs ts fs)
    (hb : b.data.toList = cs.map (fun c => c.toNat.toUInt8)) (hw : Winners cs.toArray 0 ts) :
    lex b = .ok ts.toArray := by
  have ha := ascii g
  have size : b.size = cs.length := by
    change b.data.size = _
    rw [← Array.length_toList, hb, List.length_map]
  have hd := decode 0 ha hb #[]
  have hr := scan (spells g) ha (by simp) (by simp) hw (cs.length+2) (by omega) #[]
  simp [lex, decodeUtf8, hd, size, bind, Except.bind, source] at hr ⊢
  exact hr

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Alias
