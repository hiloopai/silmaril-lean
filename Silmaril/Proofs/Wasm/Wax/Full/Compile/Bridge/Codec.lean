module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
public import Silmaril.Wasm.Binary.Core.Readback.Thms
public import Silmaril.Wasm.Binary.Core.CompactImportsDecodeSound

public section

/-! # Bridge: byte-level laws of the codec entry points -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Codec

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Bridge

theorem listEq_iff {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true ↔ a = b) :
    ∀ l l' : List α, listEq f l l' = true ↔ l = l'
  | [], [] => by simp [listEq]
  | [], _ :: _ => by simp [listEq]
  | _ :: _, [] => by simp [listEq]
  | a :: as, b :: bs => by simp [listEq, hf, listEq_iff hf as bs]

theorem exprEq_iff (a b : Expr) : exprEq a b = true ↔ a = b := by simp [exprEq]

theorem elemModeEq_iff (a b : ElemMode) : elemModeEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [elemModeEq, exprEq_iff]

theorem dataModeEq_iff (a b : DataMode) : dataModeEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [dataModeEq, exprEq_iff]

theorem byteArray_data_iff (a b : ByteArray) : a.data = b.data ↔ a = b := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; simp

theorem moduleEq_iff (m n : Module) : moduleEq m n = true ↔ m = n := by
  obtain ⟨ty, im, tg, gl, me, tb, fs, da, el, st, ex⟩ := m
  obtain ⟨ty', im', tg', gl', me', tb', fs', da', el', st', ex'⟩ := n
  have hg := listEq_iff (f := fun (g h : Global) => g.type == h.type && exprEq g.init h.init)
    (by rintro ⟨_, _⟩ ⟨_, _⟩; simp [exprEq_iff, Declaration.Global.mk.injEq])
  have ht := listEq_iff (f := fun (s t : Table) => s.type == t.type && exprEq s.init t.init)
    (by rintro ⟨_, _⟩ ⟨_, _⟩; simp [exprEq_iff])
  have hf := listEq_iff (f := fun (f g : Func) =>
      f.type == g.type && f.locals == g.locals && exprEq f.body g.body)
    (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩; simp [exprEq_iff, Declaration.Func.mk.injEq, and_assoc])
  have hd := listEq_iff (f := fun (d e : Data) => d.bytes.data == e.bytes.data &&
      dataModeEq d.mode e.mode)
    (by rintro ⟨_, _⟩ ⟨_, _⟩; simp [byteArray_data_iff, dataModeEq_iff])
  have he := listEq_iff (f := fun (d e : Elem) => d.type == e.type &&
      listEq exprEq d.init e.init && elemModeEq d.mode e.mode)
    (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩
        simp [listEq_iff exprEq_iff, elemModeEq_iff, and_assoc])
  simp only [moduleEq, Bool.and_eq_true, beq_iff_eq, hg, ht, hf, hd, he, Module.mk.injEq]
  tauto


theorem any_moduleEq_iff (o : Option Module) (m : Module) :
    o.any (moduleEq m) = true ↔ o = some m := by
  cases o with
  | none => simp
  | some n => simp only [Option.any_some, moduleEq_iff, Option.some.injEq]; exact eq_comm

/-- The core-framed readback condition, by `decode?_eq_some_iff'` (exact decoder). -/
theorem readback_core_iff (b : ByteArray) (m : Module) :
    (Binary.Core.decode? b).any (moduleEq m) = true ↔
      Binary.Core.Encodes b.data.toList m ∧ Binary.Core.WithinLocalsLimit m := by
  rw [any_moduleEq_iff, Binary.Core.decode?_eq_some_iff']

theorem checkReadback_eq_ok (m : Module) (f : Framing) (b' b : ByteArray) :
    encodeChecked.checkReadback m f b' = .ok b ↔ b' = b ∧ match f with
      | .core => Binary.Core.Encodes b.data.toList m ∧ Binary.Core.WithinLocalsLimit m
      | .compactImports => Binary.Core.CompactImports.Decode.decodeModule b = .ok m := by
  constructor
  · intro h
    cases f <;> simp only [encodeChecked.checkReadback] at h ⊢
    · by_cases hc : (Binary.Core.decode? b').any (moduleEq m) = true
      · simp only [hc, ↓reduceIte, Except.ok.injEq] at h
        subst h
        exact ⟨rfl, (readback_core_iff _ _).mp hc⟩
      · simp [hc] at h
    · cases hd : Binary.Core.CompactImports.Decode.decodeModule b' with
      | error e => simp [hd] at h
      | ok m' =>
        by_cases he : moduleEq m m' = true
        · simp only [hd, he, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact ⟨rfl, by rw [hd, (moduleEq_iff m m').mp he]⟩
        · simp [hd, he] at h
  · rintro ⟨rfl, hc⟩
    cases f <;> simp only [encodeChecked.checkReadback] at hc ⊢
    · simp [(readback_core_iff _ _).mpr hc]
    · simp [hc, (moduleEq_iff m m).mpr rfl]

theorem encodeChecked_eq_ok (o : Target.Output) (b : ByteArray) :
    encodeChecked o = .ok b ↔ ∃ m l, toCoreModule o.payload = .ok (m, l) ∧
      Silmaril.Wasm.Wax.Full.Binary.outputBytes o = .ok b ∧
      match framing o.encoding with
      | .core => Binary.Core.Encodes b.data.toList m ∧ Binary.Core.WithinLocalsLimit m
      | .compactImports => Binary.Core.CompactImports.Decode.decodeModule b = .ok m := by
  unfold encodeChecked
  cases hp : toCoreModule o.payload with
  | error e => simp
  | ok p =>
    obtain ⟨m, l⟩ := p
    cases hb : Silmaril.Wasm.Wax.Full.Binary.outputBytes o with
    | error s => simp
    | ok b' =>
      simp only
      rw [checkReadback_eq_ok]
      constructor
      · rintro ⟨rfl, hc⟩; exact ⟨m, l, rfl, rfl, hc⟩
      · rintro ⟨m', l', he, hb', hc⟩
        simp only [Except.ok.injEq, Prod.mk.injEq] at he hb'
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨hb', hc⟩

theorem decodeTarget_eq_ok (b : ByteArray) (t : Target.Module) :
    decodeTarget b = .ok t ↔ ∃ m, Binary.Core.Encodes b.data.toList m ∧
      Binary.Core.WithinLocalsLimit m ∧ toTarget m = .ok t := by
  unfold decodeTarget
  cases hd : Binary.Core.decode? b with
  | none =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro m he hw
    have := Binary.Core.decode?_complete he hw
    simp_all
  | some m =>
    have := Binary.Core.decode?_eq_some_iff'.mp hd
    constructor
    · intro h
      refine ⟨m, this.1, this.2, ?_⟩
      cases ht : toTarget m <;> simp_all
    · rintro ⟨m', he, hw, ht⟩
      have hm : m' = m := Option.some.inj ((Binary.Core.decode?_complete he hw).symm.trans hd)
      subst hm
      simp [ht]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Codec
