module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms

public section

/-! # The Wax reader on the bridge's checked bytes

`Bridge.toCoreModule` rejects every type-name annotation: on type entries, parameters and
struct fields (`unannotated`). So a payload in the bridge's Core domain has no type
names, and the decoder's type normal form `Norm.recType` leaves it unchanged. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Bridge

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Bridge
open Silmaril.Wasm.Wax.Full.Binary.Decode

theorem mapRes_ok {α β : Type} {f : α → Res β} :
    ∀ {l : List α} {r : List β}, mapRes f l = .ok r → ∀ a ∈ l, ∃ b, f a = .ok b
  | [], _, _, a, ha => by cases ha
  | x :: l, r, h, a, ha => by
    simp only [mapRes, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i bs hbs
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨b, hb⟩
        · exact mapRes_ok hbs a ha

theorem unannotated_ok {α : Type} {w : String} {p : Option String × α} {a : α}
    (h : unannotated w p = .ok a) : p = (none, a) := by
  obtain ⟨n, x⟩ := p
  cases n with
  | none => cases h; rfl
  | some _ => cases h

theorem unannotated_bind_ok {α β : Type} {w : String} {p : Option String × α}
    {f : α → Res β} {b : β} (h : (do f (← unannotated w p)) = (Except.ok b : Res β)) :
    p.1 = none := by
  obtain ⟨n, x⟩ := p
  cases n with
  | none => rfl
  | some _ => cases h

theorem norm_funcType_of {f : Target.BFuncType} {g : Wasm.FuncType} (h : toCoreFunc f = .ok g) :
    Norm.funcType f = f := by
  simp only [toCoreFunc, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i ps hps
    have hn : ∀ p ∈ f.params.toList, p.1 = none := fun p hp => by
      obtain ⟨b, hb⟩ := mapRes_ok hps p hp
      exact unannotated_bind_ok hb
    obtain ⟨ps', rs'⟩ := f
    simp only [Norm.funcType, Target.FuncType.mk.injEq, and_true]
    apply Array.ext'
    simp only [Array.toList_map]
    conv => rhs; rw [← List.map_id ps'.toList]
    apply List.map_congr_left
    intro p hp
    obtain ⟨n, v⟩ := p
    have := hn (n, v) hp
    simp only at this
    simp [this]

theorem norm_compType_of {c : Target.BCompType} {g : Wasm.CompositeType} (h : toCoreComp c = .ok g) :
    Norm.compType c = c := by
  cases c with
  | func f =>
    simp only [toCoreComp, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i g' hg; simp [Norm.compType, norm_funcType_of hg]
  | struct fs =>
    simp only [toCoreComp, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      simp only [Norm.compType, Target.CompType.struct.injEq]
      apply Array.ext'
      simp only [Array.toList_map]
      conv => rhs; rw [← List.map_id fs.toList]
      apply List.map_congr_left
      intro p hp
      obtain ⟨b, hb⟩ := mapRes_ok hr p hp
      obtain ⟨n, v⟩ := p
      have := unannotated_bind_ok hb
      simp only at this
      simp [this]
  | array f => rfl
  | cont _ => rfl

theorem toCoreSub_comp {s : Target.BSubType} {b : Wasm.SubType} (h : toCoreSub s = .ok b) :
    ∃ c, toCoreComp s.typ = .ok c := by
  cases hc : toCoreComp s.typ with
  | ok c => exact ⟨c, rfl⟩
  | error e =>
    exfalso
    unfold toCoreSub at h
    split at h
    · simp only [bind, Except.bind, hc] at h
      split at h
      · cases h
      · split at h <;> cases h
    · cases h
    · cases h

theorem norm_recType_of {r : Target.BRecType} {g : Wasm.RecType} (h : toCoreRec r = .ok g) :
    Norm.recType r = r := by
  simp only [toCoreRec, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i l hl
    simp only [Norm.recType]
    apply Array.ext'
    simp only [Array.toList_map]
    conv => rhs; rw [← List.map_id r.toList]
    apply List.map_congr_left
    intro p hp
    obtain ⟨b, hb⟩ := mapRes_ok hl p hp
    obtain ⟨n, s⟩ := p
    have hn := unannotated_bind_ok hb
    simp only at hn
    subst hn
    have hb' : toCoreSub s = .ok b := hb
    obtain ⟨c, hc⟩ := toCoreSub_comp hb'
    simp [Norm.subType, norm_compType_of hc]

/-- A payload in the bridge's Core domain carries no type names, so `Norm.recType` is the
identity on its types. -/
theorem types_norm_of_toCoreModule {t : Target.Module} {ml : Wasm.Module × Layout}
    (h : toCoreModule t = .ok ml) : t.types.map Norm.recType = t.types := by
  simp only [toCoreModule, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i ts hts
    conv => rhs; rw [← List.map_id t.types]
    apply List.map_congr_left
    intro r hr
    obtain ⟨g, hg⟩ := mapRes_ok hts r hr
    exact norm_recType_of hg

theorem coreDecode_of_decode? {b : ByteArray} {m : Wasm.Module}
    (h : Silmaril.Wasm.Binary.Core.decode? b = some m) :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok m := by
  unfold Silmaril.Wasm.Binary.Core.decode? at h
  split at h
  · cases h; assumption
  · cases h

theorem decodeModule_encodeChecked (o : Target.Output) (hf : Fits.module o.payload)
    (hmd : (o.metadata.code.map (·.1)).Nodup)
    (hord : ∀ e ∈ o.metadata.code, (e.2.hints.map (·.1)).Nodup)
    (hhint : ∀ e ∈ o.metadata.code, ∀ x ∈ e.2.hints, Fits.hints x.2)
    (hpri : ∀ e ∈ o.metadata.code, ∀ p, e.2.priority = some p →
      p.compilation < 2 ^ 32 ∧ ∀ q, p.optimization = some q → q < 2 ^ 32)
    (hpos : ∀ g ∈ o.encoding.importGroups, groupSize g ≠ 0)
    (hcov : (o.encoding.importGroups.map groupSize).sum ≤ o.payload.imports.length)
    {b : ByteArray} (h : encodeChecked o = .ok b) :
    ∃ d m l, decodeModule b = .ok d ∧ toCoreModule o.payload = .ok (m, l) ∧
      d.output.payload = o.payload ∧ toCoreModule d.output.payload = .ok (m, l) ∧
      d.output.metadata = Norm.metadata o ∧
      d.output.encoding = Norm.encoding o.payload.imports.length o.encoding ∧
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] ∧
      (framing o.encoding = .core →
        Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok m ∧
        ∀ t', decodeTarget b = .ok t' ↔ toTarget m = .ok t') := by
  obtain ⟨m, l, hp, hb, -⟩ := (encodeChecked_eq_ok o b).mp h
  obtain ⟨d, hd, hpay, hmeta, henc, ho, hn, hx⟩ :=
    decodeModule_outputBytes_code o hf hmd hord hhint hpri hpos hcov hb
  have hpay' : d.output.payload = o.payload := by
    rw [hpay, types_norm_of_toCoreModule hp]
  refine ⟨d, m, l, hd, hp, hpay', hpay' ▸ hp, hmeta, henc, ho, hn, hx, fun hfr => ?_⟩
  obtain ⟨m', l', hp', hc⟩ := encodeChecked_core h
  rw [hp] at hp'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj hp').symm
  exact ⟨coreDecode_of_decode? (hc hfr).2, decodeTarget_encodeChecked h hp hfr⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Bridge
