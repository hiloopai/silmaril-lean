module

public import Silmaril.Formats.ValueChain.Defs
public import Silmaril.Formats.Transport.Thms
import Silmaril.Proofs.Formats.ValueChain.Basic

public section

namespace Silmaril.Proofs.Formats.ValueChain

open CategoryTheory
open Silmaril Silmaril.Formats Silmaril.Formats.Transport
open Silmaril.Formats.Cbor.Drisl Silmaril.Formats.ValueChain

theorem supportedBy_of_chain {Link : Type} (cid : CidCodec Link) {X : EncCat Json}
    (hX : chainSupported Link X) : supportedBy (cborToDasl? cid) ((jsonToDaslFormats Link).obj X) := by
  rintro value a ⟨json, read, hR⟩
  refine ⟨daslToCbor cid value, cborToDasl_daslToCbor cid value ?_ (hX.2 json a value hR read)⟩
  intro link present
  rw [links_nil_of_jsonToDasl json value read] at present
  cases present

theorem encodeCbor_decode {Link : Type} (cid : CidCodec Link)
    (readCid : ∀ link, cid.parse? (cid.bytes link) = some link) ⦃value : Dasl Link⦄ ⦃item : CborItem⦄
    (h : encodeCbor? cid value = some item) : cborToDasl? cid item = some value := by
  unfold encodeCbor? at h
  split at h
  · cases Option.some.inj h
    exact cborToDasl_daslToCbor cid value (fun link _ => readCid link) (by assumption)
  · cases h

theorem cbor_canonical {Link : Type} (cid : CidCodec Link)
    (reencodes : ∀ bytes link, cid.parse? bytes = some link → cid.bytes link = bytes)
    ⦃item : CborItem⦄ ⦃value : Dasl Link⦄ (h : cborToDasl? cid item = some value) :
    encodeCbor? cid value = some item := by
  simp [encodeCbor?, (cborToDasl_spec cid h).2, daslToCbor_cborToDasl cid reencodes h]

/-- JSON ASTs for `100` and `1e2`. -/
@[expose] def hundred : Json := .scalar (some (.number ⟨false, 100, 0⟩))
@[expose] def hundredExp : Json := .scalar (some (.number ⟨false, 1, 2⟩))

theorem hundred_collide :
    jsonToDasl? (Link := Empty) hundred = jsonToDasl? (Link := Empty) hundredExp := rfl

theorem hundred_ne : hundred ≠ hundredExp := by
  intro same
  simp [hundred, hundredExp] at same

theorem jsonToDaslFormats_not_full : ¬ (jsonToDaslFormats Empty).Full := by
  intro full
  let X : EncCat Json := ⟨Unit, fun json _ => json = hundred⟩
  let Y : EncCat Json := ⟨Unit, fun json _ => json = hundredExp⟩
  obtain ⟨g, _⟩ := full.map_surjective (X := X) (Y := Y) ⟨id, fun value _ ⟨json, read, same⟩ =>
    ⟨hundredExp, by
      change json = hundred at same
      subst same
      rw [← hundred_collide]
      exact read, rfl⟩⟩
  exact hundred_ne (g.preserves hundred () rfl)

/-- `1e2` is read but not produced: the JSON codec is not canonical. -/
theorem hundredExp_decode : jsonToDasl? (Link := Empty) hundredExp =
    some (.scalar (.data (.number (.integer (.uint 100))))) := rfl

theorem hundred_encode :
    daslToJson? (.scalar (.data (.number (.integer (.uint 100)))) : Dasl Empty) = some hundred := rfl

end Silmaril.Proofs.Formats.ValueChain
