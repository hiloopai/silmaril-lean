module

public import Silmaril.Formats.MultipartData.Defs

/-! # Path steps through generated containers

The generated `get?_path` theorems chain these steps. Each hypothesis is a closed `List`
computation, which the kernel decides by walking the elements before the selected one.
-/

@[expose] public section
namespace Silmaril.Formats.MultipartData

theorem get?_listOf_index {elems : List Value} {i : Nat} {value : Value} {rest : Path}
    (h : elems[i]? = some value) :
    (KeyedRawJson.listOf elems).get? (.index i :: rest) = value.get? rest := by
  simp [KeyedRawJson.listOf, RawSyn.get?, h]

theorem get?_mapOf_key {entries : List (Json.Units × Value)} {key : Json.Units} {value : Value}
    {rest : Path} (h : (entries.find? (·.1 == key)).map Prod.snd = some value) :
    (KeyedRawJson.mapOf entries).get? (.key key :: rest) = value.get? rest := by
  cases e : entries.find? (·.1 == key) <;> simp_all [KeyedRawJson.mapOf, RawSyn.get?]

end Silmaril.Formats.MultipartData
