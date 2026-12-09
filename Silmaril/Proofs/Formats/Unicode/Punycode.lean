module

public import Silmaril.Formats.Unicode.Punycode.Defs
public import Silmaril.Proofs.Formats.Unicode.CodePoint

/-! Proofs for `Silmaril.Formats.Unicode.Punycode.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Unicode.Punycode

open Silmaril.Formats.Unicode Silmaril.Formats.Unicode.Punycode
open Silmaril.Proofs.Formats.Unicode.CodePoint

theorem mapM_ofNat?_map_val (cps : List CodePoint) :
    (cps.map (·.val)).mapM CodePoint.ofNat? = some cps := by
  induction cps with
  | nil => rfl
  | cons cp cps ih =>
    simp only [List.map_cons, List.mapM_cons, ih, CodePoint.ofNat?, cp.lt, dite_true]
    rfl

theorem decode?_encode (cps : List CodePoint) : decode? (encode cps) = some cps := by
  rw [decode?, encode, Silmaril.Punycode.decode_encode, Option.bind_some, mapM_ofNat?_map_val]

theorem decodeChars?_encodeChars (cs : List Char) : decodeChars? (encodeChars cs) = some cs := by
  simp [decodeChars?, encodeChars, decode?_encode, toScalars?_map_ofChar]

theorem encode_injective : Function.Injective encode := fun a b h => by
  have := decode?_encode a
  rwa [h, decode?_encode, Option.some.injEq, eq_comm] at this

theorem toNat_lt_of_mem_encode {cps : List CodePoint} {c : Char} (h : c ∈ encode cps) :
    c.toNat < 0x80 :=
  Silmaril.Punycode.toNat_lt_of_mem_encode h

end Silmaril.Proofs.Formats.Unicode.Punycode

end
