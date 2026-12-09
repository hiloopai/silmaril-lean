module

public import Silmaril.Formats.Dasl.Star.Defs
import Silmaril.Proofs.Formats.Dasl.Star.Varint
import Silmaril.Formats.Cbor.Drisl.Thms

/-! The STAR parser and renderer are mutually inverse: rendering then parsing gives the archive
back, and every accepted byte string is the rendering of what it parses to. Trailing bytes after
an accepted archive are rejected. -/

public section

namespace Silmaril.Proofs.Formats.Dasl.Star

open Silmaril.Formats.Cbor
open Silmaril.Formats.Dasl.Star

private theorem bound_eq : (2 : Nat) ^ 63 = 128 ^ (8 + 1) := by decide

/-! ## Chunks -/

theorem framed?_eq_some {chunk framed : Bytes} :
    Silmaril.Formats.Car.framed? chunk = some framed ↔
      chunk.length < 2 ^ 63 ∧ framed = Silmaril.Formats.Car.writeVarint chunk.length ++ chunk := by
  unfold Silmaril.Formats.Car.framed? Silmaril.Formats.Car.varintBound
  split <;> simp_all [eq_comm]

theorem readChunk?_frame {chunk : Bytes} (rest : Bytes) (bound : chunk.length < 2 ^ 63) :
    readChunk? (Silmaril.Formats.Car.writeVarint chunk.length ++ chunk ++ rest) =
      .ok (chunk, rest) := by
  unfold readChunk? Silmaril.Formats.Car.readLength? Silmaril.Formats.Car.varintBytes
  rw [List.append_assoc, readVarint_writeVarint 8 _ _ (bound_eq ▸ bound)]
  simp

theorem readChunk?_eq {bytes chunk rest : Bytes} (read : readChunk? bytes = .ok (chunk, rest)) :
    chunk.length < 2 ^ 63 ∧
      bytes = Silmaril.Formats.Car.writeVarint chunk.length ++ chunk ++ rest := by
  unfold readChunk? Silmaril.Formats.Car.readLength? at read
  split at read
  · cases read
  · rename_i n tail hit
    split at read
    · rename_i fits
      simp only [Except.ok.injEq, Prod.mk.injEq] at read
      obtain ⟨rfl, rfl⟩ := read
      obtain ⟨bound, split⟩ := readVarint_eq 9 _ _ _ hit
      have len : (tail.take n).length = n := by simp; omega
      refine ⟨by rw [len]; exact bound_eq ▸ bound, ?_⟩
      rw [len, List.append_assoc, List.take_append_drop]
      exact split
    · cases read

theorem readChunk?_append {bytes chunk rest : Bytes} (extra : Bytes)
    (read : readChunk? bytes = .ok (chunk, rest)) :
    readChunk? (bytes ++ extra) = .ok (chunk, rest ++ extra) := by
  obtain ⟨bound, rfl⟩ := readChunk?_eq read
  rw [List.append_assoc, readChunk?_frame _ bound]

/-! ## Metadata -/

theorem parseMetadata_eq {profile : Silmaril.Formats.Cbor.Drisl.Profile} {bytes : Bytes}
    {metadata : Value} (parsed : parseMetadata profile bytes = .ok metadata) :
    metadataOk profile metadata = true ∧ metadata.encode = bytes := by
  unfold parseMetadata at parsed
  split at parsed
  · cases parsed
  · rename_i value _
    split at parsed
    · rename_i checks
      split at parsed
      · rename_i typed
        simp only [Except.ok.injEq] at parsed
        subst parsed
        simp only [Bool.and_eq_true, beq_iff_eq] at checks
        exact ⟨by simp [metadataOk, checks.1, typed], checks.2⟩
      · cases parsed
    · cases parsed

theorem parseMetadata_encode {profile : Silmaril.Formats.Cbor.Drisl.Profile} {metadata : Value}
    (ok : metadataOk profile metadata = true) :
    parseMetadata profile metadata.encode = .ok metadata := by
  simp only [metadataOk, Bool.and_eq_true] at ok
  have checked := Silmaril.Formats.Cbor.Drisl.check_iff.mpr ⟨metadata, ok.1, rfl⟩
  unfold Silmaril.Formats.Cbor.Drisl.check at checked
  split at checked
  · rename_i value decoded
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    have same := Silmaril.Formats.Cbor.Drisl.value_unique checked.1 ok.1 checked.2
    subst same
    unfold parseMetadata
    rw [decoded]
    simp [ok.1, ok.2]
  · cases checked

/-! ## Pairs -/

theorem renderPair?_eq_some {pair : Pair} {chunk : Bytes} :
    renderPair? pair = some chunk ↔
      pair.key.length < 2 ^ 63 ∧ pair.value.length < 2 ^ 63 ∧
        chunk = pairByte :: (Silmaril.Formats.Car.writeVarint pair.key.length ++ pair.key ++
          (Silmaril.Formats.Car.writeVarint pair.value.length ++ pair.value)) := by
  unfold renderPair?
  constructor
  · intro rendered
    obtain ⟨key, keyFramed, rendered⟩ := Option.bind_eq_some_iff.mp rendered
    obtain ⟨value, valueFramed, rendered⟩ := Option.bind_eq_some_iff.mp rendered
    obtain ⟨keyBound, rfl⟩ := framed?_eq_some.mp keyFramed
    obtain ⟨valueBound, rfl⟩ := framed?_eq_some.mp valueFramed
    cases rendered
    exact ⟨keyBound, valueBound, rfl⟩
  · rintro ⟨keyBound, valueBound, rfl⟩
    rw [framed?_eq_some.mpr ⟨keyBound, rfl⟩, framed?_eq_some.mpr ⟨valueBound, rfl⟩]
    rfl

theorem step?_renderPair {pair : Pair} {chunk : Bytes} (rest : Bytes)
    (rendered : renderPair? pair = some chunk) :
    step? (chunk ++ rest) = .ok (some (pair, rest)) := by
  obtain ⟨keyBound, valueBound, rfl⟩ := renderPair?_eq_some.mp rendered
  simp only [List.cons_append, step?, endByte, pairByte]
  rw [show Silmaril.Formats.Car.writeVarint pair.key.length ++ pair.key ++
      (Silmaril.Formats.Car.writeVarint pair.value.length ++ pair.value) ++ rest =
      Silmaril.Formats.Car.writeVarint pair.key.length ++ pair.key ++
      (Silmaril.Formats.Car.writeVarint pair.value.length ++ pair.value ++ rest) by simp,
    readChunk?_frame _ keyBound]
  simp only [readChunk?_frame _ valueBound]
  simp

theorem step?_eq_some {bytes rest : Bytes} {pair : Pair}
    (stepped : step? bytes = .ok (some (pair, rest))) :
    ∃ chunk, renderPair? pair = some chunk ∧ bytes = chunk ++ rest := by
  unfold step? at stepped
  split at stepped
  · cases stepped
  · rename_i byte tail
    split at stepped
    · split at stepped <;> cases stepped
    · rename_i notEnd
      split at stepped
      · rename_i isPair
        split at stepped
        · cases stepped
        · rename_i key afterKey keyRead
          split at stepped
          · cases stepped
          · rename_i value afterValue valueRead
            simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at stepped
            obtain ⟨rfl, rfl⟩ := stepped
            obtain ⟨keyBound, rfl⟩ := readChunk?_eq keyRead
            obtain ⟨valueBound, rfl⟩ := readChunk?_eq valueRead
            refine ⟨_, renderPair?_eq_some.mpr ⟨keyBound, valueBound, rfl⟩, ?_⟩
            subst isPair
            simp
      · cases stepped

theorem step?_eq_none {bytes : Bytes} (stepped : step? bytes = .ok none) : bytes = [endByte] := by
  unfold step? at stepped
  split at stepped
  · cases stepped
  · rename_i byte tail
    split at stepped
    · rename_i isEnd
      split at stepped
      · rename_i empty; subst isEnd; subst empty; rfl
      · cases stepped
    · split at stepped
      · split at stepped
        · cases stepped
        · split at stepped <;> cases stepped
      · cases stepped

theorem parsePairs_render {pairs : List Pair} :
    ∀ {chunks : List Bytes} (fuel : Nat), pairs.mapM renderPair? = some chunks →
      (chunks.flatten ++ [endByte]).length ≤ fuel →
      parsePairs fuel (chunks.flatten ++ [endByte]) = .ok pairs := by
  induction pairs with
  | nil =>
    intro chunks fuel rendered room
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at rendered
    subst rendered
    cases fuel with
    | zero => simp at room
    | succ fuel => simp [parsePairs, step?]
  | cons pair pairs ih =>
    intro chunks fuel rendered room
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at rendered
    obtain ⟨chunk, pairRendered, rendered⟩ := Option.bind_eq_some_iff.mp rendered
    obtain ⟨rest, restRendered, rendered⟩ := Option.bind_eq_some_iff.mp rendered
    cases rendered
    obtain ⟨_, _, chunkShape⟩ := renderPair?_eq_some.mp pairRendered
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      simp only [List.flatten_cons, List.append_assoc] at room ⊢
      simp only [parsePairs, step?_renderPair _ pairRendered]
      rw [ih fuel restRendered (by rw [chunkShape] at room; simp at room ⊢; omega)]

theorem parsePairs_eq {fuel : Nat} :
    ∀ {bytes : Bytes} {pairs : List Pair}, parsePairs fuel bytes = .ok pairs →
      ∃ chunks, pairs.mapM renderPair? = some chunks ∧ bytes = chunks.flatten ++ [endByte] := by
  induction fuel with
  | zero => intro bytes pairs parsed; cases parsed
  | succ fuel ih =>
    intro bytes pairs parsed
    simp only [parsePairs] at parsed
    split at parsed
    · cases parsed
    · rename_i stepped
      simp only [Except.ok.injEq] at parsed
      subst parsed
      exact ⟨[], rfl, step?_eq_none stepped⟩
    · rename_i pair rest stepped
      split at parsed
      · cases parsed
      · rename_i tail restParsed
        simp only [Except.ok.injEq] at parsed
        subst parsed
        obtain ⟨chunk, pairRendered, rfl⟩ := step?_eq_some stepped
        obtain ⟨chunks, restRendered, rfl⟩ := ih restParsed
        refine ⟨chunk :: chunks, ?_, by simp⟩
        simp [List.mapM_cons, pairRendered, restRendered]

theorem parsePairs_append {fuel : Nat} :
    ∀ {bytes : Bytes} {pairs : List Pair} (extra : Bytes), parsePairs fuel bytes = .ok pairs →
      extra ≠ [] → ∀ (fuel' : Nat) (pairs' : List Pair),
        parsePairs fuel' (bytes ++ extra) ≠ .ok pairs' := by
  induction fuel with
  | zero => intro bytes pairs extra parsed; cases parsed
  | succ fuel ih =>
    intro bytes pairs extra parsed nonempty fuel' pairs' parsed'
    simp only [parsePairs] at parsed
    match fuel' with
    | 0 => cases parsed'
    | fuel' + 1 =>
      simp only [parsePairs] at parsed'
      split at parsed
      · cases parsed
      · rename_i stepped
        rw [step?_eq_none stepped] at parsed'
        match extra, nonempty with
        | byte :: extra, _ => simp [step?, endByte] at parsed'
      · rename_i pair rest stepped
        split at parsed
        · cases parsed
        · rename_i tail restParsed
          obtain ⟨chunk, pairRendered, rfl⟩ := step?_eq_some stepped
          rw [List.append_assoc, step?_renderPair _ pairRendered] at parsed'
          simp only at parsed'
          split at parsed'
          · cases parsed'
          · rename_i tail' restParsed'
            exact ih extra restParsed nonempty fuel' tail' restParsed'

/-! ## Archives -/

private theorem magic_frame (metadata body : Bytes) :
    magic ++ (Silmaril.Formats.Car.writeVarint metadata.length ++ metadata ++ body) =
      0x2A :: 0x6C :: 0x01 :: 0x00 ::
        (Silmaril.Formats.Car.writeVarint metadata.length ++ metadata ++ body) := rfl

theorem parseWith?_renderWith? {profile : Silmaril.Formats.Cbor.Drisl.Profile} {archive : Archive}
    {bytes : Bytes} (rendered : renderWith? profile archive = some bytes) :
    parseWith? profile bytes = .ok archive := by
  unfold renderWith? at rendered
  split at rendered
  · rename_i ok
    obtain ⟨header, headerFramed, rendered⟩ := Option.bind_eq_some_iff.mp rendered
    obtain ⟨chunks, pairsRendered, rendered⟩ := Option.bind_eq_some_iff.mp rendered
    simp only [Option.pure_def, Option.some.injEq] at rendered
    subst rendered
    obtain ⟨bound, rfl⟩ := framed?_eq_some.mp headerFramed
    rw [show magic ++ (Silmaril.Formats.Car.writeVarint archive.metadata.encode.length ++
        archive.metadata.encode) ++ chunks.flatten ++ [endByte] =
        magic ++ (Silmaril.Formats.Car.writeVarint archive.metadata.encode.length ++
        archive.metadata.encode ++ (chunks.flatten ++ [endByte])) by simp, magic_frame]
    simp only [parseWith?]
    rw [readChunk?_frame _ bound]
    simp only [parseMetadata_encode ok]
    rw [parsePairs_render _ pairsRendered (by omega)]
  · cases rendered

/-- The pieces of an accepted archive. -/
theorem parseWith?_eq {profile : Silmaril.Formats.Cbor.Drisl.Profile} {bytes : Bytes}
    {archive : Archive} (parsed : parseWith? profile bytes = .ok archive) :
    ∃ body, archive.metadata.encode.length < 2 ^ 63 ∧
      metadataOk profile archive.metadata = true ∧
      bytes = magic ++ (Silmaril.Formats.Car.writeVarint archive.metadata.encode.length ++
        archive.metadata.encode ++ body) ∧
      parsePairs (body.length + 1) body = .ok archive.pairs := by
  unfold parseWith? at parsed
  split at parsed
  · rename_i rest
    split at parsed
    · cases parsed
    · rename_i metadataBytes body headerRead
      split at parsed
      · cases parsed
      · rename_i metadata metadataParsed
        split at parsed
        · cases parsed
        · rename_i pairs pairsParsed
          simp only [Except.ok.injEq] at parsed
          subst parsed
          obtain ⟨ok, rfl⟩ := parseMetadata_eq metadataParsed
          obtain ⟨bound, rfl⟩ := readChunk?_eq headerRead
          exact ⟨body, bound, ok, rfl, pairsParsed⟩
  · cases parsed

theorem renderWith?_parseWith? {profile : Silmaril.Formats.Cbor.Drisl.Profile} {bytes : Bytes}
    {archive : Archive} (parsed : parseWith? profile bytes = .ok archive) :
    renderWith? profile archive = some bytes := by
  obtain ⟨body, bound, ok, rfl, pairsParsed⟩ := parseWith?_eq parsed
  obtain ⟨chunks, rendered, rfl⟩ := parsePairs_eq pairsParsed
  unfold renderWith?
  simp [ok, framed?_eq_some.mpr ⟨bound, rfl⟩, rendered]

theorem parseWith?_append {profile : Silmaril.Formats.Cbor.Drisl.Profile} {bytes : Bytes}
    {archive : Archive} (parsed : parseWith? profile bytes = .ok archive) {extra : Bytes}
    (nonempty : extra ≠ []) (other : Archive) :
    parseWith? profile (bytes ++ extra) ≠ .ok other := by
  obtain ⟨body, bound, ok, rfl, pairsParsed⟩ := parseWith?_eq parsed
  intro parsed'
  rw [show magic ++ (Silmaril.Formats.Car.writeVarint archive.metadata.encode.length ++
      archive.metadata.encode ++ body) ++ extra =
      magic ++ (Silmaril.Formats.Car.writeVarint archive.metadata.encode.length ++
      archive.metadata.encode ++ (body ++ extra)) by simp, magic_frame] at parsed'
  simp only [parseWith?] at parsed'
  rw [readChunk?_frame _ bound] at parsed'
  simp only [parseMetadata_encode ok] at parsed'
  split at parsed'
  · cases parsed'
  · rename_i pairs pairsParsed'
    exact parsePairs_append extra pairsParsed nonempty _ pairs pairsParsed'

/-! ## What can be rendered -/

private theorem renderPair?_isSome {pair : Pair} :
    (renderPair? pair).isSome ↔ pair.key.length < 2 ^ 63 ∧ pair.value.length < 2 ^ 63 := by
  constructor
  · intro some
    obtain ⟨_, rendered⟩ := Option.isSome_iff_exists.mp some
    obtain ⟨key, value, _⟩ := renderPair?_eq_some.mp rendered
    exact ⟨key, value⟩
  · rintro ⟨key, value⟩
    exact Option.isSome_iff_exists.mpr ⟨_, renderPair?_eq_some.mpr ⟨key, value, rfl⟩⟩

private theorem mapM_renderPair?_isSome {pairs : List Pair} :
    (pairs.mapM renderPair?).isSome ↔
      ∀ pair ∈ pairs, pair.key.length < 2 ^ 63 ∧ pair.value.length < 2 ^ 63 := by
  induction pairs with
  | nil => simp
  | cons pair pairs ih =>
    simp only [List.mapM_cons, List.mem_cons, forall_eq_or_imp]
    rw [← renderPair?_isSome, ← ih]
    cases renderPair? pair <;> cases pairs.mapM renderPair? <;> simp

theorem renderWith?_isSome_iff {profile : Silmaril.Formats.Cbor.Drisl.Profile}
    {archive : Archive} :
    (renderWith? profile archive).isSome ↔
      metadataOk profile archive.metadata = true ∧ archive.metadata.encode.length < 2 ^ 63 ∧
        ∀ pair ∈ archive.pairs, pair.key.length < 2 ^ 63 ∧ pair.value.length < 2 ^ 63 := by
  rw [← mapM_renderPair?_isSome]
  have literal : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
  unfold renderWith?
  split
  · rename_i ok
    by_cases bound : archive.metadata.encode.length < 2 ^ 63
    · rw [framed?_eq_some.mpr ⟨bound, rfl⟩]
      rw [literal] at bound
      cases archive.pairs.mapM renderPair? <;> simp [ok, bound]
    · have none : Silmaril.Formats.Car.framed? archive.metadata.encode = none := by
        cases framed : Silmaril.Formats.Car.framed? archive.metadata.encode with
        | none => rfl
        | some _ => exact absurd (framed?_eq_some.mp framed).1 bound
      rw [literal] at bound
      simp [none, bound]
  · simp_all

/-! ## Limits -/

theorem parseLimited?_default (profile : Silmaril.Formats.Cbor.Drisl.Profile) (bytes : Bytes) :
    parseLimited? profile {} bytes = parseWith? profile bytes := by
  unfold parseLimited?
  split
  · rename_i parsed; rw [parsed]
  · rename_i archive parsed
    rw [parsed]
    simp [Archive.withinLimits, withinLimit]

theorem parseLimited?_eq {profile : Silmaril.Formats.Cbor.Drisl.Profile} {limits : Limits}
    {bytes : Bytes} {archive : Archive} (parsed : parseLimited? profile limits bytes = .ok archive) :
    parseWith? profile bytes = .ok archive ∧ archive.withinLimits limits = true := by
  unfold parseLimited? at parsed
  split at parsed
  · cases parsed
  · rename_i found hit
    split at parsed
    · rename_i within
      simp only [Except.ok.injEq] at parsed
      subst parsed
      exact ⟨hit, within⟩
    · cases parsed

end Silmaril.Proofs.Formats.Dasl.Star

end
