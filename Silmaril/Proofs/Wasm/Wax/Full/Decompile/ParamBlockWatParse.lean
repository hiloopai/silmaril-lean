module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockWatParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs

@[expose] public section

/-! # Proofs: the WAT reader on a flat typed value block -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BlockWatParse

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding

/-! ## `splitControl` on balanced runs -/

theorem split_plain (s : Bool) (d : Nat) {x : SExp} (hx : controlAtom x = false)
    (ys : List SExp) :
    Source.splitControl s d (x :: ys) =
      (x :: (Source.splitControl s d ys).1, (Source.splitControl s d ys).2) := by
  simp only [controlAtom, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hx
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hx
  rw [Source.splitControl]
  simp only []
  split <;> simp_all
  all_goals (intro h; subst h; simp_all)

theorem split_open (s : Bool) (d : Nat) {kw : String} (hkw : kw = "block" ∨ kw = "loop")
    (ys : List SExp) :
    Source.splitControl s d (.atom (.sym kw) :: ys) =
      (.atom (.sym kw) :: (Source.splitControl s (d + 1) ys).1,
        (Source.splitControl s (d + 1) ys).2) := by
  rcases hkw with rfl | rfl <;> rw [Source.splitControl] <;> simp

theorem split_close (s : Bool) (d : Nat) (ys : List SExp) :
    Source.splitControl s (d + 1) (.atom (.sym "end") :: ys) =
      (.atom (.sym "end") :: (Source.splitControl s d ys).1, (Source.splitControl s d ys).2) := by
  rw [Source.splitControl]; simp

/-- **A balanced run is passed over whole**, at any depth. -/
theorem split_balanced (s : Bool) {body : List SExp} (hb : Balanced body) :
    ∀ (d : Nat) (zs : List SExp), Source.splitControl s d (body ++ zs) =
      (body ++ (Source.splitControl s d zs).1, (Source.splitControl s d zs).2) := by
  induction hb with
  | nil => intro d zs; simp
  | tok hx _ ih =>
    intro d zs
    rw [List.cons_append, split_plain s d hx, ih]
    simp
  | group hkw _ _ ihi ih =>
    intro d zs
    simp only [List.cons_append, List.append_assoc]
    rw [split_open s d hkw, ihi, split_close, ih]

/-- At depth `0`, the scan stops at the `end` after a balanced body. -/
theorem split_body_end (s : Bool) {body : List SExp} (hb : Balanced body) (rest : List SExp) :
    Source.splitControl s 0 (body ++ .atom (.sym "end") :: rest) =
      (body, .atom (.sym "end") :: rest) := by
  rw [split_balanced s hb]
  rw [Source.splitControl]
  simp

/-! ## The block header -/

/-- The result clause `(result T)` of an integer type. -/
abbrev resultTree (t : IntType) : SExp :=
  listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]

/-- The header `header? "block"` gives a value block `block (result T) …`. -/
def blockHeader (t : IntType) (tail : List SExp) : Source.Header :=
  ⟨none, [], none, [], [resultTree t], [], tail⟩

theorem headed_atom (kw : String) (a : Atom) : Source.headed kw (.atom a) = false := rfl

theorem header_block (t : IntType) (tail : List SExp) (ht : ∀ x ∈ tail.head?, ∃ a, x = .atom a) :
    Source.header? "block" (listOf (.atom (.sym "block") :: resultTree t :: tail)) =
      some (blockHeader t tail) := by
  have hres : (tail.takeWhile (Source.headed "result")) = [] := by
    cases tail with
    | nil => rfl
    | cons y ys =>
      obtain ⟨a, rfl⟩ := ht y (by simp)
      simp [headed_atom]
  have hloc : (tail.takeWhile (Source.headed "local")) = [] := by
    cases tail with
    | nil => rfl
    | cons y ys =>
      obtain ⟨a, rfl⟩ := ht y (by simp)
      simp [headed_atom]
  have hs : Source.stripId (resultTree t :: tail) = (none, resultTree t :: tail) := rfl
  have hh : ∀ kw, Source.headed kw (resultTree t) = ("result" == kw) := by
    intro kw; simp [-listOf_cons, Source.headed, toList?_listOf]
  simp [-listOf_cons, Source.header?, toList?_listOf, hs, hh, hres, hloc, blockHeader]

theorem results_block (I : IdCtx) (t : IntType) :
    (Source.concat? (Source.result? I) [resultTree t]).map Subtype.val = some [.num (.int t)] := by
  cases t <;> rfl

theorem blockSignature_value (I : IdCtx) (t : IntType) (tail : List SExp) :
    (Source.blockSignature? I (blockHeader t tail)).map Subtype.val =
      some (.value (ValType.num (.int t))) := by
  obtain ⟨⟨_, pr⟩, hr, hv⟩ := Option.map_eq_some_iff.mp (results_block I t)
  change _ = [ValType.num (.int t)] at hv
  subst hv
  have hps : Source.concat? (Source.param? I) (blockHeader t tail).params =
      some ⟨[], ⟨[], .nil, rfl, by decide⟩⟩ := rfl
  have hr' : Source.concat? (Source.result? I) (blockHeader t tail).results = some ⟨_, pr⟩ := hr
  simp only [Source.blockSignature?, hps, hr', Option.bind_eq_bind, Option.bind_some]
  simp [blockHeader]

/-! ## The block instruction -/

/-- The flat run `block (result T) body end`. -/
abbrev blockToks (t : IntType) (body : List SExp) : List SExp :=
  .atom (.sym "block") :: resultTree t :: (body ++ [.atom (.sym "end")])

theorem endName_none (rest : List SExp) (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail) :
    (Source.endName? none rest).map (fun e => (e.tokens, e.rest)) = some ([], rest) := by
  unfold Source.endName?
  split
  · rename_i n tail
    exact absurd rfl (hrest n tail)
  · rfl

/-- **The control step**: `controlFuel?` reads `block (result T) body end` as one value block. -/
theorem control_block (I : IdCtx) (t : IntType) {body : List SExp} (code : List Instr)
    (rest : List SExp) (f : Nat) (hb : Balanced body) (hb0 : ∀ x ∈ body.head?, ∃ a, x = .atom a)
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hbody : (Source.exprFuel? f { I with labels := none :: I.labels } body).map Subtype.val =
      some code) :
    ((Source.controlFuel? (f + 1) I
      (.atom (.sym "block") :: resultTree t :: (body ++ .atom (.sym "end") :: rest))).map
      fun p => (p.instruction, p.rest)) = some (.block (.value (.num (.int t))) code, rest) := by
  have hhd : ∀ x ∈ (body ++ .atom (.sym "end") :: rest).head?, ∃ a, x = .atom a := by
    cases body with
    | nil => simp
    | cons y ys => simpa using hb0 y (by simp)
  have hh := header_block t _ hhd
  obtain ⟨⟨_, psig⟩, hsig, hsv⟩ := Option.map_eq_some_iff.mp
    (blockSignature_value I t (body ++ .atom (.sym "end") :: rest))
  change _ = BlockType.value (ValType.num (.int t)) at hsv
  subst hsv
  obtain ⟨⟨_, pb⟩, hbd, hbv⟩ := Option.map_eq_some_iff.mp hbody
  change _ = code at hbv
  subst hbv
  have hsplit := split_body_end false hb rest
  obtain ⟨⟨etoks, erest, esound⟩, hen, hev⟩ := Option.map_eq_some_iff.mp (endName_none rest hrest)
  simp only [Prod.mk.injEq] at hev
  obtain ⟨rfl, rfl⟩ := hev
  simp only [Source.controlFuel?, hh, Option.bind_eq_bind, Option.bind_some, hsig]
  simp [Source.label?, blockHeader, Source.mapCertified, hsplit, hen, Source.idSyntax,
    Source.Header.typeSyntax]
  rw [show (Source.splitControl false 0
      (List.drop 0 (body ++ .atom (.sym "end") :: erest))).1 = body by simp [hsplit], hbd]
  rfl

/-- **The cursor step**: `Source.exprFuel?` reads `block (result T) body end` as one value
block, then the rest. -/
theorem exprFuel_block (I : IdCtx) (t : IntType) {body : List SExp} (code : List Instr)
    (rest : List SExp) (f : Nat) (hb : Balanced body) (hb0 : ∀ x ∈ body.head?, ∃ a, x = .atom a)
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hbody : (Source.exprFuel? f { I with labels := none :: I.labels } body).map Subtype.val =
      some code) :
    (Source.exprFuel? (f + 2) I (blockToks t body ++ rest)).map Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun d => .block (.value (.num (.int t))) code :: d.1 := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp
    (control_block I t code rest f hb hb0 hrest hbody)
  rcases p with ⟨c, r, i, hs, hso⟩
  simp only [Prod.mk.injEq] at hpv
  obtain ⟨rfl, rfl⟩ := hpv
  have hxs : blockToks t body ++ r =
      .atom (.sym "block") :: (resultTree t :: (body ++ .atom (.sym "end") :: r)) := by
    simp [blockToks]
  rw [hxs, Source.exprFuel?]
  simp only [hp, Option.bind_eq_bind, Option.bind_some, ite_true]
  cases Source.exprFuel? (f + 1) I r <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BlockWatParse
