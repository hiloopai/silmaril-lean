module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBlockWatParse

@[expose] public section

/-! # Proofs: the WAT reader on a flat result-valued `if` -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteWatParse

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BlockWatParse

/-! ## The splitter at `else` -/

theorem split_else (zs : List SExp) :
    Source.splitControl true 0 (.atom (.sym "else") :: zs) = ([], .atom (.sym "else") :: zs) := by
  rw [Source.splitControl]; simp

/-- With `stopElse`, the scan passes over a balanced branch and stops at the `else` after it. -/
theorem split_then_else {a : List SExp} (ha : Balanced a) (zs : List SExp) :
    Source.splitControl true 0 (a ++ .atom (.sym "else") :: zs) =
      (a, .atom (.sym "else") :: zs) := by
  rw [split_balanced true ha 0, split_else]; simp

/-! ## The `if` header -/

theorem header_if (t : IntType) (tail : List SExp) (ht : ∀ x ∈ tail.head?, ∃ a, x = .atom a) :
    Source.header? "if" (listOf (.atom (.sym "if") :: resultTree t :: tail)) =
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

/-! ## The control steps -/

/-- **Omitted `else`**: `if (result T) a end rest`. -/
theorem control_ifNoElse (I : IdCtx) (t : IntType) {a : List SExp} (ca : List Instr)
    (rest : List SExp) (f : Nat) (ha : Balanced a) (ha0 : ∀ x ∈ a.head?, ∃ y, x = .atom y)
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } a).map Subtype.val =
      some ca) :
    ((Source.controlFuel? (f + 1) I
      (.atom (.sym "if") :: resultTree t :: (a ++ .atom (.sym "end") :: rest))).map
      fun p => (p.instruction, p.rest)) = some (.if_ (.value (.num (.int t))) ca [], rest) := by
  have hhd : ∀ x ∈ (a ++ .atom (.sym "end") :: rest).head?, ∃ y, x = .atom y := by
    cases a with
    | nil => simp
    | cons y ys => simpa using ha0 y (by simp)
  have hh := header_if t _ hhd
  obtain ⟨⟨_, psig⟩, hsig, hsv⟩ := Option.map_eq_some_iff.mp
    (blockSignature_value I t (a ++ .atom (.sym "end") :: rest))
  change _ = BlockType.value (ValType.num (.int t)) at hsv
  subst hsv
  obtain ⟨⟨_, pa⟩, had, hav⟩ := Option.map_eq_some_iff.mp hca
  change _ = ca at hav
  subst hav
  have hsplit := split_body_end true ha rest
  obtain ⟨⟨etoks, erest, esound⟩, hen, hev⟩ := Option.map_eq_some_iff.mp (endName_none rest hrest)
  simp only [Prod.mk.injEq] at hev
  obtain ⟨rfl, rfl⟩ := hev
  simp only [Source.controlFuel?, hh, Option.bind_eq_bind, Option.bind_some, hsig]
  simp [Source.label?, blockHeader, Source.mapCertified, hsplit, hen, Source.idSyntax,
    Source.Header.typeSyntax]
  rw [show (Source.splitControl true 0
      (List.drop 0 (a ++ .atom (.sym "end") :: erest))).1 = a by simp [hsplit], had]
  rfl

/-- **Explicit `else`**: `if (result T) a else b end rest`. -/
theorem control_ifElse (I : IdCtx) (t : IntType) {a b : List SExp} (ca cb : List Instr)
    (rest : List SExp) (f : Nat) (ha : Balanced a) (ha0 : ∀ x ∈ a.head?, ∃ y, x = .atom y)
    (hb : Balanced b) (hb0 : ∀ n, b.head? ≠ some (.atom (.id n)))
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } a).map Subtype.val =
      some ca)
    (hcb : (Source.exprFuel? f { I with labels := none :: I.labels } b).map Subtype.val =
      some cb) :
    ((Source.controlFuel? (f + 1) I
      (.atom (.sym "if") :: resultTree t ::
        (a ++ .atom (.sym "else") :: (b ++ .atom (.sym "end") :: rest)))).map
      fun p => (p.instruction, p.rest)) = some (.if_ (.value (.num (.int t))) ca cb, rest) := by
  have hhd : ∀ x ∈ (a ++ .atom (.sym "else") :: (b ++ .atom (.sym "end") :: rest)).head?,
      ∃ y, x = .atom y := by
    cases a with
    | nil => simp
    | cons y ys => simpa using ha0 y (by simp)
  have hh := header_if t _ hhd
  obtain ⟨⟨_, psig⟩, hsig, hsv⟩ := Option.map_eq_some_iff.mp
    (blockSignature_value I t (a ++ .atom (.sym "else") :: (b ++ .atom (.sym "end") :: rest)))
  change _ = BlockType.value (ValType.num (.int t)) at hsv
  subst hsv
  obtain ⟨⟨_, pa⟩, had, hav⟩ := Option.map_eq_some_iff.mp hca
  change _ = ca at hav
  subst hav
  obtain ⟨⟨_, pb⟩, hbd, hbv⟩ := Option.map_eq_some_iff.mp hcb
  change _ = cb at hbv
  subst hbv
  have hsplitA := split_then_else ha (b ++ .atom (.sym "end") :: rest)
  have hsplitB := split_body_end false hb rest
  have hbrest : ∀ n tail, b ++ .atom (.sym "end") :: rest ≠ .atom (.id n) :: tail := by
    intro n tail h
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact hb0 n (by simp [h.1])
  obtain ⟨⟨ltoks, lrest, lsound⟩, hel, hlv⟩ :=
    Option.map_eq_some_iff.mp (endName_none _ hbrest)
  simp only [Prod.mk.injEq] at hlv
  obtain ⟨rfl, rfl⟩ := hlv
  obtain ⟨⟨etoks, erest, esound⟩, hen, hev⟩ := Option.map_eq_some_iff.mp (endName_none rest hrest)
  simp only [Prod.mk.injEq] at hev
  obtain ⟨rfl, rfl⟩ := hev
  simp only [Source.controlFuel?, hh, Option.bind_eq_bind, Option.bind_some, hsig]
  simp [Source.label?, blockHeader, Source.mapCertified, hsplitA, hel, hsplitB, hen,
    Source.idSyntax, Source.Header.typeSyntax]
  rw [show (Source.splitControl true 0 (List.drop 0
      (a ++ .atom (.sym "else") :: (b ++ .atom (.sym "end") :: erest)))).1 = a by
        simp [hsplitA], had,
    show (Source.splitControl false 0 (b ++ .atom (.sym "end") :: erest)).1 = b by
      simp [hsplitB], hbd]
  rfl

/-! ## The cursor steps -/

theorem exprFuel_ifNoElse (I : IdCtx) (t : IntType) {a : List SExp} (ca : List Instr)
    (rest : List SExp) (f : Nat) (ha : Balanced a) (ha0 : ∀ x ∈ a.head?, ∃ y, x = .atom y)
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } a).map Subtype.val =
      some ca) :
    (Source.exprFuel? (f + 2) I
      (.atom (.sym "if") :: resultTree t :: (a ++ [.atom (.sym "end")]) ++ rest)).map
        Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun d => .if_ (.value (.num (.int t))) ca [] :: d.1 := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp
    (control_ifNoElse I t ca rest f ha ha0 hrest hca)
  rcases p with ⟨c, r, i, hs, hso⟩
  simp only [Prod.mk.injEq] at hpv
  obtain ⟨rfl, rfl⟩ := hpv
  have hxs : (.atom (.sym "if") :: resultTree t :: (a ++ [.atom (.sym "end")]) ++ r :
      List SExp) = .atom (.sym "if") :: (resultTree t :: (a ++ .atom (.sym "end") :: r)) := by
    simp
  rw [hxs, Source.exprFuel?]
  simp only [hp, Option.bind_eq_bind, Option.bind_some, ite_true]
  cases Source.exprFuel? (f + 1) I r <;> rfl

theorem exprFuel_ifElse (I : IdCtx) (t : IntType) {a b : List SExp} (ca cb : List Instr)
    (rest : List SExp) (f : Nat) (ha : Balanced a) (ha0 : ∀ x ∈ a.head?, ∃ y, x = .atom y)
    (hb : Balanced b) (hb0 : ∀ n, b.head? ≠ some (.atom (.id n)))
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } a).map Subtype.val =
      some ca)
    (hcb : (Source.exprFuel? f { I with labels := none :: I.labels } b).map Subtype.val =
      some cb) :
    (Source.exprFuel? (f + 2) I
      (.atom (.sym "if") :: resultTree t ::
        (a ++ .atom (.sym "else") :: (b ++ [.atom (.sym "end")])) ++ rest)).map Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun d => .if_ (.value (.num (.int t))) ca cb :: d.1 := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp
    (control_ifElse I t ca cb rest f ha ha0 hb hb0 hrest hca hcb)
  rcases p with ⟨c, r, i, hs, hso⟩
  simp only [Prod.mk.injEq] at hpv
  obtain ⟨rfl, rfl⟩ := hpv
  have hxs : (.atom (.sym "if") :: resultTree t ::
      (a ++ .atom (.sym "else") :: (b ++ [.atom (.sym "end")])) ++ r : List SExp) =
      .atom (.sym "if") ::
        (resultTree t :: (a ++ .atom (.sym "else") :: (b ++ .atom (.sym "end") :: r))) := by
    simp
  rw [hxs, Source.exprFuel?]
  simp only [hp, Option.bind_eq_bind, Option.bind_some, ite_true]
  cases Source.exprFuel? (f + 1) I r <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteWatParse
