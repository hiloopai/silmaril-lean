module

public import Silmaril.Languages.Rust.Grammar.LocalBlock.Defs
import all Silmaril.Languages.Rust.Grammar.LocalBlock.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import Silmaril.Languages.Rust.Grammar.MacroInvocation.Thms

namespace Silmaril.Languages.Rust.Grammar

private theorem macroHead_iff {eof : Nat} {trees : List TokenTree} :
    macroHead eof trees = true ↔ LocalMacroHead eof trees := by
  cases h : parseSimplePathPrefix eof trees with
  | error => simp [macroHead, LocalMacroHead, h]
  | ok v =>
    rcases v with ⟨path, rest⟩
    simp [macroHead, LocalMacroHead, h, and_assoc]

private theorem dispatch_iff {eof : Nat} {trees : List TokenTree} {d : LocalDispatch} :
    selectLocalDispatch eof trees = d ↔ LocalDispatchPrefix eof trees d := by
  constructor
  · intro h
    unfold selectLocalDispatch at h
    cases hd : parseItemDecorationPrefix eof trees with
    | error => simp only [hd] at h; subst d; exact .undecoratedError hd
    | ok v =>
      rcases v with ⟨dec, input⟩
      cases hl : localDeclarationHead input with
      | true => simp [hd, hl] at h; subst d; exact .declaration hd hl
      | false =>
        cases hm : macroHead eof input with
        | false =>
          simp [hd, hl, hm] at h
          subst d
          apply LocalDispatchPrefix.ordinary hd hl
          intro h
          have hb := macroHead_iff.mpr h
          simp [hm] at hb
        | true =>
          simp [hd, hl, hm] at h
          subst d
          exact .macroStatement hd hl (macroHead_iff.mp hm)
  · intro h
    cases h with
    | undecoratedError h => simp [selectLocalDispatch, h]
    | ordinary h hn hm =>
      have hh : macroHead _ _ = false := Bool.eq_false_iff.mpr (fun h => hm (macroHead_iff.mp h))
      simp [selectLocalDispatch, h, hn, hh]
    | declaration h hd => simp [selectLocalDispatch, h, hd]
    | macroStatement h hn hm => simp [selectLocalDispatch, h, hn, macroHead_iff.mpr hm]

private theorem decl_iff {eof : Nat} {trees rest : List TokenTree} {item : Decorated LocalDeclaration} :
    parseLocalDeclaration eof trees = .ok (item, rest) ↔ LocalDeclarationPrefix eof trees item rest := by
  rcases item with ⟨dec, value⟩
  cases hp : parseItemPrefix eof trees with
  | error => simp [parseLocalDeclaration, LocalDeclarationPrefix, hp, bind, Except.bind]
  | ok v =>
    rcases v with ⟨⟨dec', ordinary⟩, tail⟩
    cases hc : selectedDeclaration ordinary with
    | none => simp [parseLocalDeclaration, LocalDeclarationPrefix, hp, hc, bind, Except.bind]
    | some i =>
      simp [parseLocalDeclaration, LocalDeclarationPrefix, hp, hc, bind, Except.bind, pure, Except.pure,
        and_assoc, and_comm]

private theorem macroEnd_iff {eof : Nat} {delim : Delimiter} {trees rest : List TokenTree} {semi : Option Span} :
    parseMacroEnd eof delim trees = .ok (semi, rest) ↔ LocalMacroEnd delim trees semi rest := by
  constructor
  · intro h
    unfold parseMacroEnd at h
    split at h
    · simp [pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      exact .semi
    · rename_i noSemi
      split at h
      · rename_i okBrace
        have hb : delim = .brace ∧ localMacroPostfix trees = false := by simpa using okBrace
        obtain ⟨rfl, hp⟩ := hb
        simp [pure, Except.pure] at h
        rcases h with ⟨rfl, rfl⟩
        exact .brace noSemi hp
      · contradiction
  · intro h
    cases h with
    | semi => rfl
    | brace noSemi hp =>
      unfold parseMacroEnd
      split
      · exact (noSemi _ _ _ rfl).elim
      · simp [hp, pure, Except.pure]

private theorem entry_iff {fuel eof : Nat} {trees : List TokenTree}
    {step : Sum (Option Expr) (LocalBlockEntry × List TokenTree)} :
    parseLocalEntry fuel eof trees = .ok step ↔ LocalEntrySyntax fuel eof trees step := by
  constructor
  · intro h
    cases hd : selectLocalDispatch eof trees with
    | legacy =>
      cases hl : Parser.legacyBlockEntryPrefix fuel eof trees with
      | error => simp [parseLocalEntry, hd, hl, bind, Except.bind] at h
      | ok v =>
        cases v with
        | inl t =>
          simp [parseLocalEntry, hd, hl, bind, Except.bind, pure, Except.pure] at h
          subst step
          exact .tail (dispatch_iff.mp hd) hl
        | inr p =>
          rcases p with ⟨s, rest⟩
          simp [parseLocalEntry, hd, hl, bind, Except.bind, pure, Except.pure] at h
          subst step
          exact .legacy (dispatch_iff.mp hd) hl
    | declaration =>
      cases hp : parseLocalDeclaration eof trees with
      | error => simp [parseLocalEntry, hd, hp, bind, Except.bind] at h
      | ok v =>
        rcases v with ⟨item, rest⟩
        simp [parseLocalEntry, hd, hp, bind, Except.bind, pure, Except.pure] at h
        subst step
        exact .declaration (dispatch_iff.mp hd) (decl_iff.mp hp)
    | macroStatement dec input =>
      simp only [parseLocalEntry, hd, parseLocalMacro, bind, Except.bind, pure, Except.pure] at h
      cases hv : dec.visibility with
      | some v => simp [hv] at h
      | none =>
        cases hm : parseBareMacroInvocationPrefix eof input with
        | error => simp [hv, hm] at h
        | ok v =>
          rcases v with ⟨inv, afterGroup⟩
          cases he : parseMacroEnd eof inv.payload.delimiter afterGroup with
          | error => simp [hv, hm, he] at h
          | ok v =>
            rcases v with ⟨semi, rest⟩
            simp [hv, hm, he] at h
            subst step
            exact .macroStatement (dispatch_iff.mp hd) hv (parseBareMacroInvocationPrefix_sound hm) (macroEnd_iff.mp he)
  · intro h
    cases h with
    | tail hd hp | legacy hd hp => simp [parseLocalEntry, dispatch_iff.mpr hd, hp, bind, Except.bind, pure, Except.pure]
    | declaration hd hp => simp [parseLocalEntry, dispatch_iff.mpr hd, decl_iff.mpr hp, bind, Except.bind, pure, Except.pure]
    | macroStatement hd hv hm he =>
      simp [parseLocalEntry, dispatch_iff.mpr hd, parseLocalMacro, hv, parseBareMacroInvocationPrefix_complete hm,
        macroEnd_iff.mpr he, bind, Except.bind, pure, Except.pure]

private theorem contents_iff {fuel eof : Nat} {trees : List TokenTree} {items : List LocalBlockEntry} {tail : Option Expr} :
    parseLocalContents eof fuel trees = .ok (items, tail) ↔ LocalBlockContents eof fuel trees items tail := by
  induction fuel generalizing trees items tail with
  | zero => exact ⟨fun h => by contradiction, fun h => by cases h⟩
  | succ fuel ih =>
    constructor
    · intro h
      cases hs : parseLocalEntry fuel eof trees with
      | error => simp [parseLocalContents, hs, bind, Except.bind] at h
      | ok step =>
        cases step with
        | inl t =>
          simp [parseLocalContents, hs, bind, Except.bind, pure, Except.pure] at h
          rcases h with ⟨rfl, rfl⟩
          exact .finish (entry_iff.mp hs)
        | inr p =>
          rcases p with ⟨item, rest⟩
          cases ht : parseLocalContents eof fuel rest with
          | error => simp [parseLocalContents, hs, ht, bind, Except.bind] at h
          | ok v =>
            rcases v with ⟨is, t⟩
            simp [parseLocalContents, hs, ht, bind, Except.bind, pure, Except.pure] at h
            rcases h with ⟨rfl, rfl⟩
            exact .cons (entry_iff.mp hs) (ih.mp ht)
    · intro h
      cases h with
      | finish s => simp [parseLocalContents, entry_iff.mpr s, bind, Except.bind, pure, Except.pure]
      | cons s h => simp [parseLocalContents, entry_iff.mpr s, ih.mpr h, bind, Except.bind, pure, Except.pure]

public theorem Proofs.parseSelectedLocalBlockPrefixWithFuel_iff {fuel eof : Nat} {trees rest : List TokenTree} {b : LocalBlock} :
    parseSelectedLocalBlockPrefixWithFuel fuel eof trees = .ok (b, rest) ↔ SelectedLocalBlockPrefix fuel trees b rest := by
  constructor
  · intro h
    unfold parseSelectedLocalBlockPrefixWithFuel at h
    split at h <;> try contradiction
    rename_i n opening closing children suffix
    cases hs : parseLocalContents closing.startByte n children with
    | error => simp [hs, bind, Except.bind] at h
    | ok v =>
      rcases v with ⟨items, tail⟩
      simp [hs, bind, Except.bind, pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      exact .brace (contents_iff.mp hs)
  · intro h
    cases h with
    | brace hc => simp [parseSelectedLocalBlockPrefixWithFuel, contents_iff.mpr hc, bind, Except.bind, pure, Except.pure]

public theorem Proofs.parseSelectedLocalBlock_iff {stream : TokenStream} {block : LocalBlock} :
    parseSelectedLocalBlock stream = .ok block ↔ SelectedLocalBlockSyntax stream block := by
  unfold parseSelectedLocalBlock SelectedLocalBlockSyntax
  rw [← Proofs.parseSelectedLocalBlockPrefixWithFuel_iff (eof := stream.eofByte)]
  cases h : parseSelectedLocalBlockPrefixWithFuel (8 * stream.eofByte + 16) stream.eofByte stream.trees with
  | error => simp [bind, Except.bind]
  | ok value =>
    rcases value with ⟨b, rest⟩
    cases rest <;> simp [bind, Except.bind, pure, Except.pure]

private theorem legacyMap_inj {xs ys : List Stmt}
    (h : xs.map LocalBlockEntry.legacy = ys.map LocalBlockEntry.legacy) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons s xs ih =>
    cases ys with
    | nil => simp at h
    | cons t ys =>
      simp only [List.map_cons, List.cons.injEq, LocalBlockEntry.legacy.injEq] at h
      rw [h.1, ih h.2]

private theorem projectEntries_iff {items : List LocalBlockEntry} {stmts : List Stmt} :
    items.mapM LocalBlockEntry.projectLegacy = some stmts ↔ items = stmts.map LocalBlockEntry.legacy := by
  induction items generalizing stmts with
  | nil => cases stmts <;> simp
  | cons item items ih =>
    cases item with
    | declaration | macroStatement => cases stmts <;> simp [LocalBlockEntry.projectLegacy, bind, Option.bind]
    | legacy stmt =>
      cases hp : items.mapM LocalBlockEntry.projectLegacy with
      | none =>
        cases stmts with
        | nil => simp [LocalBlockEntry.projectLegacy, bind, Option.bind, hp]
        | cons s ss =>
          have neq : items ≠ ss.map LocalBlockEntry.legacy := fun h => by
            have hh := ih.mpr h
            rw [hp] at hh
            contradiction
          simp [LocalBlockEntry.projectLegacy, bind, Option.bind, hp, neq]
      | some ss =>
        cases stmts with
        | nil => simp [LocalBlockEntry.projectLegacy, bind, Option.bind, hp]
        | cons s tail =>
          have he := ih.mp hp
          simp only [List.mapM_cons, LocalBlockEntry.projectLegacy, bind, Option.bind, hp, pure, Option.some.injEq,
            List.map_cons, List.cons.injEq, LocalBlockEntry.legacy.injEq]
          rw [he]
          exact and_congr_right (fun _ => ⟨congrArg _, legacyMap_inj⟩)

public theorem Proofs.localBlock_projectLegacy_iff {block : LocalBlock} {value : Block} :
    block.projectLegacy = some value ↔
      block.entries = value.stmts.map LocalBlockEntry.legacy ∧ block.span = value.span ∧ block.tail = value.tail := by
  rcases value with ⟨span, stmts, tail⟩
  unfold LocalBlock.projectLegacy
  cases hp : block.entries.mapM LocalBlockEntry.projectLegacy with
  | none =>
    have hn : block.entries ≠ stmts.map LocalBlockEntry.legacy := by
      intro h
      have hs := projectEntries_iff.mpr h
      rw [hp] at hs
      contradiction
    exact ⟨fun h => by contradiction, fun h => (hn h.1).elim⟩
  | some ss =>
    have hs := projectEntries_iff.mp hp
    have inj : ss.map LocalBlockEntry.legacy = stmts.map LocalBlockEntry.legacy ↔ ss = stmts :=
      ⟨legacyMap_inj, congrArg _⟩
    simp [Block.stmts, Block.span, Block.tail, hs, inj, and_assoc, and_comm]

public theorem Proofs.localDeclaration_commit {fuel eof : Nat} {opening closing : Span} {children rest : List TokenTree}
    {d : Diagnostic} (head : LocalDispatchPrefix closing.startByte children .declaration)
    (malformed : parseItemPrefix closing.startByte children = .error d) :
    parseSelectedLocalBlockPrefixWithFuel (fuel + 2) eof (.group .brace opening closing children :: rest) = .error d := by
  simp [parseSelectedLocalBlockPrefixWithFuel, parseLocalContents, parseLocalEntry, dispatch_iff.mpr head,
    parseLocalDeclaration, malformed, bind, Except.bind]

public theorem Proofs.localMacro_commit {fuel eof : Nat} {opening closing : Span} {children rest input : List TokenTree}
    {d : Diagnostic} {dec : ItemDecoration}
    (head : LocalDispatchPrefix closing.startByte children (.macroStatement dec input)) (visible : dec.visibility = none)
    (malformed : parseBareMacroInvocationPrefix closing.startByte input = .error d) :
    parseSelectedLocalBlockPrefixWithFuel (fuel + 2) eof (.group .brace opening closing children :: rest) = .error d := by
  simp [parseSelectedLocalBlockPrefixWithFuel, parseLocalContents, parseLocalEntry, dispatch_iff.mpr head,
    parseLocalMacro, visible, malformed, bind, Except.bind]

end Silmaril.Languages.Rust.Grammar
