module

public import Silmaril.Proofs.Markup.Compare.Portable.Document.Xml
public import Silmaril.Proofs.Markup.Compare.Portable.Browser

/-! # The modelled browser parser on portable documents

`Browser.parseBytes .document` returns `browserDocument ts` on
`serializeDocument ts` for every `Payload ts`.

The tokenizer emits the skeleton's six tags around `tokensList ts`. The tree
builder's first four steps (`initial` through `afterHead`) are computed on the
concrete arena `s4`, where the payload is read in "in body" mode under `body`
(node 3) by the fragment proof's `forest`. The closing `body` and `html` tags and
end of file change only the insertion mode. -/

@[expose] public section

namespace Silmaril.Proofs.Markup.Compare.Portable.Document

open Silmaril.Markup.Compare.Portable
open Silmaril.Proofs.Markup.Compare.Portable
open Silmaril.Proofs.Markup.Compare.Portable.Browser
open Silmaril.Parse.Html.Browser
open Silmaril.Parse.Html.Browser.Tree
open Silmaril.Parse.Html.Browser.Tokenize

theorem forestOk_of_doc : ∀ (b : Bool) (ts : List Tree), docForestOk b ts = true → forestOk b ts = true
  | _, [], _ => by simp [forestOk]
  | b, .text cs :: ts, h => by
      obtain ⟨hb, hne, hcs, hts⟩ := docText_of_ok h
      have := forestOk_of_doc true ts hts
      subst hb
      simp only [forestOk, itemOk, Tree.isText, this, Bool.and_true, Bool.not_false,
        Bool.true_and]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
      exact ⟨hne, fun c hc => (docText_facts (hcs c hc)).2.2.2.2⟩
  | b, .element n cs :: ts, h => by
      obtain ⟨hn, hcs, hts⟩ := docElement_of_ok h
      simp [forestOk, itemOk, Tree.isText, safeTag_of_doc hn, forestOk_of_doc false cs hcs,
        forestOk_of_doc false ts hts]
termination_by _ ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

/-- The root start tag. -/
def htmlTok : Token := .startTag "html" [("xmlns", Silmaril.Formats.Xhtml.xhtmlNamespace)] false

theorem tag_html (f : Nat) (rest : List Char) :
    tag false (f + 50) .tagName {} ("html xmlns=\"http://www.w3.org/1999/xhtml\">".toList ++ rest) =
      .emit htmlTok rest := by
  set_option maxRecDepth 100000 in rfl

/-- The tokens of a portable document. -/
def skeletonTokens (ts : List Tree) : List Token :=
  htmlTok :: .startTag "head" [] false :: .endTag "head" :: .startTag "body" [] false ::
    (tokensList ts ++ [.endTag "body", .endTag "html", .endOfFile])

theorem documentOpen_eq (X : List Char) : documentOpen.toList ++ X =
    '<' :: ("html xmlns=\"http://www.w3.org/1999/xhtml\">".toList ++
      ('<' :: ("head".toList ++ '>' :: ('<' :: '/' :: ("head".toList ++ '>' :: ('<' ::
        ("body".toList ++ '>' :: X))))))) := by
  simp only [documentOpen]; rfl

theorem documentClose_eq : documentClose.toList =
    '<' :: '/' :: ("body".toList ++ '>' :: ('<' :: '/' :: ("html".toList ++ '>' :: []))) := by
  simp only [documentClose]; rfl

theorem run_html (f : Nat) (rest : List Char) (acc : List Token) :
    run (f + 1) ('<' :: ("html xmlns=\"http://www.w3.org/1999/xhtml\">".toList ++ rest)) acc =
      run f rest (htmlTok :: acc) := by
  have e : "html xmlns=\"http://www.w3.org/1999/xhtml\">".toList =
      'h' :: "tml xmlns=\"http://www.w3.org/1999/xhtml\">".toList := rfl
  have ht := tag_html (4 * (rest.length + 42 + 1) - 50) rest
  rw [show 4 * (rest.length + 42 + 1) - 50 + 50 = 4 * (('h' :: ("tml xmlns=\"http://www.w3.org/1999/xhtml\">".toList ++ rest)).length + 1) by
    simp; omega] at ht
  rw [e, List.cons_append] at ht ⊢
  exact run_open f 'h' _ rest acc htmlTok (by decide) (by decide) (by decide) (by decide) ht

theorem tokenize_document {ts : List Tree} (h : Payload ts) :
    tokenize (String.ofList (documentSource ts)) = skeletonTokens ts := by
  unfold tokenize
  simp only [String.toList_ofList]
  rw [normalizeNewlines_id _ (documentSource_no_cr h)]
  have hlen := length_documentSource ts
  generalize hF : (documentSource ts).length + 1 = F
  have hF' : (documentSource ts).length < F := by omega
  simp only [documentSource, List.append_assoc] at hF' ⊢
  rw [documentOpen_eq] at hF' ⊢
  obtain ⟨f1, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
  rw [run_html]
  have hR := renderList_no_cr false ts h.1
  have hc : documentClose.toList.length = 14 := by decide
  obtain ⟨f2, hf2, e2⟩ := run_start tagChars_head
    ('<' :: '/' :: ("head".toList ++ '>' :: ('<' :: ("body".toList ++ '>' ::
      (renderList ts ++ documentClose.toList))))) f1 [htmlTok]
    (by simp at hF' ⊢; omega)
  rw [e2]
  obtain ⟨f3, hf3, e3⟩ := run_end tagChars_head _ f2 _ hf2
  rw [e3]
  obtain ⟨f4, hf4, e4⟩ := run_start tagChars_body _ f3 _ hf3
  rw [e4]
  obtain ⟨f5, hf5, e5⟩ := run_ok false ts (forestOk_of_doc false ts h.1) _ f4 _ hf4
  rw [e5, documentClose_eq] at *
  obtain ⟨f6, hf6, e6⟩ := run_end tagChars_body _ f5 _ hf5
  rw [e6]
  obtain ⟨f7, hf7, e7⟩ := run_end tagChars_html _ f6 _ hf6
  rw [e7]
  obtain ⟨g, rfl⟩ : ∃ g, f7 = g + 1 := ⟨f7 - 1, by simp at hf7; omega⟩
  simp [run, skeletonTokens]

/-- The arena after the skeleton's first four tags. -/
def s4 : State where
  nodes := #[{ kind := .document, children := [1] },
    { kind := .element "html" [("xmlns", Silmaril.Formats.Xhtml.xhtmlNamespace)], parent := some 0,
      children := [2, 3] },
    { kind := .element "head" [], parent := some 1 },
    { kind := .element "body" [], parent := some 1 }]
  stack := [3, 1]
  mode := .inBody
  head := some 2

theorem build_open (more : List Token) :
    build { repair := .standard } (htmlTok :: .startTag "head" [] false :: .endTag "head" ::
      .startTag "body" [] false :: more) = build s4 more := by
  rfl

theorem s4_inv : Inv 3 [1] s4 :=
  { stack := rfl, active := rfl, mode := rfl, skip := rfl
    good := by unfold Good; decide
    lt := by decide }

theorem s4_lastText : lastText s4 3 = false := rfl

theorem build_close {s : State} {out : List Node} (x : Ext 3 [1] s4 s out) :
    ∃ s', build s [.endTag "body", .endTag "html", .endOfFile] = .ok s' ∧ s'.nodes = s.nodes := by
  have hk : (s.slot 3).kind = .element "body" [] := by rw [x.kind]; rfl
  have h1 : process 8 s (.endTag "body") = .ok { s with mode := .afterBody } := by
    simp [process, x.inv.mode, State.inScope, State.inScopeBy, State.inScopeBy.go, x.inv.stack,
      State.name, hk]
    rfl
  rw [build_cons _ x.inv.skip h1]
  cases hf : s.fragment
  · refine ⟨{ s with mode := .inBody }, ?_, rfl⟩
    simp [build, process, hf, inBody, x.inv.skip]
    rfl
  · refine ⟨{ s with mode := .inBody }, ?_, rfl⟩
    simp [build, process, hf, inBody, x.inv.skip]
    rfl

theorem parseInput_document {ts : List Tree} (h : Payload ts) :
    parseInput .document (String.ofList (documentSource ts)) = .parsed (browserDocument ts) := by
  obtain ⟨s', e, x, _⟩ := forest false ts (forestOk_of_doc false ts h.1) s4 3 [1] s4_inv
    s4_lastText [.endTag "body", .endTag "html", .endOfFile]
  obtain ⟨s'', e', hn⟩ := build_close x
  have hbuild : build { repair := .standard } (tokenize (String.ofList (documentSource ts))) =
      .ok s'' := by
    rw [tokenize_document h, skeletonTokens, build_open, e, e']
  simp only [parseInput, parseInputWith, Tree.initial, hbuild]
  have hs : 4 ≤ s'.nodes.size := x.size
  have hr : ∀ c, s''.toNodes s''.nodes.size c = Browser.read s' c := fun c => by
    unfold Browser.read; rw [toNodes_nodes hn, hn]
  obtain ⟨new, hnew, _, hread⟩ := x.new
  have h0 : (s''.slot 0).children = [1] := by
    rw [show s''.slot 0 = s'.slot 0 by simp [slot_def, hn], x.same 0 (by decide) (by decide)]; rfl
  have g := x.inv.good
  have r1 : Browser.read s' 1 = [.element "html" [("xmlns", Silmaril.Formats.Xhtml.xhtmlNamespace)]
      (Browser.readList s' [2, 3])] := by
    rw [read_element g (by omega) (by rw [x.same 1 (by decide) (by decide)]; rfl),
      x.same 1 (by decide) (by decide)]; rfl
  have r2 : Browser.read s' 2 = [.element "head" [] []] := by
    rw [read_element g (by omega) (by rw [x.same 2 (by decide) (by decide)]; rfl),
      x.same 2 (by decide) (by decide)]; rfl
  have r3 : Browser.read s' 3 = [.element "body" [] (browserNodes ts)] := by
    rw [read_element g (by omega) (by rw [x.kind]; rfl), hnew, hread.symm]; rfl
  simp only [State.childrenOf, h0, hr, List.flatMap_cons, List.flatMap_nil, r1, Browser.readList, r2, r3]
  rfl

theorem parseBytes_serializeDocument {ts : List Tree} (h : Payload ts) :
    parseBytes .document (serializeDocument ts).toByteArray = .parsed (browserDocument ts) := by
  simp only [parseBytes, serializeDocument, toList_toByteArray, fromUTF8?_toUTF8]
  exact parseInput_document h

end Silmaril.Proofs.Markup.Compare.Portable.Document
