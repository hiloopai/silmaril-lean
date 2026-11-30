module

public import Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Grammar.Rules

public section

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Grammar

private theorem pathSegment_iff {spelling : String} :
    isPathSegment spelling = true ↔ IsVisibilityPathSegment spelling := by
  unfold isPathSegment IsVisibilityPathSegment isVisibilityPathRoot
  cases rawIdentText spelling <;> simp [and_assoc]

private theorem visibilityRoot_segment {spelling : String} (root : isVisibilityPathRoot spelling) :
    isPathSegment spelling = true := by
  simp [isVisibilityPathRoot] at root
  rcases root with rfl | rfl | rfl <;> rfl

private theorem pathSegment_sound {description : String} {tree : TokenTree}
    {segment : SimplePathSegment} (h : pathSegment description tree = .ok segment) :
    tree = .leaf segment.span (.word segment.spelling) ∧ IsVisibilityPathSegment segment.spelling := by
  unfold pathSegment at h
  split at h
  · split at h
    · cases h
      exact ⟨rfl, pathSegment_iff.mp ‹_›⟩
    · contradiction
  · contradiction

private theorem pathTail_sound {eofByte : Nat} {description : String}
    {trees : List TokenTree} {steps : List SimplePathStep}
    (h : pathTail eofByte description (fun _ => false) trees = .ok (steps, [])) :
    VisibilityPathTail trees steps := by
  fun_induction pathTail eofByte description (fun _ => false) trees generalizing steps with
  | case1 => contradiction
  | case2 left right separatorSpan separator tree rest _ ih =>
    cases segmentResult : pathSegment description tree with
    | error => simp [segmentResult, bind, Except.bind] at h
    | ok segment =>
      cases tailResult : pathTail eofByte description (fun _ => false) rest with
      | error => simp [segmentResult, tailResult, bind, Except.bind] at h
      | ok result =>
        rcases result with ⟨tail, suffix⟩
        simp [segmentResult, tailResult, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, word⟩ := pathSegment_sound segmentResult
        unfold pathSeparatorSpan at separator
        split at separator
        · cases separator
          exact .step word (ih tailResult)
        · contradiction
  | case3 => contradiction
  | case4 => simp [pure, Except.pure] at h
  | case5 =>
    cases h
    exact .nil

private theorem pathTail_complete {eofByte : Nat} {description : String}
    {trees : List TokenTree} {steps : List SimplePathStep} (h : VisibilityPathTail trees steps) :
    pathTail eofByte description (fun _ => false) trees = .ok (steps, []) := by
  induction h with
  | nil => rfl
  | step segment _ ih =>
    simp [pathTail, pathSeparatorSpan, pathSegment, pathSegment_iff.mpr segment, ih,
      bind, Except.bind, pure, Except.pure]

private theorem splitSimplePathSeparator_word (span : Span) (word : String) (rest : List TokenTree) :
    splitSimplePathSeparator (.leaf span (.word word) :: rest) = none := by
  cases rest <;> rfl

private theorem parseVisibilityPath_sound {closeSpan : Span} {trees : List TokenTree}
    {path : SimplePath} (h : parseVisibilityPrefix.parsePath closeSpan trees = .ok path) :
    VisibilityPath trees path := by
  unfold parseVisibilityPrefix.parsePath at h
  split at h
  · rename_i span spelling tail
    by_cases root : isVisibilityPathRoot spelling = true
    · simp [root, parseSimplePathPrefix, parseSimplePathPrefixBefore, splitSimplePathSeparator_word,
        pathSegment, visibilityRoot_segment root, bind, Except.bind, pure, Except.pure] at h
      cases tailResult : pathTail closeSpan.startByte "visibility path segment" (fun _ => false) tail with
      | error => simp [tailResult] at h
      | ok result =>
        rcases result with ⟨steps, _ | tree, rest⟩
        · simp [tailResult] at h
          cases h
          exact .path root (pathTail_sound tailResult)
        · simp [tailResult] at h
    · simp [root, bind, Except.bind] at h
  · contradiction

private theorem parseVisibilityPath_complete {closeSpan : Span} {trees : List TokenTree}
    {path : SimplePath} (h : VisibilityPath trees path) :
    parseVisibilityPrefix.parsePath closeSpan trees = .ok path := by
  cases h with
  | path root tail =>
    simp [parseVisibilityPrefix.parsePath, root, parseSimplePathPrefix, parseSimplePathPrefixBefore,
      splitSimplePathSeparator_word, pathSegment, visibilityRoot_segment root, pathTail_complete tail,
      bind, Except.bind, pure, Except.pure]

theorem parseVisibilityPrefix_sound {trees rest : List TokenTree} {visibility : Option Visibility}
    (h : parseVisibilityPrefix trees = .ok (visibility, rest)) :
    VisibilityPrefix trees visibility rest := by
  unfold parseVisibilityPrefix at h
  split at h
  · split at h
    · cases h
      exact .crate
    · cases h
      exact .self
    · cases h
      exact .super
    · simp only [bind, Except.bind, pure, Except.pure] at h
      split at h
      · contradiction
      · cases h
        exact .restrictedIn (parseVisibilityPath_sound ‹_›)
    · contradiction
  · rename_i pubSpan rest notParen
    cases h
    refine .bare ?_
    intro op cl children suffix eq
    subst rest
    exact notParen _ _ _ _ rfl
  · rename_i trees notRestricted notPub
    cases h
    exact .omitted notPub

theorem parseVisibilityPrefix_complete {trees rest : List TokenTree} {visibility : Option Visibility}
    (h : VisibilityPrefix trees visibility rest) :
    parseVisibilityPrefix trees = .ok (visibility, rest) := by
  cases h with
  | omitted noPub =>
    unfold parseVisibilityPrefix
    split
    · exact (noPub _ _ rfl).elim
    · exact (noPub _ _ rfl).elim
    · rfl
  | bare noRestriction =>
    unfold parseVisibilityPrefix
    split
    · rename_i eq
      exact (noRestriction _ _ _ _ (List.cons.inj eq).2).elim
    · rename_i eq
      cases eq
      rfl
    · rename_i noPub
      exact (noPub _ _ rfl).elim
  | crate => rfl
  | self => rfl
  | super => rfl
  | restrictedIn path =>
    simp [parseVisibilityPrefix, parseVisibilityPath_complete path, bind, Except.bind,
      pure, Except.pure]

end Silmaril.Proofs.Languages.Rust.Grammar
