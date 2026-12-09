module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCase.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Scan.Operational.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists (Outcome State StringCasePredicate)

def ReadsCaseMask (c : Char) (mask : UInt8) : Prop :=
  unicodeCaseRanges.HasLabel c.toNat mask ∨
    (mask = 0 ∧ ∀ label, ¬ unicodeCaseRanges.HasLabel c.toNat label)

def FoldCased (c : Char) : Prop :=
  ∃ mask, ReadsCaseMask c mask ∧ caseMaskIsCased mask = true

def StableCaseScalar (upper : Bool) (c : Char) : Prop :=
  ∃ mask, ReadsCaseMask c mask ∧ caseMaskStable upper mask = true

def ReadsTitleScalar (c : Char) (role : TitleScalar) : Prop :=
  ∃ mask, ReadsCaseMask c mask ∧ caseMaskTitle mask = role

inductive StableCaseScans (upper : Bool) (chars : List Char) : Bool → Prop where
  | uncased : (¬ ∃ c ∈ chars, FoldCased c) → StableCaseScans upper chars false
  | checked {flag : Bool} : (∃ c ∈ chars, FoldCased c) →
      ScalarScans (StableCaseScalar upper) chars flag → StableCaseScans upper chars flag

/-- The first flag records whether a cased scalar has been seen. The second
records whether the previous scalar was cased in the pinned title scan. -/
inductive TitleScans : Bool → Bool → List Char → Bool → Prop where
  | done {seen previous : Bool} : TitleScans seen previous [] seen
  | boundary {seen previous flag : Bool} {c : Char} {rest : List Char} :
      ReadsTitleScalar c .boundary → TitleScans seen false rest flag →
      TitleScans seen previous (c :: rest) flag
  | starter {seen flag : Bool} {c : Char} {rest : List Char} :
      ReadsTitleScalar c .starter → TitleScans true true rest flag →
      TitleScans seen false (c :: rest) flag
  | extraStarter {seen : Bool} {c : Char} {rest : List Char} :
      ReadsTitleScalar c .starter → TitleScans seen true (c :: rest) false
  | lowercase {seen flag : Bool} {c : Char} {rest : List Char} :
      ReadsTitleScalar c .lowercase → TitleScans true true rest flag →
      TitleScans seen true (c :: rest) flag
  | leadingLowercase {seen : Bool} {c : Char} {rest : List Char} :
      ReadsTitleScalar c .lowercase → TitleScans seen false (c :: rest) false
  | otherUppercase {seen previous : Bool} {c : Char} {rest : List Char} :
      ReadsTitleScalar c .otherUppercase → TitleScans seen previous (c :: rest) false

inductive StringCaseTests (state : State) (text : String) : StringCasePredicate → Outcome Lists.Value → Prop where
  | lower {flag : Bool} : StableCaseScans false text.toList flag →
      StringCaseTests state text .lower (.ok (.scalar (.bool flag)) state)
  | upper {flag : Bool} : StableCaseScans true text.toList flag →
      StringCaseTests state text .upper (.ok (.scalar (.bool flag)) state)
  | title {flag : Bool} : TitleScans false false text.toList flag →
      StringCaseTests state text .title (.ok (.scalar (.bool flag)) state)

end Silmaril.Languages.Starlark.Functions.Builtins
