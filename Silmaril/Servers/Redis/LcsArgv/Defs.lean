module

public import Silmaril.Servers.Redis.Data.Lcs.Defs
public import Silmaril.Servers.Redis.Data.Strings.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.LcsArgv

def token : Bytes := ListArgv.ascii "LCS"

inductive Error where
  | wrongArity
  | unsupportedOptions
  deriving DecidableEq, Repr

inductive OptionName where
  | len | idx | minMatchLen | withMatchLen
  deriving DecidableEq, Repr

/-- The handler reads these option words through C strings. The command name
and numeric operand use whole-token matching and conversion, respectively. -/
def optionName (word : Bytes) : Option OptionName :=
  let upper := foldName (word.takeWhile (· != 0))
  if upper = ListArgv.ascii "LEN" then some .len
  else if upper = ListArgv.ascii "IDX" then some .idx
  else if upper = ListArgv.ascii "MINMATCHLEN" then some .minMatchLen
  else if upper = ListArgv.ascii "WITHMATCHLEN" then some .withMatchLen
  else none

/-- Keep conversion failure in the decoded numeric domain. The sequential
handler checks this out-of-range value after reading both key types. -/
def minimum (bytes : Bytes) : Int :=
  (Data.Strings.parseInt64 bytes).toOption.getD (2 ^ 63)

abbrev Command := Data.Lcs.Command

/-- Orders of the IDX, WITHMATCHLEN and MINMATCHLEN productions. The operand
is opaque here, so rejected numeric operands can still yield a handler reply. -/
def IndexOptions (options : List (Option OptionName)) (withMatchLen : Bool) : Prop :=
  if withMatchLen then
    options = [some .idx, some .withMatchLen] ∨ options = [some .withMatchLen, some .idx]
  else options = [some .idx]

/-- Extract the sole MINMATCHLEN operand and retain the other option words in order. -/
def splitMinimum : List Bytes → Option (Bytes × List Bytes)
  | [] | [_] => none
  | word :: operand :: rest =>
    if optionName word = some .minMatchLen then some (operand, rest)
    else (splitMinimum (operand :: rest)).map fun (min, words) => (min, word :: words)

def indexWidth? : List (Option OptionName) → Option Bool
  | [some .idx] => some false
  | [some .idx, some .withMatchLen] | [some .withMatchLen, some .idx] => some true
  | _ => none

def decodeIndex (left right : Bytes) (options : List Bytes) : Except Error Command :=
  let minimumArg := splitMinimum options
  let words := (minimumArg.map Prod.snd).getD options
  match indexWidth? (words.map optionName) with
  | some withMatchLen => .ok (.idx left right (minimumArg.map (minimum ∘ Prod.fst)) withMatchLen)
  | none => .error .unsupportedOptions

/-- Six forms, with each IDX flag appearing once at most, in any order.
The numeric operand is consumed only after its MINMATCHLEN keyword. -/
def decodeOptions (left right : Bytes) : List Bytes → Except Error Command
  | [] => .ok (.base left right)
  | [word] => if optionName word = some .len then .ok (.len left right) else
      decodeIndex left right [word]
  | options => decodeIndex left right options

def decodeArgs : List Bytes → Except Error Command
  | left :: right :: options => decodeOptions left right options
  | _ => .error .wrongArity

def decode : List Bytes → Option (Except Error Command)
  | word :: args => if foldName word = token then some (decodeArgs args) else none
  | [] => none

inductive Options (left right : Bytes) : List Bytes → Command → Prop where
  | base : Options left right [] (.base left right)
  | len {word} : optionName word = some .len → Options left right [word] (.len left right)
  | idx {options withMatchLen} : IndexOptions (options.map optionName) withMatchLen →
      Options left right options (.idx left right none withMatchLen)
  | idxMin {options min words withMatchLen} : splitMinimum options = some (min, words) →
      IndexOptions (words.map optionName) withMatchLen →
      Options left right options (.idx left right (some (minimum min)) withMatchLen)

inductive Parses : List Bytes → Command → Prop where
  | command {word left right options request} : foldName word = token →
      Options left right options request → Parses (word :: left :: right :: options) request

end Silmaril.Servers.Redis.LcsArgv
