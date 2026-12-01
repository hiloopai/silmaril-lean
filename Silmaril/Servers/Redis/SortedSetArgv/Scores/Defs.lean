module

public import Silmaril.Servers.Redis.Data.SortedSets.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.SortedSetArgv.Scores

open ListArgv (ascii)

inductive Name where
  | zscore | zmscore
  deriving DecidableEq, Repr

def Name.token : Name → Bytes
  | .zscore => ascii "ZSCORE"
  | .zmscore => ascii "ZMSCORE"

def name? (word : Bytes) : Option Name :=
  ([.zscore, .zmscore] : List Name).find? (fun name => word == name.token)

inductive Error where
  | wrongArity (name : Name)
  deriving DecidableEq, Repr

def decodeArgs (name : Name) (args : List Bytes) : Except Error Data.SortedSets.Command :=
  match name, args with
  | .zscore, [key, member] => .ok (.zscore key member)
  | .zmscore, key :: member :: more => .ok (.zmscore key member more)
  | _, _ => .error (.wrongArity name)

/-- Whole-token ASCII dispatch. Keys and all member occurrences are opaque bytes. -/
def decode : List Bytes → Option (Except Error Data.SortedSets.Command)
  | [] => none
  | word :: args => (name? (foldName word)).map (fun name => decodeArgs name args)

namespace Grammar

inductive Arguments : Name → List Bytes → Data.SortedSets.Command → Prop where
  | zscore {key member} : Arguments .zscore [key, member] (.zscore key member)
  | zmscore {key member more} : Arguments .zmscore (key :: member :: more) (.zmscore key member more)

end Grammar

inductive Parses : List Bytes → Data.SortedSets.Command → Prop where
  | command {word args name request} : foldName word = name.token →
      Grammar.Arguments name args request → Parses (word :: args) request

end Silmaril.Servers.Redis.SortedSetArgv.Scores
