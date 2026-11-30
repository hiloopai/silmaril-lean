module

@[expose] public section

namespace Silmaril.Servers.Redis

/-- A finite sequence of octets, including empty strings and non-UTF-8 data. -/
abbrev Bytes := List UInt8
abbrev Key := Bytes

inductive CommandName where
  | get | set | del | lpush | lpop
  deriving DecidableEq, Repr

/-- Plain SET and count-free LPOP. DEL and LPUSH take at least one key or element. -/
inductive Command where
  | get (key : Key)
  | set (key : Key) (value : Bytes)
  | del (key : Key) (more : List Key)
  | lpush (key : Key) (value : Bytes) (more : List Bytes)
  | lpop (key : Key)
  deriving DecidableEq, Repr

def Command.name : Command → CommandName
  | .get _ => .get
  | .set .. => .set
  | .del .. => .del
  | .lpush .. => .lpush
  | .lpop _ => .lpop

def CommandName.token : CommandName → Bytes
  | .get => "GET".toUTF8.data.toList
  | .set => "SET".toUTF8.data.toList
  | .del => "DEL".toUTF8.data.toList
  | .lpush => "LPUSH".toUTF8.data.toList
  | .lpop => "LPOP".toUTF8.data.toList

/-- ASCII case folding applies only to the command name. -/
def foldName (word : Bytes) : Bytes :=
  word.map fun byte => if 0x61 ≤ byte && byte ≤ 0x7a then byte - 0x20 else byte

namespace Syntax

/-- Byte-argument grammar, after the command name. Each AST constructor gives one production. -/
def arguments : Command → List Bytes
  | .get key => [key]
  | .set key value => [key, value]
  | .del key more => key :: more
  | .lpush key value more => key :: value :: more
  | .lpop key => [key]

/-- The argv grammar, including the case-insensitive first token. -/
def Parses (argv : List Bytes) (command : Command) : Prop :=
  ∃ word, foldName word = command.name.token ∧ argv = word :: arguments command

inductive Error where
  | missingCommand
  | unsupportedCommand
  | wrongArity (name : CommandName)
  deriving DecidableEq, Repr

/-- Identify a name after ASCII case folding. -/
def name? (word : Bytes) : Option CommandName :=
  ([.get, .set, .del, .lpush, .lpop] : List CommandName).find?
    (fun name => decide (word = name.token))

def command? : CommandName → List Bytes → Option Command
  | .get, [key] => some (.get key)
  | .set, [key, value] => some (.set key value)
  | .del, key :: more => some (.del key more)
  | .lpush, key :: value :: more => some (.lpush key value more)
  | .lpop, [key] => some (.lpop key)
  | _, _ => none

/-- Parse already framed byte arguments. -/
def parse : List Bytes → Except Error Command
  | [] => .error .missingCommand
  | word :: argv =>
    match name? (foldName word) with
    | none => .error .unsupportedCommand
    | some name =>
      match command? name argv with
      | none => .error (.wrongArity name)
      | some command => .ok command

end Syntax
end Silmaril.Servers.Redis

end
