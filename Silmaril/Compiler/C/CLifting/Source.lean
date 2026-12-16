module

public import Silmaril.Compiler.C.Sem.C2.Defs
meta import Silmaril.Compiler.Native.Frontend.Defs
meta import Silmaril.Cerberus.Ail.Quote.Defs

/-! Selected SQLite 3.54.1 declarations from the existing GCC preprocessing.
Elaboration runs the native Cerberus frontend. Proofs see its typed Ail output
as ordinary constructor terms. The frontend and span selection are trusted. -/

namespace Silmaril.Compiler.C.CLifting
open Cerberus Compile.C.Sem

/-- Half-open byte spans in the pinned translation unit. Keep the GCC line
markers and omit only the unsupported GNU attributes on the glibc prototype. -/
private meta def spans : String → List (Nat × Nat)
  | "version" => [(3240507, 3240563)]
  | "threadsafe" => [(3240568, 3240611)]
  | "keywordCount" => [(3223908, 3223956)]
  | "globalRecover" => [(3312649, 3312698)]
  | "noopInit" => [(273840, 273884)]
  | "noopEnd" => [(273884, 273927)]
  | "pthreadInit" => [(308204, 308251)]
  | "pthreadEnd" => [(308251, 308297)]
  | "length" => [(881, 913), (25545, 25585), (121893, 121919), (121974, 122000),
      (156359, 156488), (368700, 368770)]
  | "mutex" => [(2624, 2668), (84524, 84669), (84967, 85218), (86812, 86921),
      (294404, 294460), (294529, 294531), (308039, 308110), (311364, 311617)]
  | "size" => [(931, 969), (1018, 1054), (1398, 1510), (1529, 1583), (2821, 2861),
      (1652815, 1652925), (1653011, 1653079), (1653084, 1653302), (1658656, 1658824)]
  | _ => []

local syntax (name := sqliteAil) "sqliteAil%" str : term

open Lean Elab Term in
@[local term_elab sqliteAil] private meta def quoteAil : TermElab := fun stx _ => do
  let `(sqliteAil% $kind:str) := stx | throwUnsupportedSyntax
  let src ← `(include_str "../../../../corpus/sqlite/semantic-inputs/3.54.1/default/x86_64/O2/build-queries/translation-unit.i")
  let tu : String ← Meta.reduceEval (← elabTermEnsuringType src (mkConst ``String))
  let data := tu.toUTF8
  let mut text := ByteArray.empty
  for (start, stop) in spans kind.getString do
    unless start < stop && stop ≤ data.size do throwError "invalid SQLite span"
    text := text ++ data.extract start stop
  if text.isEmpty then throwError "missing SQLite declarations"
  match Native.Frontend.run text with
  | .ok parsed => return Lean.toExpr parsed.program
  | .error why => throwError "SQLite declarations rejected: {why}"

@[expose] public section

inductive Query where
  | version | threadsafe | keywordCount | globalRecover | noopInit | noopEnd | pthreadInit | pthreadEnd
  deriving DecidableEq, Repr

def Query.ail : Query → Ail.TypedProgram
  | .version => sqliteAil% "version"
  | .threadsafe => sqliteAil% "threadsafe"
  | .keywordCount => sqliteAil% "keywordCount"
  | .globalRecover => sqliteAil% "globalRecover"
  | .noopInit => sqliteAil% "noopInit"
  | .noopEnd => sqliteAil% "noopEnd"
  | .pthreadInit => sqliteAil% "pthreadInit"
  | .pthreadEnd => sqliteAil% "pthreadEnd"

def Query.bits : Query → BitVec 32
  | .version => 3054001
  | .threadsafe => 1
  | .keywordCount => 147
  | _ => 0

def Query.name : Query → String
  | .version => "sqlite3_libversion_number"
  | .threadsafe => "sqlite3_threadsafe"
  | .keywordCount => "sqlite3_keyword_count"
  | .globalRecover => "sqlite3_global_recover"
  | .noopInit => "noopMutexInit"
  | .noopEnd => "noopMutexEnd"
  | .pthreadInit => "pthreadMutexInit"
  | .pthreadEnd => "pthreadMutexEnd"

def lengthAil : Ail.TypedProgram := sqliteAil% "length"
def mutexAil : Ail.TypedProgram := sqliteAil% "mutex"
def sizeAil : Ail.TypedProgram := sqliteAil% "size"

def Query.prog (q : Query) := C2.prepare q.ail
def lengthProg := C2.prepare lengthAil
def mutexProg := C2.prepare mutexAil
def sizeProg := C2.prepare sizeAil

/-- The sole function definition in an extracted context. Names and
successful lookup at this symbol are checked in the certificates. -/
def entry (ail : Ail.TypedProgram) : Sym :=
  match ail.2.functionDefinitions with
  | [(g, _)] => g
  | _ => ⟨⟨[]⟩, 0, .id ""⟩

def Query.sym (q : Query) := entry q.ail
def lengthSym := entry lengthAil
def enterSym := entry mutexAil
def lockSym := (mutexAil.2.declarations.head?.map Prod.fst).getD enterSym
def sizeSym := entry sizeAil

end
end Silmaril.Compiler.C.CLifting
