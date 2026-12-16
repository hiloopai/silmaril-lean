module

public import Silmaril.Wasm.Wax.Full.Correspondence.Defs
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatRender
public import Silmaril.Wasm.Binary.Core.Canonical.Defs
public import Silmaril.Wasm.Binary.Core.Readback.Thms
public import Silmaril.Wasm.Binaryen.Behaviour

@[expose] public section

/-! # Obligations for WAX 0.3.0 and Core 3.0

These are types of evidence. There is no instance for the full language.
The grammar, guards, sizes, choice policy and WAX observations must be
defined by independent rules before an inhabitant counts as coverage.
-/

namespace Silmaril.Wasm.Wax.Full.Correspondence

/-- Full lexical and syntactic judgments include byte spans, EOF, precedence
and parser semantic actions. Specialization can leave residual guards. -/
structure Grammar where
  tokens : String → Array LToken → Prop
  fields : Array LToken → Source → Prop
  specializes : Options → Source → Source → Prop

def Grammar.raw (g : Grammar) (s : String) (a : Source) : Prop :=
  ∃ ts, g.tokens s ts ∧ g.fields ts a

def Grammar.source (g : Grammar) (o : Options) (s : String) (a : Source) : Prop :=
  ∃ raw, g.raw s raw ∧ g.specializes o raw a

structure Front (g : Grammar) : Prop where
  lexical : ∀ b ts, lex b = .ok ts ↔ ∃ s : String, b = s.toUTF8 ∧ g.tokens s ts
  parser : ∀ {s ts}, g.tokens s ts → ∀ a, parseTokens ts = .ok a ↔ g.fields ts a
  string : ∀ s a, parseString s = .ok a ↔ g.raw s a
  utf8 : ∀ b a, parseBytes b = .ok a ↔ ∃ s : String, b = s.toUTF8 ∧ g.raw s a
  specialized : ∀ o b a, frontEnd o b = .ok a ↔ ∃ s : String, b = s.toUTF8 ∧ g.source o s a

/-- Arguments are already specialized. The envelope includes ill-typed inputs.
`eligible` imposes source-side Core profile and index restrictions.
`chooses` resolves static alternatives only. -/
structure Rules where
  formed : Source → Prop
  closed : Source → Prop
  eligible : Options → Source → Prop
  typed : Options → Source → Prop
  guards : Options → Source → Prop
  derives : Options → Source → Wasm.Module → Prop
  chooses : Options → Source → Wasm.Module → Prop
  same : Options → Source → Source → Prop

def Rules.envelope (r : Rules) (o : Options) (a : Source) : Prop :=
  r.formed a ∧ r.closed a ∧ r.eligible o a

def Rules.profile (r : Rules) (o : Options) : Profile where
  scope := r.envelope o
  admitted a := r.envelope o a ∧ r.typed o a ∧ r.guards o a
  emit a c := r.envelope o a ∧ r.derives o a c ∧ r.chooses o a c
  same := r.same o

/-- Review each fragment inclusion. Completeness for the fragment does
not imply completeness for the larger profile. -/
structure Included (small big : Profile) : Prop where
  admitted : ∀ {a}, small.admitted a → big.admitted a
  emit : ∀ {a c}, small.emit a c → big.emit a c
  same : ∀ {a b}, small.admitted a → small.admitted b → (small.same a b ↔ big.same a b)

open Execution.Core in
/-- A source semantics implemented by independent execution rules, with
the same host, store correspondence and observation vocabulary as Core. -/
abbrev SourceObs := {H : Type} → Numerics.Profile → HostSemantics H → Store H →
  List ExternAddr → Source → List Binaryen.Call → Set (List (Behaviour Val))

open Execution.Core in
def Meaning (p : Profile) (obs : SourceObs) : Prop :=
  ∀ {a c}, p.emit a c → ∀ {H : Type} P (host : HostSemantics H) s imports calls,
    obs P host s imports a calls = Binaryen.moduleObs P host s imports c calls

/-- Text representatives of decoder results. Reparse under the same
options, retaining exact Core even if the AST's spelling changes. -/
def Printable (g : Grammar) (o : Options) (p : Profile) (read : Decoder) : Prop :=
  ∀ {c d}, read c = some d → ∃ s raw a,
    Render.render d = .ok s ∧ g.raw s raw ∧ parseString s = .ok raw ∧
    parseBytes s.toUTF8 = .ok raw ∧ g.specializes o raw a ∧
    frontEnd o s.toUTF8 = .ok a ∧ p.admitted a ∧ p.same d a ∧ Projects o a c

/-- Reverse WAT entry in this contract, using the production text reader. -/
def fromWat (read : Decoder) (s : String) : Option Source :=
  (CoreWat.textCore s).bind read

def printCore (c : Wasm.Module) : Option String :=
  (Binaryen.Toolkit.Wat.moduleSyntax? c).bind Binaryen.Toolkit.renderWatDocument?

/-- Plain production WAT and canonical Core WAT have different printers.
The policy selects a reading of the independent Core text grammar. -/
structure WatLaws (g : Grammar) (o : Options) (p : Profile)
    (selected : String → Wasm.Module → Prop) (aligned : Source → Prop)
    (renamed : Wasm.Module → Wasm.Module → Prop) : Prop where
  read : ∀ s c, CoreWat.textCore s = some c ↔ Wasm.Wat.Encodes s c ∧ selected s c
  covers : ∀ {s c}, Wasm.Wat.Encodes s c → ∃ d, Wasm.Wat.Encodes s d ∧ selected s d
  print : ∀ {c}, p.image c → ∃ t, printCore c = some t ∧
    Wasm.Wat.Encodes t c ∧ Wasm.Wat.EncodesBytes t.toUTF8.data.toList c ∧ CoreWat.textCore t = some c
  plain : ∀ {s a c}, g.source o s a → p.emit a c → ∃ t d,
    Pipeline.compileWat o .plain s.toUTF8 = .ok t ∧ Wasm.Wat.Encodes t d ∧
    CoreWat.textCore t = some d ∧ Wasm.Validation.ModuleValid d ∧
    renamed c d ∧ (aligned a → c = d)
  observable : ∀ {c d}, renamed c d → ∀ {H : Type} P (host : Execution.Core.HostSemantics H)
    s imports calls, Binaryen.moduleObs P host s imports c calls = Binaryen.moduleObs P host s imports d calls

/-- Sizes must count vector, name, body, section and custom payload lengths
before encoding. Core grammar and the executable reader limit are separate. -/
structure WireRules where
  waxFits : Source → Prop
  canonicalFits : Wasm.Module → Prop
  customs : Source → Target.Output → ByteArray → Prop

structure BinaryLaws (g : Grammar) (o : Options) (p : Profile) (w : WireRules) : Prop where
  write : ∀ {a c}, p.emit a c → w.waxFits a → ∃ out b,
    Pipeline.toOutput o a = .ok out ∧ Binary.outputBytes out = .ok b ∧
    w.customs a out b ∧ Wasm.Binary.Core.Encodes b.data.toList c ∧
    (∀ s, g.source o s a → Pipeline.compile o s.toUTF8 = .ok b)
  canonical : ∀ {c}, p.image c → w.canonicalFits c → ∃ bs,
    Binaryen.Exe.encodeModule? c = .ok bs ∧ Wasm.Binary.Core.Encodes bs c ∧
    (Wasm.Binary.Core.WithinLocalsLimit c → ∀ b : ByteArray,
      Wasm.Binary.Core.Encodes b.data.toList c → Wasm.Binary.Core.canonical? b = some bs)

/-- Separate lossless target tier on a structurally specified metadata
profile. The decoder must preserve layout, names, hints and encoding choices. -/
def Lossless (o : Options) (admit : Target.Output → Prop)
    (restore : Target.Output → Option Source) : Prop :=
  ∀ out, admit out → ∃ a, restore out = some a ∧ Pipeline.toOutput o a = .ok out

/-- Residual conditionals belong to extended WAT. The relation must
specify owner runs, checks of configurations and resource limits. -/
structure Residual (g : Grammar) (r : Rules) (o : Options)
    (extended : Source → String → Prop) : Prop where
  refuse : ∀ {s a}, g.source o s a → ¬ r.closed a →
    (Pipeline.compile o s.toUTF8).toOption = none ∧
    (Pipeline.compileWat o .plain s.toUTF8).toOption = none
  wax : ∀ {s a}, g.source o s a → ¬ r.closed a → ∀ t,
    Pipeline.compileWat o .wax s.toUTF8 = .ok t ↔ extended a t

/-- One fixed option policy. The first full Core goal is at default
features. Extended proposals need a different target and semantics. -/
structure FullCoreGoal (g : Grammar) (r : Rules) (o : Options) (obs : SourceObs)
    (w : WireRules) (selected : String → Wasm.Module → Prop) (aligned : Source → Prop)
    (renamed : Wasm.Module → Wasm.Module → Prop) : Prop where
  front : Front g
  formed : ∀ {s a}, g.source o s a → r.formed a
  forward : Forward o (r.profile o)
  kernelExact : KernelExact o (r.profile o)
  meaning : Meaning (r.profile o) obs
  reverse : Reverse (r.profile o) production
  printable : Printable g o (r.profile o) production
  wat : WatLaws g o (r.profile o) selected aligned renamed
  binary : BinaryLaws g o (r.profile o) w

end Silmaril.Wasm.Wax.Full.Correspondence
