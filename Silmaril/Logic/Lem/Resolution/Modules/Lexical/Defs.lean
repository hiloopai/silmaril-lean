module

public import Silmaril.Logic.Lem.Elaboration.Layout.Trace
public import Silmaril.Logic.Lem.Resolution.Modules.Defs

/-! # Lexical meaning of a Lem declaration block -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

mutual

/-- Keep module identities and all value spellings, including shadowed
entries. Erase type, constructor, field and other symbol metadata recursively. -/
def Namespace.lexical : Namespace → Namespace
  | .table k vs ms _ => .mk k vs (Namespace.lexicalModules ms)
termination_by structural ns => ns

def Namespace.lexicalModules : List (String × Namespace) → List (String × Namespace)
  | [] => []
  | (x, m) :: ms => (x, m.lexical) :: Namespace.lexicalModules ms
termination_by structural ms => ms

end

namespace Lexical

abbrev Bindings := List (String × Key)

/-- Lexical contributions of non-module declarations, in lookup order.
A relation can describe an incomplete or ambiguous publication policy. -/
abbrev Policy := Key → Surface.DeclNode → Bindings → Prop

def spellings (path : Key) (x : String) (ascii : Option String) : Bindings :=
  (x :: ascii.toList).map fun y => (y, path ++ [x])

/-- Read the spelling effect of a publication on an empty scope. In
particular, a pending specification takes precedence over the other entries. -/
def published (path : Key) (d : Surface.DeclNode) (p : Publication) : Bindings :=
  (({path, visible := .mk [] [] []} : Scope).install p d).exports.values

/-- The built-in active bindings require no expression or type derivation. -/
inductive Ordinary (path : Key) : Surface.DeclNode → Bindings → Prop where
  | spec {x ascii ty} : Ordinary path (.spec x ascii ty) (spellings path x.val ascii)
  | value {ts b x e} : bindingRhs b = some (x, e) →
      Ordinary path (.value (.plain ts b)) [(x.val, path ++ [x.val])]

/-- A sufficient local policy for projecting any layout. Installations
come from the actual jobs. Inactive alternatives can depend on preceding
promises and ASCII aliases. A trace limits reservations to recorded sites. -/
inductive Offered (t : Surface.Target) (jobs : List Job) (sites : Option Alternatives) : Policy where
  | ordinary {path d vs} : active t d = true → Ordinary path d vs → Offered t jobs sites path d vs
  | install {s span d p} : Job.install s ⟨span, d⟩ p ∈ jobs →
      Offered t jobs sites s.path d (published s.path d p)
  | inactive {s span d xs} : active t d = false → reservations s d = some xs →
      (∀ as ∈ sites, (s, ⟨span, d⟩) ∈ as) →
      Offered t jobs sites s.path d (xs.reverse.map fun x => (x, s.key x))

def submodule (path : Key) (x : String) (bs : List Namespace) : Namespace :=
  .mk [] [] [(x, bs.foldl Namespace.overlay (.mk (path ++ [x]) [] []))]

/-- Source modules resolve in the incoming namespace. The result lists
public overlays in source order and resolved requests in linker order.
An open is used for the rest of the block but contributes no public overlay.
The child's own requests stay inside the child. -/
inductive Block (C : Policy) : Key → Namespace → List Surface.Decl → List Namespace → List Key → Prop where
  | done {path ns} : Block C path ns [] [] []
  | binding {path ns d ds vs es rs} : adaptable d.val = true → C path d.val vs →
      Block C path (ns.overlay (.mk [] vs [])) ds es rs →
      Block C path ns (d :: ds) (.mk [] vs [] :: es) rs
  | claim {path ns span k ts x e ds es rs} : Block C path ns ds es rs →
      Block C path ns (⟨span, .claim k ts x e⟩ :: ds) es rs
  | modules {path ns span a ps ms ds es rs} : ModuleGroup ns ps ms →
      Block C path (if a matches .importOnly then ns else ms.foldl Namespace.overlay ns) ds es rs →
      Block C path ns (⟨span, .modules a ps⟩ :: ds)
        ((if a matches .includeOnly | .includeImport then ms else []) ++ es)
        (rs ++ (if a matches .openOnly | .includeOnly then [] else ms.map Namespace.identity))
  | alias {path ns span x p m ds es rs} : ns.ContainsModule (components p) m →
      Block C path (ns.overlay (.mk [] [] [(x.val, m)])) ds es rs →
      Block C path ns (⟨span, .moduleAlias x p⟩ :: ds) (.mk [] [] [(x.val, m)] :: es) rs
  | nest {path ns span x body bs br ds es rs} :
      Block C (path ++ [x.val]) ns body bs br →
      Block C path (ns.overlay (submodule path x.val bs)) ds es rs →
      Block C path ns (⟨span, .moduleDef x body⟩ :: ds) (submodule path x.val bs :: es) rs

/-- Relate the independent block to the exports and requests of a scope. -/
def Projects (C : Policy) (s : Scope) (ds : List Surface.Decl) (u : Scope) : Prop :=
  ∃ es rs, Block C s.path s.visible.lexical ds es rs ∧
    u.exports.lexical = es.foldl Namespace.overlay s.exports.lexical ∧ u.requests = rs ++ s.requests

/-- Only the roots of source module actions and aliases can supply
inherited modules. Qualified expression references are outside this judgment. -/
def operands : Surface.DeclNode → List Surface.Path
  | .modules _ ps => ps
  | .moduleAlias _ p => [p]
  | _ => []

def ImportsAgree (path : Key) (ds : List Surface.Decl) (a b : Namespace) : Prop :=
  ∀ {k d}, Occurs d path ds k → ∀ p ∈ operands d, a.modules.lookup p.root.val = b.modules.lookup p.root.val

/-- Compare the two policies only at original lexical occurrences. -/
def Agree (path : Key) (ds : List Surface.Decl) (C D : Policy) : Prop :=
  ∀ {k d vs ws}, Occurs d path ds k → adaptable d = true → C k d vs → D k d ws → vs = ws

/-- Every possible leaf contribution has the ordinary source spelling.
Adapter installations with that spelling are permitted. -/
def OrdinaryAt (path : Key) (ds : List Surface.Decl) (C : Policy) : Prop :=
  ∀ {k d vs}, Occurs d path ds k → adaptable d = true → C k d vs → Ordinary k d vs

/-- A spelling with no include or local publication in this block.
Nested definitions may still expose it under a different, qualified path. -/
def Private (C : Policy) (path : Key) (ds : List Surface.Decl) (x : String) : Prop :=
  ∀ d ∈ ds, includesModules d.val = false ∧ ∀ vs, C path d.val vs → vs.lookup x = none

/-- Overestimate the names built-in rules may add in this block. An
inactive alternative may suppress a name already promised as an alias. -/
def localNames (d : Surface.DeclNode) : List String :=
  match d with
  | .spec n ascii _ => n.val :: ascii.toList
  | .value (.plain _ b) =>
    (inactiveBindings d).getD [] ++ Pattern.Expression.namesWith (fun _ => true) (headPattern b)
  | _ => (inactiveBindings d).getD []

/-- Sufficient finite check for one private spelling. An include in
this block requires inspecting the resolved exports instead. -/
def checkPrivate (path : Key) (ds : List Surface.Decl) (jobs : List Job) (x : String) : Bool :=
  ds.all (fun d => !includesModules d.val && !(localNames d.val).contains x) &&
  jobs.all fun
    | .install s d p => s.path != path || ((published path d.val p).lookup x).isNone
    | .definition .. | .claim .. => true

end Lexical
end Silmaril.Logic.Lem.Elaboration
