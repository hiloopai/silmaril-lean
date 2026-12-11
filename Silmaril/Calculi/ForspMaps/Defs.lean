module

public import Silmaril.Calculi.Forsp.Machine
public import Silmaril.Calculi.Forsp.Spec

/-!
# Changing the alphabets and world of a Forsp machine

Maps act on the core list model. The functions are executable, including
on improper code and arbitrary intermediate configurations. The laws needed
to transport executions are separate propositions.
-/

@[expose] public section
namespace Silmaril.Calculi.Forsp

/-- Reindex symbols, literal data, primitive indices and explicit worlds independently. -/
structure Map (S D P W S' D' P' W' : Type) where
  sym : S → S'
  data : D → D'
  prim : P → P'
  world : W → W'

namespace Map

variable {S D P W S' D' P' W' S'' D'' P'' W'' : Type}

def id : Map S D P W S D P W :=
  ⟨_root_.id, _root_.id, _root_.id, _root_.id⟩

/-- Apply `f` first. -/
def comp (g : Map S' D' P' W' S'' D'' P'' W'') (f : Map S D P W S' D' P' W') :
    Map S D P W S'' D'' P'' W'' :=
  ⟨g.sym ∘ f.sym, g.data ∘ f.data, g.prim ∘ f.prim, g.world ∘ f.world⟩

variable (f : Map S D P W S' D' P' W')

mutual
  /-- Map the same tree in code and data positions. Preserve both kinds of allocation label. -/
  def obj : Obj S D P → Obj S' D' P'
    | .nil => .nil
    | .sym x => .sym (f.sym x)
    | .data d => .data (f.data d)
    | .prim p => .prim (f.prim p)
    | .pair a b i => .pair (obj a) (obj b) i
    | .closure body e i => .closure (obj body) (env e) i

  /-- Keep the entire ordered history, including shadowed bindings inside closures. -/
  def env : Env S D P → Env S' D' P'
    | [] => []
    | (x, v) :: tail => (f.sym x, obj v) :: env tail
end

def store (st : ListStore S D P W) : ListStore S' D' P' W' :=
  ⟨f.env st.env, st.stack.map f.obj, f.world st.world⟩

def fault : Fault S → Fault S'
  | .unbound x => .unbound (f.sym x)
  | .missingQuote => .missingQuote
  | .improperCode => .improperCode
  | .underflow => .underflow
  | .expectedSymbol => .expectedSymbol
  | .expectedPair => .expectedPair
  | .primitive message => .primitive message

def action : Action S D P → Action S' D' P'
  | .next => .next
  | .force v => .force (f.obj v)
  | .compute body => .compute (f.obj body)
  | .fail e => .fail (f.fault e)

def reply (a : Action S D P × ListStore S D P W) :
    Action S' D' P' × ListStore S' D' P' W' :=
  (f.action a.1, f.store a.2)

def control : Control S D P → Control S' D' P'
  | .code body => .code (f.obj body)
  | .force v rest => .force (f.obj v) (f.obj rest)

def frames (k : List (Obj S D P × Env S D P)) : List (Obj S' D' P' × Env S' D' P') :=
  k.map (Prod.map f.obj f.env)

def config (c : ListConfig S D P W) : ListConfig S' D' P' W' :=
  ⟨f.control c.ctrl, f.store c.store, f.frames c.kont⟩

def result : ListResult S D P W → ListResult S' D' P' W'
  | .more c => .more (f.config c)
  | .done st => .done (f.store st)
  | .error e st => .error (f.fault e) (f.store st)

/-- The instruction test and every lexical lookup must reflect symbol equality.
Thunk allocation must return the same label and the mapped successor world. -/
structure Respects (r : Rules S W) (t : Rules S' W') : Prop where
  injective : Function.Injective f.sym
  quote : f.sym r.quote = t.quote
  alloc (w : W) : t.alloc (f.world w) = ((r.alloc w).1, f.world (r.alloc w).2)

/-- Each allowed source reply is allowed after mapping. -/
def Preserves (a : PrimSpec S D P W) (b : PrimSpec S' D' P' W') : Prop :=
  ∀ p st u, a p st u → b (f.prim p) (f.store st) (f.reply u)

/-- Every target reply to a mapped request has an allowed source preimage.
This also rules out additional replies outside the image. -/
def Lifts (a : PrimSpec S D P W) (b : PrimSpec S' D' P' W') : Prop :=
  ∀ p st v, b (f.prim p) (f.store st) v → ∃ u, a p st u ∧ f.reply u = v

/-- One equation suffices for both directions on graphs of total handlers. -/
def Commutes (h : ListHandler S D P W) (j : ListHandler S' D' P' W') : Prop :=
  ∀ p st, j (f.prim p) (f.store st) = f.reply (h p st)

/-- The same external effects, with the returned action and store mapped. -/
def CommutesM {m : Type → Type _} [Functor m]
    (h : HandlerM m S D P (Env S D P) (Stack S D P) W)
    (j : HandlerM m S' D' P' (Env S' D' P') (Stack S' D' P') W') : Prop :=
  ∀ p st, j (f.prim p) (f.store st) = f.reply <$> h p st

/-- Embed a handler using a decoder. Agreement on mapped inputs requires
`g.comp f = Map.id`. Behavior on other inputs depends on the decoder. -/
def transport (g : Map S' D' P' W' S D P W) (h : ListHandler S D P W) :
    ListHandler S' D' P' W' :=
  fun p st => f.reply (h (g.prim p) (g.store st))

/-- Use `none` for the reserved symbol, leaving `some q` free as an ordinary name. -/
def tagQuote [DecidableEq S] (q : S) : Map S D P W (Option S) D P W :=
  ⟨fun x => if x = q then none else some x, _root_.id, _root_.id, _root_.id⟩

def untagQuote (q : S) : Map (Option S) D P W S D P W :=
  ⟨fun x => x.getD q, _root_.id, _root_.id, _root_.id⟩

end Map
end Silmaril.Calculi.Forsp
