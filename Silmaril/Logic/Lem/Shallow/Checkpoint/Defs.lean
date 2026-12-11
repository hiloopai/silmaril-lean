module

public import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Cut points for the common Lem linker

A continuation suspends evaluation between calls to the ordinary job compiler.
The schedule, scopes, hooks, fuel and code stay indexed by the original inputs.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Checkpoint
open Elaboration
variable {α β : Type 1}

/-- A suspended computation, with a possibly different result type at each cut. -/
inductive Steps (α : Type 1) : Type 2
| stop : Check α → Steps α
| more {β : Type 1} : Check β → (β → Steps α) → Steps α

def run : Steps α → Check α
| .stop r => r
| .more r k => r.bind fun b => run (k b)

/-- Retain every declaration, proof and frozen claim in its original position. -/
def joinCode {w v u : World} {ys} : {xs : List Job} → Code w xs v → Code v ys u → Code w (xs ++ ys) u
  | _, .done _, rest => rest
  | _, .install i h code, rest => .install i h (joinCode code rest)
  | _, .defn s c h g code, rest => .defn s c h g (joinCode code rest)
  | _, .claim t code, rest => .claim t (joinCode code rest)

abbrev Out (w : World) (js : List Job) := Σ v, Code w js v
def resume {w} (h : Hooks w.rules w.types) (f : Nat) {xs} (ys : List Job) (a : Out w xs) :
    Check (Out w (xs ++ ys)) := do
  let b ← compileWith f a.1 (h.forward a.2.extension) ys
  return ⟨b.1, joinCode a.2 b.2⟩

section
variable {w u v : World}

def unprefix {js} : Code w [] v → Code v js u → Code w js u
  | .done _, b => b

def rehead {js xs} {j : Job} (k : ∀ {a}, Code a xs v → Code a js u) :
    Code w (j :: xs) v → Code w (j :: js) u
  | .install i h c => .install i h (k c)
  | .defn t b h e c => .defn t b h e (k c)
  | .claim f c => .claim f (k c)

/-- Rebuild the original index one job at a time. A transport over
the entire list can force conversion of every full scope at the cut. -/
def paste {w : World} : (n : Nat) → (js : List Job) → Code w (js.take n) v → Code v (js.drop n) u → Code w js u
  | 0, _, a, b => unprefix a b
  | _+1, [], a, b => unprefix a b
  | n+1, _::js, a, b => rehead (fun c => paste n js c b) a

end

/-- Compile pieces in order, forwarding the original policy along each extension. -/
def jobs (size fuel : Nat) : Nat → (w : World) → Hooks w.rules w.types →
    (js : List Job) → (Out w js → Steps α) → Steps α
  | 0, w, h, js, k => .more (compileWith fuel w h js) k
  | n+1, w, h, js, k =>
    .more (compileWith fuel w h (js.take size)) fun a =>
      jobs size fuel n a.1 (h.forward a.2.extension) (js.drop size) fun b =>
        k ⟨b.1, paste size js a.2 b.2⟩

variable (size : Nat) (t : Surface.Target) (reg : Registry) (w : World) (h : Hooks w.rules w.types)

def file (f : Surface.File) (ready : Ready reg f)
    (k : (Σ v, TypedFile t reg w f v) → Steps α) : Steps α :=
  let direct := Steps.more (elaborateFileWith t reg w h f ready) k
  match named : moduleName f with
  | none => direct
  | some name =>
    match fresh : reg.lookup name with
    | some _ => direct
    | none =>
      let fuel := 4 * f.source.utf8ByteSize + 1
      let start := fileScope reg w f name
      match traceLayout h.plan t (origin f) fuel start f.decls with
      | .error err => .stop (.error err)
      | .ok ⟨⟨(s, js), l⟩, _, trace⟩ =>
        jobs size fuel ((js.length - 1) / size) w h js fun a =>
          match NameRestriction.inspect (nameRules reg f js) fuel h a.2 trace with
          | .error err => .stop (.error err)
          | .ok names => k ⟨a.1, name, named, fresh, ready, s, js, l, a.2, names.down⟩

def chain (size : Nat) (t : Surface.Target) (reg : Registry) (w : World) (h : Hooks w.rules w.types)
    (n : Nat) (fs : List Surface.File) (k : Build t reg w fs → Check α) : Steps α :=
  let direct := Steps.stop ((buildChain t reg w h n fs).bind k)
  match n, fs with
  | m+1, f :: rest =>
    match pick reg (f :: rest) with
    | none => direct
    | some p => file size t reg w h p.file p.ready fun ⟨v, a⟩ =>
      chain size t a.register v (h.forward a.code.extension) m p.rest fun b =>
        k ⟨p.file :: b.order, p.perm.trans (b.perm.cons _), b.exports, b.world, .cons a b.files⟩
  | _, _ => direct

variable (r : Rules) (D : Core.TypeModel) (hooks : Hooks (some r) D) (fs : List Surface.File)
def empty : DevelopmentWith r D [] := ⟨[], .refl [], [], World.start r D, .nil _ _⟩
def supported (r : Rules) := r.target matches .hol | .isabelle | .ocaml | .coq | .lem
/-- Stage only validated inputs. A zero size requests one batch per file. -/
def after {prev} (imports : DevelopmentWith r D prev) : Steps (DevelopmentWith r D (prev ++ fs)) :=
  let direct := Steps.stop (linkAfter hooks imports fs)
  if !r.validTypes then direct
  else if supported r then
    match validateAgainst imports.exports fs with
    | .error _ => direct
    | .ok _ =>
      let forwarded := Hooks.forward (w := World.start r D) hooks imports.files.extension
      chain size r.target imports.exports imports.world forwarded fs.length fs fun b =>
        if b.separated then .ok (imports.append b)
        else
          let clash := b.exports.unavailable.find? fun (k, _) => !b.world.vacant k
          reject default s!"unavailable signature has a runtime implementation: {repr (clash.map Prod.fst)}"
  else direct

def link : Steps (DevelopmentWith r D fs) :=
  after size r D hooks fs (empty r D)

def arg : Steps α → Type 1
  | .stop _ => α
  | .more (β := b) .. => b

def request : (s : Steps α) → Check (arg s)
  | .stop r => r
  | .more r _ => r

def next : (s : Steps α) → arg s → Steps α
  | .stop _, x => .stop (.ok x)
  | .more _ k, x => k x

/-- A proposed cache for the pending compiler call. -/
def offer : (s : Steps α) → Option (arg s)
  | .stop _ => none
  | .more r _ => r.toOption

end Silmaril.Logic.Lem.Shallow.Checkpoint
