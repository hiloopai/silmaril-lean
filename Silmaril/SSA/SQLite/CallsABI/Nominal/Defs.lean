module

public import Silmaril.SSA.SQLite.CallsABI.Defs

/-! # Per-body nominal types above the scalar ABI

Pointer tags are exact names, including opaque pointee names. Erasure
forgets the tag only after checking the source declaration. A tag supplies
no memory permissions, layout, provenance or proof of a valid cast.
-/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.Nominal

inductive Ty where
  | i8 | i16 | i32 | i64
  | f32 | f64
  | ptr (pointee : String)
  | fnptr (prototype : String)
  deriving DecidableEq, Repr

/-- Storage bits only. This function alone is never an ABI admission test. -/
def Ty.erase : Ty → CallsABI.Ty
  | .i8 => .i8 | .i16 => .i16 | .i32 => .i32 | .i64 => .i64
  | .f32 => .i32 | .f64 => .i64
  | .ptr _ | .fnptr _ => .ptr

def Ty.valid : Ty → Bool
  | .ptr name | .fnptr name => !name.isEmpty
  | _ => true

/-- Float locals do not use the integer calling convention. -/
def Ty.toABI? : Ty → Option CallsABI.Ty
  | .f32 | .f64 => none
  | t => some t.erase

/-- Enumerate all permitted base sorts, including intermediate ones. -/
abbrev TypeEnv := List Ty

structure Sig where
  params : List Ty
  result : Option Ty
  deriving DecidableEq, Repr

def Sig.erase (s : Sig) : CallsABI.Sig :=
  ⟨s.params.map Ty.erase, s.result.map Ty.erase⟩

def Sig.WF (s : Sig) (types : TypeEnv) : Prop :=
  ∀ t ∈ s.params ++ s.result.toList, t ∈ types ∧ t.toABI? = some t.erase
  deriving Decidable

structure Decl where
  target : Target
  abi : ABI
  sig : Sig
  deriving DecidableEq, Repr

def Decl.erase (d : Decl) : CallsABI.Decl := ⟨d.target, d.abi, d.sig.erase⟩

structure Body where
  types : TypeEnv
  self : Decl
  calls : List Decl
  deriving DecidableEq, Repr

def Body.eraseEnv (b : Body) : CallsABI.Env := b.calls.map Decl.erase

/-- Require unique call targets even when two nominal prototypes erase
to identical bits. Recursive calls must use the body's own prototype. -/
def Body.WF (b : Body) : Prop :=
  b.types.Nodup ∧ b.types.all Ty.valid = true ∧
  b.self.erase.supported = true ∧ b.self.sig.WF b.types ∧
  ∀ d ∈ b.calls, d.sig.WF b.types ∧
    (d.target = b.self.target → d = b.self) ∧ CallsABI.Admits b.eraseEnv d.erase
  deriving Decidable

abbrev Body.Sort (b : Body) := { t : Ty // t ∈ b.types }

def Admits (b : Body) (d : Decl) : Prop := b.WF ∧ d ∈ b.calls
  deriving Decidable

structure Site (b : Body) where
  decl : Decl
  allowed : Admits b decl

def check? (b : Body) (d : Decl) : Option (Site b) :=
  if h : Admits b d then some ⟨d, h⟩ else none

def Site.erase {b : Body} (site : Site b) : CallsABI.Site b.eraseEnv :=
  ⟨site.decl.erase, (site.allowed.1.2.2.2.2 _ site.allowed.2).2.2⟩

/-- A nominal value retains its sort before ABI erasure. -/
structure Val (t : Ty) where
  bits : t.erase.Val

def Vals : List Ty → Type
  | [] => Unit
  | t :: ts => Val t × Vals ts

def Result : Option Ty → Type
  | none => Unit
  | some t => Val t

abbrev Sig.Args (s : Sig) := Vals s.params
abbrev Sig.Ret (s : Sig) := Result s.result

def eraseArgs : (ts : List Ty) → Vals ts → CallsABI.Vals (ts.map Ty.erase)
  | [], _ => ()
  | _ :: ts, (v, vs) => (v.bits, eraseArgs ts vs)

def eraseRet : (o : Option Ty) → Result o → CallsABI.Result (o.map Ty.erase)
  | none, _ => ()
  | some _, v => v.bits

/-- The same world and trace are observed on both sides of the typed boundary. -/
def Site.call {b : Body} {W E : Type} (site : Site b) (m : CallsABI.Model W E)
    (a : site.decl.sig.Args) : Rel W E site.decl.sig.Ret :=
  fun w tr r w' => site.erase.call m (eraseArgs site.decl.sig.params a) w tr
    (eraseRet site.decl.sig.result r) w'

end Silmaril.SSA.SQLite.CallsABI.Nominal
