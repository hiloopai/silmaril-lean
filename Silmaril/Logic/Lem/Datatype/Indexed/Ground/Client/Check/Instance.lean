module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Thms

/-! # One closed instantiation of a saved rank-one definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
open Core Elaboration Directives.Linker

/-- Keep the entire original scheme and argument list, including phantom parameters. -/
structure SavedInstance (w : World) (k : Key) (args : List (Ty 0)) where
  saved : SavedBody w.runtime w.lookup k
  stored : w.bodyAt k = some saved
  arity : saved.scheme.arity = args.length

variable {w v : World} {k : Key} {args : List (Ty 0)} {a : Ty 0}

namespace SavedInstance

def load? (w : World) (k : Key) (args : List (Ty 0)) : Option (SavedInstance w k args) :=
  match h : w.bodyAt k with
  | some s => if e : s.scheme.arity = args.length then some ⟨s, h, e⟩ else none
  | none => none

variable (s : SavedInstance w k args)

def ref : Ref w.frag 0 := ⟨s.saved.scheme, s.saved.sym, fun i => args.get (i.cast s.arity)⟩

def body : Elaboration.Body w.frag ⟨0, s.ref.type⟩ := insertBody s.ref s.saved.term

def asType (h : s.ref.type = a) : Elaboration.Body w.frag ⟨0, a⟩ := h ▸ s.body

theorem erase_asType (h : s.ref.type = a) : (s.asType h).erase = s.body.erase := by cases h; rfl

/-- This is the equation needed to rebind the instance in a later client. -/
theorem eval_body :
    letI := w.types
    s.body.value w.runtime Fin.elim0 = s.ref.eval w.runtime Fin.elim0 :=
  @eval_insertBody _ w.types _ _ _ w.runtime s.ref s.saved.term (funext fun δ => (s.saved.agrees δ).symm) _ _

theorem call {d} (h : s.ref.type = a) {Γ : Ctx 0 d} (ρ : @Env _ _ w.types Fin.elim0 Γ) :
    run w.runtime (s.ref.term h) ρ = run w.runtime (s.asType h) (fun i => i.elim0) := by
  cases h; exact s.eval_body.symm

end SavedInstance

variable {n : Nat} (ids : Names w.types v.types n) (go : Translator (w := w) (v := v) ids)

structure InstanceCertificate (k : Key) (args : List (Ty 0)) (b : Shape n) where
  src : SavedInstance w k args
  fits : src.ref.type = (b.types ids.maps).src
  dst : Saved v k (b.types ids.maps).dst
  generated : GeneratedBy ids go b src.body.erase dst.body.erase

/-- Submit the instantiated source alone to the translator and require
the destination at the same key to be monomorphic with exactly that body. -/
def checkInstance? (k : Key) (args : List (Ty 0)) (b : Shape n) : Option (InstanceCertificate ids go k args b) := do
  let s ← SavedInstance.load? w k args
  let ⟨y, t⟩ ← load? v k
  if h : s.ref.type = b.type ids.src ∧ y = b.type ids.dst then
    let e ← checkTermsWith? ids go b s.body.erase t.body.erase
    return ⟨s, h.1.trans (ids.left b), h.2.trans (ids.right b) ▸ t, by rw [Saved.erase_move]; exact e.down⟩
  else none

namespace InstanceCertificate
variable {ids go} {b : Shape n} (c : InstanceCertificate ids go k args b)

noncomputable def program : Program w.runtime v.runtime .empty (b.types ids.maps) :=
  Elaborates.program (s := c.src.asType c.fits) (t := c.dst.body) (by
    erw [c.src.erase_asType c.fits]; exact c.generated.elaborates)

theorem symbols {d} {Γ : Ctx 0 d} (ρ : @Env _ _ w.types Fin.elim0 Γ) :
    (b.types ids.maps).back (v.runtime _ c.dst.sym Fin.elim0) = run w.runtime (c.src.ref.term c.fits) ρ := by
  rw [c.dst.agrees, SavedInstance.call]
  exact (c.program.commutes (fun i => i.elim0)).trans
    (congrArg (run w.runtime (c.src.asType c.fits)) (funext fun i => i.elim0))

/-- Subsequent clients may use this exact instance of the published
scheme. No other type assignment inherits its equation. -/
def binding : Binding w v ids where
  shape := b
  src := c.src.ref
  dst := c.dst.published
  valid := fun Γ => by
    rw [Saved.published_eq]
    refine ⟨⟨c.src.ref.term c.fits, c.dst.ref.term (Ty.subst_id _), ?_⟩, Ref.erase_term .., Ref.erase_term ..⟩
    intro ρ; rw [Saved.call]; exact c.symbols (Γ.env ρ)

end InstanceCertificate
end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
