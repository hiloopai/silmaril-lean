module

public import Silmaril.Calculi.Forth.TypedInstitution.Open.Defs
import Silmaril.Proofs.Calculi.Forth.TypedInstitution.Open.Restriction

/-! A shape-indexed relational interpretation for recursive code. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.OpenSystem

open CategoryTheory
open Typed (Shape)

variable {T : Type} (d : OpenSystem T) {i j o : Shape T}

/-- No output of an ambient arrow from a legal input is lost by restriction. -/
theorem closed (a : Arrow .general d.sig i o) (x : d.ReplyAt i) (y : d.system.Reply)
    (h : (x.val, y) ∈ (d.ambient.map a.hom).rel) :
    Typed.Open.ReplyOK d.typing d.policy o y :=
  Proofs.Calculi.Forth.TypedInstitution.OpenSystem.closed d a x y h

theorem eval_id (i : Shape T) : d.eval (.skip i) = 𝟙 (d.obj i) :=
  Proofs.Calculi.Forth.TypedInstitution.OpenSystem.eval_id d i

theorem eval_seq (a : Arrow .general d.sig i j) (b : Arrow .general d.sig j o) :
    d.eval (a.seq b) = d.eval a ≫ d.eval b :=
  Proofs.Calculi.Forth.TypedInstitution.OpenSystem.eval_seq d a b

def semantics : Programs .general d.sig ⥤ RelCat where
  obj x := d.obj x.shape
  map := d.eval
  map_id x := d.eval_id x.shape
  map_comp := d.eval_seq

theorem eval_embed (a : Arrow .general d.sig i o) :
    d.eval a ≫ d.embed o = d.embed i ≫ d.ambient.map a.hom :=
  Proofs.Calculi.Forth.TypedInstitution.OpenSystem.naturality d a

/-- The graphs of the subtype inclusions commute with execution. -/
def inclusion : d.semantics ⟶ d.ambient where
  app x := d.embed x.shape
  naturality _ _ a := d.eval_embed a

/-- Observe the entire relation between typed replies, including on fault inputs. -/
def denotational (T : Type) : Observation .general (sig (T := T)) :=
  Observation.ofFunctor semantics (fun d i o => d.ReplyAt i × d.ReplyAt o) (fun _ _ _ f => f.rel)

variable {X : Signature T} (m : Model X (sig (T := T)))

def meaning (a : Arrow .general X i o) : m.target.obj i ⟶ m.target.obj o :=
  (m.semantics m.target.semantics).map a.hom

theorem meaning_seq (a : Arrow .general X i j) (b : Arrow .general X j o) :
    meaning m (a.seq b) = meaning m a ≫ meaning m b :=
  (m.semantics m.target.semantics).map_comp a.hom b.hom

theorem safe (a : Arrow .general X i o) {io : (raw T).Result m.target}
    (h : io ∈ m.behavior (operational T) a) :
    Typed.Open.ReplyOK m.target.typing m.target.policy o io.2 :=
  (a.map m.names).typed.elim fun p =>
    Typed.Open.exec_safe m.target.checked m.target.preserves (Typed.Open.start p h.1) h.2

theorem ok_iff (a : Arrow .general X i o) (s : m.target.system.Store)
    (hs : Typed.Open.StoreOK m.target.typing m.target.policy i s) (y : m.target.ReplyAt o) :
    (⟨.ok s, hs⟩, y) ∈ (meaning m a).rel ↔ (s, y.val) ∈ m.behavior (operational T) a :=
  (Institution.relational_ok _ _ _ (a.map m.names).code s y.val).trans (and_iff_right hs).symm

theorem error_iff (a : Arrow .general X i o) (e : Fault) (s : m.target.system.Store)
    (hs : m.target.policy.fault e s) (y : m.target.ReplyAt o) :
    (⟨.error e s, hs⟩, y) ∈ (meaning m a).rel ↔ Effects.Reply.error e s = y.val :=
  Institution.relational_error _ _ _ (a.map m.names).code e s y.val

end Silmaril.Calculi.Forth.TypedInstitution.OpenSystem
