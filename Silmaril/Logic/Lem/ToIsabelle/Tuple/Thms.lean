module

public import Silmaril.Logic.Lem.ToIsabelle.Tuple.Claims
public import Silmaril.Logic.Lem.ToIsabelle.Tuple.Coordinates
public import Silmaril.Logic.Lem.ToIsabelle.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Thms

/-! # Interpreting checked tuple expressions in the Isabelle/HOL room -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Tuple

open Core Standard.VerifiedTargets

universe u
variable {ss : Elaboration.Sources} {p : Standard.Linked .isabelle ss}
  {J : Imports p.development.world} {x : Law}

/-- Each assignment may use a different model of the fragment, with
bijections only at the types covered by the native matrix. -/
theorem Match.represented_iff (m : Match p J x)
    (N : TyEnv x.native.params → ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (frame x.native.body).sig).Mod)
    (R : ∀ δ, Lem.ToHOL.Representation (frame x.native.body).binding
      (operations p.development.world.types) δ (N δ).obj.as.object) :
    (∀ δ, Isabelle.Pure.Valid (N δ).obj.as (fits x.native.body).sentence) ↔ m.val.Holds :=
  (forall_congr' fun δ => represented_valid x.native _ δ (N δ) (R δ)).trans
    ((satisfaction _ _).symm.trans m.iff)

variable {w : Elaboration.World}

/-- Use the shared readback table. Repeated or mismatched instances
are rejected by its ordinary exact-name and exact-type check. -/
def table (rs : List (Ref fragment 0)) : Emitted.ImportsTable fragment :=
  ⟨fun r => Op.name r.sym, rs⟩

variable {n : Nat} {l : Lem.ToHOL.Layout n} {δ : TyEnv n}
  {b : Lem.ToHOL.Binding fragment l} {N : HOLLight.Model.{u} l.sig} (f : Hom fragment w.frag)

/-- Reuse a model of the native operations. Only symbols used by this
binding require contracts. No agreement on a whole sentence is assumed. -/
def represent (R : Lem.ToHOL.Representation b (operations w.types) δ N)
    (uses : ∀ r ∈ b.refs, Op.Agrees w r.sym (f _ r.sym)) :
    letI := w.types
    Lem.ToHOL.Representation b (w.runtime.reduct f) δ N :=
  ⟨R.encode, R.bool, R.app, fun ρ _ r h =>
    ((uses r (List.mem_of_getElem? h)).instance_eq r.args δ).symm ▸ R.slot ρ h⟩

variable {r : Elaboration.Rules} {T fs} {build : Elaboration.DevelopmentWith r T fs}
  {link : Hom fragment build.world.frag}

/-- Equality for a decoded definition or claim, after erasing just the
import identities. This uses the checked history, not evaluation of
the native or source claim by the checker. -/
theorem value_eq {a retain rs xs} {v : Emitted.Subject build a}
    (cert : Emitted.Checked v retain (table rs) link xs) :
    letI := build.world.types
    cert.term.value (build.world.runtime.reduct link) Fin.elim0 = v.term.value build.world.runtime Fin.elim0 := by
  let _ := build.world.types
  rw [Term.value, ← Term.eval_map, cert.source]
  exact unfold_eval _ (Development.adaptedModel build).property _ _ _ _

/-- A decoded, compiled RHS has the native value of the linked
declaration. The conversion also acts on function inputs. -/
theorem Imports.native_value (I : Imports build.world) {a retain rs xs} {v : Emitted.Subject build a}
    (c : Emitted.Checked v retain (table rs) I.link xs) :
    value (native build.world.types) c.term Fin.elim0 =
      nativeEquiv build.world.types Fin.elim0 a (@Term.value _ build.world.types _ _ build.world.runtime v.term Fin.elim0) := by
  have h := value_eq c
  rw [I.reduct] at h
  exact (ToIsabelle.value_eq _ _ _).trans (congrArg _ h)

/-- An elaborated native claim in the shared validator. The independent
interpretation contains just six operations, never a source assertion. -/
theorem claim_iff {k retain rs xs} {q : Shallow.NamedClaim build k}
    (cert : Emitted.Checked (.claim q) retain (table rs) link xs)
    (uses : ∀ i ∈ Lem.ToHOL.refs cert.term, Op.Agrees build.world i.sym (link _ i.sym))
    (Q : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (frame cert.term).sig).Mod)
    (R : Lem.ToHOL.Representation (frame cert.term).binding (operations build.world.types) Fin.elim0 Q.obj.as.object) :
    Isabelle.Pure.Valid Q.obj.as (fits cert.term).sentence ↔ q.Holds :=
  (represented_valid cert.term.close _ Fin.elim0 Q (represent link R uses)).trans
    ⟨fun h => (value_eq cert).symm.trans (h _),
      fun h ys => (show (fun i => i.elim0) = ys from funext fun i => i.elim0) ▸ (value_eq cert).trans h⟩

end Silmaril.Logic.Lem.ToIsabelle.Tuple
