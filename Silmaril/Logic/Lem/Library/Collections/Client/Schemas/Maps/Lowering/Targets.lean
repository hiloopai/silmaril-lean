module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Vocabulary
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Coverage
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Witness

/-! # Checked declarations and the native maps in HOL4 and Isabelle/HOL -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
namespace Native
open Core Standard.VerifiedTargets.Emitted

theorem lower_covered (s : Instance) (isa : Bool) (r : Reading) (q : Quant) :
    Lem.ToHOL.refs (lower s isa r q) ⊆ (table s isa).instances :=
  Proofs.lower_covered isa s r q

theorem assertion_covered (c : Test) (isa : Bool) (r : Reading) :
    Lem.ToHOL.refs (assertion c isa r) ⊆ (table instanceNB isa).instances :=
  Proofs.assertion_covered isa c r

open HOL4.FromLem (Globals translateWith)
variable {O : HOL4.TypeOps} (L : HOL4.FromLem.Library O) (S : HOL4.Signature O)

def Aligned (K : HOL4.KernelModel O) : Prop :=
  ∀ r ∈ (table instanceNB false).instances, Globals.AgreesAt (globals L S) (model hol) (K.restrict S) Fin.elim0 r

/-- It suffices to check the eight external constants once at the
empty context. The implementation of the logic needs no alignment hypothesis. -/
theorem aligned_of_closed (ok : declared L S) (K : HOL4.KernelModel O)
    (std : @HOL4.FromLem.Standard _ hol4Types L K.families)
    (h : ∀ x ∈ (external false).map (ref instanceNB),
      (Instances.closedHOL4 (globals L S) (K.restrict S) std).agrees (model hol) x) : Aligned L S K :=
  Ground.initial _ _ K std _ (named L S ok)
    (fun _ hr => List.mem_append_right (primitive.map (ref instanceNB)) hr) (Proofs.logic L S _ std) h

/-- A single interpretation for all eight assertions and both readings.
The declarations are checked at their ground types. -/
theorem consistent (sep : L.Separated) (ok : declared L S) :
    ∃ K : HOL4.KernelModel O, @HOL4.FromLem.Standard _ hol4Types L K.families ∧ Aligned L S K :=
  Ground.realize _ _ sep (named L S ok) (Ground.injective L _ (by decide +kernel)) (Proofs.logic L S)

theorem available :
    ∃ (O : HOL4.TypeOps) (L : HOL4.FromLem.Library O) (S : HOL4.Signature O), L.Separated ∧ declared L S :=
  Proofs.available

variable {S} (K : HOL4.KernelModel O)

section
variable {s : Instance} {D : TypeModel} (B : Tables s D) (g : Globals L (F s) S 0)
    (std : @HOL4.FromLem.Standard _ D L K.families)

include std in
/-- At any represented type instance, including higher-order uses of
the derived term. Only the leaves used by this term need alignment. -/
theorem hol4_value {a} (u : Closed (F s) a)
    (ok : ∀ x ∈ Lem.ToHOL.refs u, Globals.AgreesAt g (model B) (K.restrict S) Fin.elim0 x) :
    HEq ((translateWith (Δ := []) g u (fun j => j.elim0)).closed (K.restrict S)) (eval B u) :=
  Proofs.hol4_value L K B g std u ok

variable {w : Elaboration.World} {i : Input w} {q : Quant} (f : Definition i q)
  (dk : Bool) (dv : Value D (dict s.val))

include std in
theorem hol4_lower (ok : ∀ x ∈ (table s false).instances, Globals.AgreesAt g (model B) (K.restrict S) Fin.elim0 x) :
    HEq ((translateWith (Δ := []) g (lower s false .corrected q) (fun j => j.elim0)).closed (K.restrict S))
      (ordinary B q f dk dv) :=
  (hol4_value L K B g std _ (fun x hx => ok x (lower_covered s false .corrected q hx))).trans
    (heq_of_eq (operator_eq B false q f dk dv))

universe v
open Lem.ToHOL in
theorem isa_lower (locals : List (Ty 0)) (hd : domains (lower s true .corrected q) ⊆ locals)
    {N : HOLLight.Model.{v} ((table s true).layout locals).sig}
    (rep : Representation ((table s true).binding locals) (model B) Fin.elim0 N)
    (ρ : HOLLight.TypeValuation.{v}) (ν : HOLLight.FreeEnv N ρ) :
    let e := (table s true).represents locals (lower s true .corrected q) hd (lower_covered s true .corrected q)
    let h := (table s true).emptyFits locals
    (e.checked h).denote N ρ ν .empty = rep.encode ρ (e.covers h.covers) (ordinary B q f dk dv) := by
  intro e h
  rw [rep.denote, show rep.pull ρ h ν .empty = (fun j => j.elim0) from funext fun j => j.elim0]
  exact congrArg (rep.encode ρ _) (operator_eq B true q f dk dv)

end

variable (c : Test) (r : Reading)

/-- Require declaration coverage so the total implementation's fallback
cannot stand in for an absent or mistyped constant. -/
def hol4Sentence (_ : declared L S) : HOL4.Sentence S :=
  translateWith (globals L S) (assertion c false r) (fun j => j.elim0)

theorem hol4_sat {T : HOL4.Signature O} (inc : S ≤ T) (ok : declared L S)
    (std : @HOL4.FromLem.Standard _ hol4Types L K.families) (leaves : Aligned L S K) :
    (HOL4.room T).Sat (.mk (K.restrict T)) ((hol4Sentence L c r ok).map inc) ↔ c.result r = true := by
  have e := hol4_value L K hol (globals L S) std _ (fun x hx => leaves x (assertion_covered c false r hx))
  exact ((Joint.hol4_map_iff inc K _).trans (HOL4.sat_lower K _)).trans
    (congrArg (· = true) ((eq_of_heq e).trans (assertion_value c hol_updates false r))).to_iff

open Lem.ToHOL
open CategoryTheory (homOfLE)
universe u
abbrev imports := table instanceNB true

variable (locals : List (Ty 0))

noncomputable def isaSentence (hd : domains (assertion c true r) ⊆ locals) :=
  imports.sentence locals (assertion c true r) hd (assertion_covered c true r)

/-- One common table and any extension whose reduct represents it. -/
theorem isa_sat (hd : domains (assertion c true r) ⊆ locals)
    {T : Institution.Metatheory.HolSig} (inc : (imports.layout locals).sign ≤ T)
    (Z : (Isabelle.HOL.inst.{u}.I.obj T).Mod)
    (rep : Representation (imports.binding locals) (model isa) Fin.elim0
      ((Isabelle.HOL.inst.{u}.I.map (homOfLE inc)).mod.obj Z).obj.as.object) :
    (Isabelle.HOL.inst.{u}.I.obj T).Sat Z ((isaSentence c r locals hd).map inc) ↔ c.result r = true :=
  ((Isabelle.HOL.inst.I.map (homOfLE inc)).sat Z _).trans
    ((imports.sentence_iff locals (model isa) _ rep _ _ _).trans
      (congrArg (· = true) (assertion_value c isa_updates true r)).to_iff)

theorem isa_canonical (hd : domains (assertion c true r) ⊆ locals) :
    (Isabelle.HOL.inst.{0}.I.obj (imports.layout locals).sign).Sat
      (Isabelle.HOL.model ((imports.binding locals).model (model isa) Fin.elim0)) (isaSentence c r locals hd) ↔
        c.result r = true :=
  (imports.sentence_iff locals (model isa) _ ((imports.binding locals).representation _ _) _ _ _).trans
    (congrArg (· = true) (assertion_value c isa_updates true r)).to_iff

variable {T : Institution.Metatheory.HolSig} (inc : (imports.layout locals).sign ≤ T)

noncomputable def isaModel : (Isabelle.HOL.inst.{0}.I.obj T).Mod :=
  Isabelle.HOL.model (Institution.Metatheory.HOL.Model.expand inc ((imports.binding locals).model (model isa) Fin.elim0))

theorem isa_expanded (hd : domains (assertion c true r) ⊆ locals) :
    (Isabelle.HOL.inst.{0}.I.obj T).Sat (isaModel locals inc) ((isaSentence c r locals hd).map inc) ↔
      c.result r = true := by
  have h := (Isabelle.HOL.inst.I.map (homOfLE inc)).sat (isaModel locals inc) (isaSentence c r locals hd)
  erw [isaModel, Joint.reduct_expand inc] at h
  exact h.trans (isa_canonical _ _ _ _)

end Native

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
