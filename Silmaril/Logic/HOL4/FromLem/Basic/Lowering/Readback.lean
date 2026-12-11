module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Expansion
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Defs

@[expose] public section

/-! # Reading native HOL4 assertions with inline equality -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering

open Lem
open Elaboration (Build Key World)
open Lem.Standard.VerifiedTargets.Emitted (Fields ImportsTable Subject)

variable {O : TypeOps} {p : Mapping.Plan} {L : Library O} {S : Signature O}
  {w : World} {reg start fs} {b : Build .hol reg start fs} {k : Key}

/-- Use the identities of the same symbols that `globals` translates. -/
def Target.name {s : Core.Scheme} : Target p w L S s → QName
  | .named r => r.route.target
  | .equality .. => ⟨"min", "="⟩
  | .pair _ => (Product.comma (O := O)).key

/-- Resolve the supplied source instances. The reader requires exactly
one entry matching the qualified name and full ground type at each use. -/
def imports (p : Mapping.Plan) (L : Library O) (S : Signature O)
    (ids : w.Identities) (rs : List (Core.Ref w.frag 0)) : ImportsTable (fragment p w L S) where
  name r := let q := Target.name r.sym; [q.thy, q.name]
  instances := rs.filterMap fun r =>
    (lookup p w L S ids r.scheme r.sym).map fun u => ⟨r.scheme, u.val, r.args⟩

/-- The original native term is retained, including any beta redexes.
The second check compares its source interpretation with the linked claim. -/
structure ReadClaim (p : Mapping.Plan) (L : Library O) (S : Signature O)
    (c : Shallow.NamedClaim b k) (rs : List (Core.Ref b.world.frag 0)) (xs : Fields) where
  term : Elaboration.ClosedBool (fragment p b.world L S)
  decoded : (Subject.claim c).decode (imports p L S (b.files.extension.trackKeys fun _ _ => none) rs) xs = some term
  expands : ExpandsTo b (term.map (forget p b.world L S)) c.claim.term

def readClaim (p : Mapping.Plan) (L : Library O) (S : Signature O)
    (c : Shallow.NamedClaim b k) (rs : List (Core.Ref b.world.frag 0)) (xs : Fields) :
    Option (ReadClaim p L S c rs xs) :=
  match h : (Subject.claim c).decode (imports p L S (b.files.extension.trackKeys fun _ _ => none) rs) xs with
  | none => none
  | some t => (expands? b (t.map (forget p b.world L S)) c.claim.term).map fun eq => ⟨t, h, eq.down⟩

variable {c : Shallow.NamedClaim b k} {rs : List (Core.Ref b.world.frag 0)} {xs : Fields}
  (r : ReadClaim p L S c rs xs)

def ReadClaim.native : Sentence S := closed ⟨r.term, rfl⟩

theorem ReadClaim.unique (other : ReadClaim p L S c rs xs) : r.term = other.term :=
  Option.some.inj (r.decoded.symm.trans other.decoded)

theorem ReadClaim.iff (K : KernelModel O) (std : @Standard O b.world.types L K.families)
    (ok : OnUses (Required (K.restrict S) Fin.elim0) r.term) (V : Family.Supply) :
    (kernelRoom O).Sat (.mk K) r.native.lower ↔
      Family.family.holds ⟨_, b.world.runtime⟩ (Family.claim V c.claim) :=
  r.expands.claim_iff ⟨r.term, rfl⟩ K std ok V

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering
