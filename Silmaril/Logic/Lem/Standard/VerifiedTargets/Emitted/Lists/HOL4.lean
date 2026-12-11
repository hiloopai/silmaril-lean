module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Source
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.HOL4
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Reading constants from the HOL4 signature -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists

open HOL4.FromLem
open scoped Shallow

def localRoute : Mapping.Route := ⟨["Client", "keepbit"], ⟨"client", "keepbit"⟩, .generated⟩
def plan : Mapping.Plan := ⟨[Examples.route, localRoute], by decide⟩

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) {S : HOL4.Signature O}

def firstScheme := scheme B ⟨0, first⟩ (fun i => i.elim0)

variable (dc : S.lookup Examples.route.target = some (Examples.consScheme B))
  (df : S.lookup localRoute.target = some (firstScheme B))

abbrev named := Mapping.fragment plan (world false) B S

def constructor : Core.Ref (named B (S := S)) 0 :=
  ⟨Recursion.Spine.Cons.scheme, ⟨(cons false).symbol, Examples.route, .head _,
    (congrArg (world false).lookup (cons_key false)).symm.trans (cons false).found,
    (Examples.consScheme B).covers, dc⟩, fun _ => .bool⟩

def localRef : Core.Ref (named B (S := S)) 0 :=
  ⟨⟨0, first⟩, ⟨(keepbit false).symbol, localRoute, .tail _ (.head _),
    (congrArg (world false).lookup (first_key false)).symm.trans (keepbit false).found,
    (firstScheme B).covers, df⟩, Fin.elim0⟩

def holCheck {A} (s : Subject (build false) A) (sel : Selection) (rs : List (Core.Ref (named B (S := S)) 0))
    (fields : Fields) :=
  validate s sel (hol4Table rs) (Mapping.forget plan (world false) B S) (ids false) fields

def holAdd := (holCheck B (added false) (retain false) [constructor B dc] (addFields false)).get (by lem_rfl)

def holFirst := (holCheck B (S := S) (kept false) (retain false) [] (firstFields false)).get (by lem_rfl)

def holClaim := (holCheck B (claim false) (select false) [localRef B df] (claimFields false)).get (by lem_rfl)

theorem hol_add_uses : Lem.ToHOL.refs (holAdd B dc).term = [constructor B dc, constructor B dc] := by lem_rfl
theorem hol_first_uses : Lem.ToHOL.refs (holFirst B (S := S)).term = [] := by lem_rfl
theorem hol_claim_uses : Lem.ToHOL.refs (holClaim B df).term = [localRef B df] := by lem_rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists
