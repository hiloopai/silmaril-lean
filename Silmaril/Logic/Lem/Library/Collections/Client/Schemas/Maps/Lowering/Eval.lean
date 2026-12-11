module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Native
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Eval

/-! # Ordinary definitions and the exact domain of the entrywise replacement -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
namespace Native
open Core

variable {s : Instance} {D : TypeModel} (B : Tables s D) (isa : Bool) (q : Quant)
  (P : Value D s.pred) (m : Value D s.map)

theorem atom_eval {d} {Γ : Ctx 0 d} (ρ : @Env 0 d D Fin.elim0 Γ) (x : Op) :
    @Term.eval _ D _ (model B) Fin.elim0 _ _ _ (atom s x) ρ = meaning B x :=
  Proofs.atom_eval B ρ x

/-- HOL4 defines FMAP_TO_SET by FDOM and FAPPLY. Only the values of
the latter on the domain matter. -/
theorem graph_image {A V : Type} (t : Map.Table A V) (f : A → V)
    (h : ∀ k ∈ Map.domain t, t k = some (f k)) :
    Map.graph t = (fun k => (k, f k)) '' Map.domain t :=
  Proofs.graph_image t f h

theorem fevery (f : Value D s.key → Value D s.val) (p : Value D s.set)
    (h : ∀ k ∈ Map.domain (B.read m), B.read m k = some (f k)) :
    meaning B .fevery p m = true ↔ ∀ k ∈ Map.domain (B.read m), p (k, f k) = true := by
  classical
  unfold meaning; erw [decide_eq_true_iff, graph_image _ f h]
  exact ⟨fun a k hk => a _ ⟨k, hk, rfl⟩, fun b _ ⟨k, hk, e⟩ => e ▸ b k hk⟩

theorem entrywise :
    eval B (lower s isa .entrywise q) P m = true ↔ q.entries (B.read m) (fun k v => P k v = true) :=
  letI := D
  Proofs.entry_eval B (((Recursion.emptyEnv Fin.elim0).push (a := s.pred) P).push (a := s.map) m) isa q

theorem corrected :
    eval B (lower s isa .corrected q) P m = true ↔ q.pairs (B.read m) (fun k v => P k v = true) :=
  Proofs.corrected B isa q P m

/-- Instantiate the polymorphic source at the same key and value carriers.
Only the map representation changes. -/
abbrev assignment (s : Instance) (D : TypeModel) : TyEnv 2 :=
  fun j => @Ty.denote 0 D Fin.elim0 (args₂ s.key s.val j)

variable {w : Elaboration.World} {i : Input w} (c : Definition i q)

theorem faithful :
    letI := types i.base
    ∀ dk dv, eval B (lower s isa .corrected q) P m =
      i.model sig c.symbol.sym (assignment s D) dk dv P (B.read m) :=
  fun dk dv => Bool.eq_iff_iff.mpr ((corrected B isa q P m).trans
    (c.law (assignment s D) dk dv P (B.read m)).symm)

/-- Pull the actual curried operator back along the map representation.
This is a function value and can be passed to higher-order clients. -/
def ordinary (dk : Bool) (dv : Value D (dict s.val)) : Value D s.fn :=
  letI := types i.base
  fun p x => i.model sig c.symbol.sym (assignment s D) dk dv p (B.read x)

theorem operator_eq (dk : Bool) (dv : Value D (dict s.val)) :
    eval B (lower s isa .corrected q) = ordinary B q c dk dv :=
  funext fun p => funext fun x => faithful B isa q p x c dk dv

/-- Exact condition for dropping the correction at a fixed map and dictionaries. -/
theorem replacement_iff :
    letI := types i.base
    ∀ dk dv, (∀ f, i.model sig c.symbol.sym (assignment s D) dk dv f (B.read m) =
      eval B (lower s isa .entrywise q) f m) ↔ Map.graph (B.read m) = Set.univ :=
  fun dk dv => (forall_congr' fun f => Bool.eq_iff_iff.trans
    (iff_congr (c.law _ dk dv f _) (entrywise B isa q f m))).trans (Proofs.agrees q (B.read m))

end Native

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
