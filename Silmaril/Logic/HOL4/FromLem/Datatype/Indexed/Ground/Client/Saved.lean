module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client.Thms
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Bindings

/-! # Qualified HOL4 values from the shared translation of saved definitions -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground

open Lem
open Lem.Datatype.Indexed.Ground.Client (Types Certificate)

section
variable {O : TypeOps} {B : Library O} {S : Signature O} {F : Core.Fragment}
  {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {L : Link B F S} {f : Core.Hom F d.development.world.frag}
  {K : KernelModel O} (std : @FromLem.Standard O d.development.world.types B K.families)

/-- The published destination can be read at run time even if the
full slot map has proof-only entries. Both lookups use the same key. -/
theorem Client.map_published {w : Elaboration.World} {k} {a : Types w.types d.development.world.types}
    (c : Certificate w d.development.world k a) {r : Core.Ref F 0}
    (lookup : d.development.world.lookup k = some ⟨r.scheme, f _ r.sym⟩) :
    r.map f = c.dst.published := by
  obtain ⟨s, z, t⟩ := r
  obtain ⟨rfl, h⟩ := Sigma.mk.inj (Option.some.inj (lookup.symm.trans c.dst.found))
  exact (congrArg₂ (Core.Ref.mk _) (eq_of_heq h) (funext fun i => i.elim0)).trans c.dst.published_eq.symm

include std in
/-- At the same linked key, realizing the original value in the
new coordinates is equivalent to the contract at the target occurrence. -/
theorem Client.saved_iff {w : Elaboration.World} {k} {a : Types w.types d.development.world.types}
    (c : Certificate w d.development.world k a) {r : Core.Ref F 0}
    (lookup : d.development.world.lookup k = some ⟨r.scheme, f _ r.sym⟩) :
    HEq ((L.globals [] r).closed (K.restrict S)) (a.back.symm (w.runtime _ c.src.sym Fin.elim0)) ↔
      Client.Required d L f K r := by
  rw [← a.back.eq_symm_apply.mpr c.symbols]
  exact Client.lookup_iff std lookup c.dst.found

open Lem.Datatype.Indexed.Ground.Client (Context Elaborates)
open Lem.Standard.VerifiedTargets.Emitted (Equation)

variable {m : Nat} {w : Elaboration.World} {Γ : Context w.types d.development.world.types m}
  {a : Types w.types d.development.world.types}

include std in
/-- Use the syntax evidence produced by the shared ground translator. A
single schedule may mix defining equations with constructor clauses. -/
theorem Client.elaborates_iff (V : Family.Vocabulary 0)
    (x y : Core.Term w.frag Γ.src a.src) (u v : Core.Term F Γ.dst a.dst)
    (left : Elaborates w d.development.world Γ a x.erase (u.map f).erase)
    (right : Elaborates w d.development.world Γ a y.erase (v.map f).erase)
    {eq : F.SymbolEq} {initial : List (Core.Ref F 0)} {rows : List (Equation (Client.Required d L f K))}
    (sched : Equation.check eq initial rows (Lem.ToHOL.refs u ++ Lem.ToHOL.refs v))
    (base : ∀ r ∈ initial, Client.Required d L f K r) (laws : ∀ z ∈ rows, z.holds) :
    (kernelRoom O).Sat (.mk K) (Client.comparison L u v).lower ↔
      (kernelRoom V.ops).Sat (.mk (Basic.induced V x y w.runtime Fin.elim0).toKernel)
        (Basic.compareAt V x y).lower :=
  Client.kernel_iff std V left.program right.program u v rfl rfl (Equation.discharge sched base laws)

end

open Lem.Datatype.Indexed.Ground.Client (Shape Translation Elaborates)

variable {w v : Elaboration.World} {F : Core.Fragment} {n m}
  {ids : Lem.Datatype.Indexed.Ground.Client.Names w.types v.types n} {γ : Fin m → Shape n}
  {s : Core.Linked w.frag 0 m}

/-- Check a proposed operand in the HOL4 link against a translation
in the specialized world. Compare shapes as well as resolved syntax.
The caller identifies the proposed tree with the image of the slots. -/
def Client.operand? (u : Translation (v := v) ids γ s) (a : Shape n)
    (t : Core.Linked v.frag 0 m) :
    Option (PLift (u.shape = a ∧ u.term = t)) := do
  if h : u.shape = a then
    let e ← Directives.Linker.sameSyntaxWith v.symbolEq u.term t
    return ⟨h, e.down⟩
  else none

/-- The typed operands must erase to the checked trees. -/
theorem Client.of_translation (u : Translation (v := v) ids γ s) {a : Shape n} {f : Core.Hom F v.frag}
    {t} (ok : (Client.operand? u a t).isSome)
    {x : Core.Term w.frag (ids.context γ).src (a.types ids.maps).src}
    {y : Core.Term F (ids.context γ).dst (a.types ids.maps).dst}
    (src : x.erase = s) (dst : y.erase.map f = t) :
    Elaborates w v (ids.context γ) (a.types ids.maps) x.erase (y.map f).erase := by
  obtain ⟨hs, ht⟩ := ((Client.operand? u a t).get ok).down
  rw [Core.Term.erase_map, dst, ← ht, src, ← hs]
  exact u.valid _ (fun _ => rfl)

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground
