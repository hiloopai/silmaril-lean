module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Defs
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Operations

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Proofs
open Core Elaboration
variable {ps : List String} {D : TypeModel} {O : @Pattern.Observations D} {F : Fragment} {R : Model F}
    {n : Nat} {q : Site ps} {qs : Fin n → Site ps}

private theorem views_self {k} {a : Ty k} (p : Pattern.Pat R a) : views R p := by
  induction p <;> simp [views, *]

private theorem arms_self {r : Pattern.Resolver R ps.length} (tag : Pattern.Source.Form r q qs) :
    arms R tag := by
  cases tag <;> exact fun _ => views_self _

private theorem unary_self {w : World} {obs : @Pattern.Observations w.types}
    {r : @Pattern.Resolver w.types obs _ w.runtime ps.length} {ns}
    (tag : Pattern.Source.Guard.Unary.Form r q qs) (xs : ∀ i, (qs i).Code w.frag)
    (ok : Pattern.Source.Guard.Unary.ready ns tag xs) : unary ns w.runtime tag := by
  cases tag
  obtain ⟨_,fn,hf,eq⟩ := ok
  exact ⟨views_self _, rfl, fn, hf, eq, eq⟩

section
open Sugar.Source Sugar.Source.Meaning
variable {cfg : Config R ps.length} {l : Pattern.Locals ps.length}

private theorem binders_self {seen bs a} {x : Query a} (u : Binders qs cfg l seen bs x) : binders R u := by
  induction u <;> simp [binders, views_self, *]

private theorem actions_self {m b e bs} (u : Actions qs cfg m b e l bs) : actions R u := by
  induction u <;> simp [actions, views_self, *]

private theorem sugar_self {e a} (u : Sugar.Source.Meaning.Form qs cfg l e a) : sugar R u := by
  cases u <;> simp [sugar, binders_self, actions_self]
end

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)
    (s : Mixed.WorldAt r p.types) (ns : Namespace) (h : s.world.types = D)

private theorem runtimeAt {w : World} {A : TypeModel} (e : w.types = D) (a : w.types = A) :
    onTypes (e.symm.trans a) (w.runtimeAt e) = w.runtimeAt a := by cases e; cases a; rfl

theorem runtime (op : Under.forms p inc s ps ns q qs) (xs : ∀ i, (qs i).Code s.world.frag)
    (ok : Under.ready p inc s ps ns op xs) : laws p inc s ns h (s.world.runtimeAt h) op xs := by
  cases h
  let _ := s.world.types
  have check := fixed (M := s.world.runtime) (R := s.world.runtime) (c := Under.code p inc s ps ns)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) ok
  rcases op with ((cls | lit) | ((name | (pat | vec)) | (rec | sug)))
  · exact ok
  · let _ := Library.Scalar.types p.types
    exact (Under.scalars p inc s).scalar.agrees
  · cases name with
    | ref b => exact funext b.agrees
    | app => exact trivial
  · refine ⟨?_, check⟩
    cases pat with
    | inl a => exact arms_self a
    | inr u => exact unary_self u xs ok
  · let _ := Numeric.Vector.types p.types
    exact (Mixed.standardWith p inc s).vectors.vec.agrees
  · exact Datatype.Source.Expression.aligned_runtime (Under.datatypes p inc s) rec xs ok
  · exact ⟨sugar_self sug, check⟩

theorem meaning_runtime (δ : TyEnv ps.length) :
    @meaning ps p.types t p r inc s ns s.types_eq (Under.runtime p s) δ = @Under.meaning t ps p r inc s ns δ := by
  unfold meaning Under.meaning
  dsimp only
  rw [runtimeAt s.types_eq (Under.scalarTypes p s)]
  rfl

theorem meaning_runtimeAt (δ : TyEnv ps.length) :
    @meaning ps D t p r inc s ns h (s.world.runtimeAt h) δ =
      @Mixed.onTypes ps p.types D _ δ (s.types_eq.symm.trans h) (Under.meaning p inc s ns δ) := by
  cases h.symm.trans s.types_eq
  exact meaning_runtime p inc s ns δ

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Proofs
