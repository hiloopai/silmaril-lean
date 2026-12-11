module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Finite.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Finite.Proofs
open Core
variable {H : Header} {heads : H.Index → TypeCtor}
  {G F : Group H} {L : Labels G indexed} {E : Contexts G} {K : Indexed.Labels F heads}
  {J : TypeModel} {f : Instances heads} (A : Alignment L E K J f)

private def Unique (a : Indexed.Form H) (v : Indexed.Context heads a) (y : K.Value J a v) :=
  ∀ {s : Field H} {x : Code s} {u : Context s} (m : Match f x u a v), ∃! t, A.encode t m = y

/-- Induct on the finite tree at its actual assignment. Construct the
unique preimage for *any* matching context, including at every child. -/
private theorem preimage {a : Indexed.Form H} {v : Indexed.Context heads a} (y : K.Value J a v) :
    Unique A a v y := by
  have alg : K.Algebra J (Unique A) := {
    atom _ _ w := by
      rintro _ _ _ ⟨e⟩
      obtain ⟨z, rfl⟩ := e.surjective w
      refine ⟨.atom _ z, rfl, ?_⟩
      rintro ⟨_, z'⟩ h
      exact congrArg (Tree.atom _) (e.injective ((K.atomEquiv J _ _).symm.injective h))
    pair _ _ l r := by
      intro s x u m; cases m with
      | prod p q =>
        obtain ⟨z, ez, hz⟩ := l p
        obtain ⟨w, ew, hw⟩ := r q
        refine ⟨.pair z w, congrArg _ (congrArg₂ Prod.mk ez ew), ?_⟩
        intro t h; cases t
        obtain ⟨e, e'⟩ := Prod.mk.inj ((K.pairEquiv J _ _).symm.injective h)
        exact congrArg₂ Tree.pair (hz _ e) (hw _ e')
    many _ n ys ih := by
      intro s x u m; cases m with
      | list p =>
        choose ts es hs using fun j => ih j p
        refine ⟨.many n ts, congrArg _ (congrArg (Sigma.mk n) (funext es)), ?_⟩
        intro t h; cases t
        obtain ⟨rfl, e⟩ := Sigma.mk.inj ((K.manyEquiv J _).symm.injective h)
        exact congrArg (Tree.many _) (funext fun j => hs j _ (congrFun (eq_of_heq e) j))
    power _ _ _ ys ih := by
      intro s x u m; cases m with
      | power e p =>
        choose ts es hs using fun j => ih j p
        refine ⟨.power _ (fun j => ts (e.symm j)), congrArg _ (funext fun j => ?_), ?_⟩
        · exact (congrArg (fun k => A.encode (ts k) p) (e.symm_apply_apply j)).trans (es j)
        · intro t h; cases t
          refine congrArg (Tree.power _) (funext fun j => ?_)
          obtain ⟨k, rfl⟩ := e.surjective j
          exact (hs k _ (congrFun ((K.powerEquiv J _ _).symm.injective h) k)).trans
            (congrArg ts (e.symm_apply_apply k).symm)
    wrapped _ _ _ _ _ _ := by intro s x u m; cases m
    node i _ k ys ih := by
      intro s x u m; cases m with
      | member _ q =>
        obtain ⟨c, rfl⟩ := (A.tag i).surjective k
        choose ts es hs using fun j => ih (A.slot i c j) (A.arg i q c j)
        have eq : A.reorder i q c (fun j => A.encode (ts j) (A.arg i q c j)) = ys :=
          (A.reorder i q c).eq_symm_apply.mp (funext es)
        have out : A.encode (.node i c ts) (.member i q) = (K.nodeEquiv J i (f i q)).symm ⟨A.tag i c, ys⟩ :=
          congrArg (K.nodeEquiv J i (f i q)).symm (congrArg (Sigma.mk (A.tag i c)) eq)
        refine ⟨.node i c ts, out, ?_⟩
        intro t h
        obtain ⟨⟨d, zs⟩, rfl⟩ := (Tree.nodeEquiv (L := L) (E := E) i q).symm.surjective t
        obtain ⟨rfl, e⟩ := Sigma.mk.inj ((A.node i q).injective (h.trans out.symm))
        exact congrArg (Tree.node i _) (funext fun j => hs j _ ((congrFun (eq_of_heq e) j).trans (es j))) }
  intro s x u m; exact alg.fold y m

theorem bijective {s : Field H} {x : Code s} {u : Context s} {a : Indexed.Form H} {v : Indexed.Context heads a}
    (m : Match f x u a v) : Function.Bijective (fun t => A.encode t m) :=
  ⟨fun _ y eq => (preimage A (A.encode y m) m).unique eq rfl, fun y => (preimage A y m).exists⟩

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Finite.Proofs
