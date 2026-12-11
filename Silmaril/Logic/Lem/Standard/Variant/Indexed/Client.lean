module

public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Ground
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Thms

/-! # Client constructors from the original and specialized publication tables -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Variant.Indexed.Ground
open Core Datatype Datatype.Indexed.Ground Client

variable {S : Datatype.Indexed.Schema} {P : Plan S.heads} (C : Checked P S.labels)
  {w v : Elaboration.World} (E : Indexed.Exported w S) (R : Variant.Exported v (schema C))
  (k : P.header.Index) (c : C.fields.group.Tag k) {x : String}
  (name : (S.group.body (P.origin k)).constructorName (P.tags S.group k c) = some x)

/-- Choose the model-preserving inclusion at the publication site.
In the sized channel the family uses this same inclusion at every width. -/
noncomputable def publication := (E.exports _ _ _ name).choose

theorem publication_key :
    letI := w.types
    let i := P.origin k
    let a := P.tags S.group k c
    let f := (publication C E k c name).hom
    if (S.heads i).numArity = 0 then w.lookup (S.header.modulePath ++ [x]) = some ((Adapter.Mixed.ctor S.labels i a).map f)
    else w.familyAt (S.header.modulePath ++ [x]) = some ((S.labels.ctorFamily i a).map f) :=
  (E.exports _ _ _ name).choose_spec

noncomputable def original : Constructor w.runtime (indexed E.layout k c) :=
  letI := w.types
  let f := publication C E k c name
  let z := Datatype.Indexed.Labels.Sym.ctor (L := S.labels) (P.origin k) (P.tags S.group k c) (P.point k).widths
  ⟨f.hom _ z, congrFun (congrFun f.agrees _) z⟩

theorem original_key (hz : (S.heads (P.origin k)).numArity = 0) :
    w.lookup (S.header.modulePath ++ [x]) = some ⟨_, (original C E k c name).sym⟩ := by
  let _ := w.types; have eq := publication_key C E k c name; dsimp only at eq; rw [ite_eq_left hz] at eq
  have p : (P.point k).widths = Adapter.anchor := funext fun j => (Fin.cast hz j).elim0
  exact eq.trans (congrArg (fun ν => some (⟨_, (publication C E k c name).hom _
    (.ctor (P.origin k) (P.tags S.group k c) ν)⟩ : Elaboration.Entry w.frag)) p.symm)

private theorem map_cast {F G : Fragment} (f : Hom F G) {n} {a b : Ty n}
    (e : a = b) (z : F.Const ⟨n, a⟩) : HEq (f ⟨n, b⟩ (e ▸ z)) (f _ z) := by cases e; rfl

/-- The sized symbol itself, after the numeric scheme's arrow-type cast. -/
theorem original_instance :
    letI := w.types
    let p := (S.labels.ctorFamily (P.origin k) (P.tags S.group k c)).map (publication C E k c name).hom
    ∀ ok, HEq (p.symbol (P.point k).widths ok) (original C E k c name).sym := by
  let _ := w.types; intro p ok
  exact map_cast (publication C E k c name).hom
    (S.labels.erase_ctorScheme _ _ (P.point k).widths).symm (.ctor _ _ _)

include name in
theorem groundExport : Adapter.Exposes v.frame R.layout k c (x ++ P.suffix k) :=
  R.exports _ _ _ (C.fields.name k c name)

noncomputable def specialized : Constructor v.runtime (regular R.layout k c) :=
  letI := v.types
  let e := groundExport C R k c name
  ⟨e.choose, funext fun δ => (uncurried δ _ _).injective (funext fun xs =>
    (e.choose_spec.2 δ xs).trans (Curried.uncurry_curry δ _ _ _ xs).symm)⟩

theorem specialized_key :
    v.lookup (P.path ++ [x ++ P.suffix k]) = some ⟨_, (specialized C R k c name).sym⟩ :=
  (groundExport C R k c name).choose_spec.1

variable {t u ss vs} (d : Standard.Linked t ss) (e : Standard.Linked u vs)
    (A : Indexed.Exported d.development.world S) (B : Variant.Exported e.development.world (schema C))
    (same : Agrees S.header.old e.development.world.types d.development.world.types)
    {n : Nat} {Γ : Context d.development.world.types e.development.world.types n}

/-- Pair the named constructor applications, deriving the operation
equation from the checked links. No client implementation premise. -/
noncomputable def named
    (xs : ∀ j, Program d.development.world.runtime e.development.world.runtime Γ (field same A.layout B.layout k c j)) :
    Program d.development.world.runtime e.development.world.runtime Γ (object same A.layout B.layout k) :=
  make same A.layout B.layout k c (Indexed.imports d A.layout)
    (Elaboration.includeThrough (Variant.basis e) (Adapter.inclusion B.layout))
    (original C A k c name) (specialized C B k c name) xs

end Silmaril.Logic.Lem.Standard.Variant.Indexed.Ground
