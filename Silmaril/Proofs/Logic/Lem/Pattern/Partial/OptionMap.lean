module

public import Silmaril.Logic.Lem.Pattern.Partial.OptionMap.Defs
public import Silmaril.Logic.Lem.Pattern.Partial.Image
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.OptionMap.Proofs
open Core Library.Structural Maybe.Source
open scoped Shallow

noncomputable section
set_option maxRecDepth 32000

-- Isolate the existing Sugar lowering with arbitrary predicate and projection.
section
attribute [local instance] TypeModel.unit

private abbrev A : Ty 2 := .param 1
private abbrev B : Ty 2 := .param 0
private abbrev M := Indreln.Compile.model Lists.model
private def L : Sugar.Library M := ⟨⟨Hom.left.comp Hom.right, rfl⟩, ⟨Hom.left, rfl⟩⟩
private def Q : Sugar.Full M := ⟨Hom.right.comp Hom.right, rfl⟩
private abbrev l : Locals 2 := [("project", .arr A B), ("guard", .arr A .bool), ("xs", .arr A .bool)]
private def e : Sugar.Expr M l (Sugar.setTy B) :=
  let guard : Term _ (l.ctx.push A) .bool := .app (a := A) (.var 2) (.var 0)
  let projection : Term _ (l.ctx.push A) B := .app (a := A) (.var 1) (.var 0)
  .image (.set (.full Q) (.var 2)) (.bind "x")
    (.guard guard (.set (.full Q) [projection]) (.set (.full Q) []))

variable (δ : TyEnv 2) (xs g : (δ 1).carrier → Bool) (t : (δ 1).carrier → (δ 0).carrier)

private def env : Env δ l.ctx := Fin.cases t (Fin.cases g (Fin.cases xs (fun i => i.elim0)))

private def query : (δ 0).carrier → Bool := (e.lower L).eval M δ (env δ xs g t)

private theorem query_mem (y : (δ 0).carrier) :
    query δ xs g t y = true ↔ ∃ x, xs x = true ∧ g x = true ∧ t x = y := by
  unfold query e
  erw [guardedImage δ (env δ xs g t) _ _ _ _ _ _ _ (fun _ _ _ _ _ _ => Iff.rfl)]
  exact ⟨fun ⟨x, σ, hx, hσ, hg, he⟩ => by cases hσ; exact ⟨x, hx, hg, he⟩,
    fun ⟨x, hx, hg, he⟩ => ⟨x, _, hx, rfl, hg, he⟩⟩
end

variable {P : Datatype.Adapter.Prepared} {old : List TypeCtor}
  (c : Source.Checked P (Maybe.header old) (Maybe.group old)) (δ : TyEnv 2)

private def hit (i : Fin 2) (x : Input P.types (k := 1) δ) : Bool :=
  if Source.test (c.original c.law) c.eq Source.sizes (params P.types (k := 1) δ) 0 i x
  then true else false

private def payload (x : Input P.types (k := 1) δ) : (δ 0).carrier :=
  Source.project (c.original c.law) c.eq Source.sizes (params P.types (k := 1) δ) 0
    (1 : Fin 2) x (0 : Fin 1)

private def guardRows (x : Input P.types (k := 1) δ) : Bool :=
  if hit c δ 1 x then true else if hit c δ 0 x then false else true

private def projectRow (x : Input P.types (k := 1) δ) : (δ 0).carrier :=
  if hit c δ 1 x then payload c δ x else (δ 0).point

attribute [local irreducible] plan linked checked
variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
  (f : (δ 1).carrier → Option (δ 0).carrier) (xs : (δ 1).carrier → Bool)

private theorem code :
    setOptionMap t ok δ f xs = query δ xs
      (fun x => guardRows (checked t ok) δ (repr t ok δ (f x)))
      (fun x => projectRow (checked t ok) δ (repr t ok δ (f x))) := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem hit_eq (i : Fin 2) (x : Option (δ 0).carrier) :
    hit (checked t ok) δ i (repr t ok δ x) = decide ((if x.isSome then 1 else 0 : Fin 2) = i) := by
  unfold hit repr
  erw [Source.test_eq]
  change (if (checked t ok).law.test Source.sizes _ 0 i
    (Maybe.pack (checked t ok).law (params (plan t ok).types (k := 1) δ) x) then true else false) = _
  cases x <;> unfold Maybe.pack <;> erw [(checked t ok).law.test_make] <;> simp <;> rfl

private theorem payload_eq (x : (δ 0).carrier) :
    payload (checked t ok) δ (repr t ok δ (some x)) = x := by
  unfold payload repr
  erw [Source.project_eq]
  change (checked t ok).law.select Source.sizes _ 0 (1 : Fin 2)
    (Maybe.pack (checked t ok).law (params (plan t ok).types (k := 1) δ) (some x)) _ = _
  unfold Maybe.pack
  erw [(checked t ok).law.select_make]

theorem mem (y : (δ 0).carrier) :
    setOptionMap t ok δ f xs y = true ↔ ∃ x, xs x = true ∧ f x = some y := by
  rw [code, query_mem]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  cases f x <;> simp [guardRows, projectRow, hit_eq, payload_eq]

theorem image_eq (proj : (δ 1).carrier → (δ 0).carrier)
    (hits : ∀ x, xs x = true → ∀ y, f x = some y → proj x = y) :
    proj '' {x | xs x = true ∧ (f x).isSome} = {y | setOptionMap t ok δ f xs y = true} := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem]
  constructor
  · rintro ⟨x, ⟨hx, some⟩, rfl⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp some
    exact ⟨x, hx, (hits x hx z hz).symm ▸ hz⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨x, ⟨hx, by rw [e]; rfl⟩, hits x hx y e⟩

end
end Silmaril.Logic.Lem.Pattern.Partial.OptionMap.Proofs
