module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Saved

/-! # Derived interpretations of product, list and earlier definition instances -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
open Core Elaboration

variable {w v : World} {n : Nat} (ids : Names w.types v.types n)
  (L : @Sugar.Library w.types _ w.runtime) (R : @Sugar.Library v.types _ v.runtime)
  (a b : Shape n)

variable {d} (Γ : Context w.types v.types d) (x y : Types w.types v.types)

def Program.pairOp : Program w.runtime v.runtime Γ (x.arr (y.arr (x.prod y))) :=
  ⟨(Data.pair _ _).map (letI := w.types; L.data.hom), (Data.pair _ _).map (letI := v.types; R.data.hom), fun ρ => by
    simp only [run, Pattern.Includes.eval, Data.eval_pair]
    exact funext fun i => funext fun j => Prod.ext (x.back.apply_symm_apply i) (y.back.apply_symm_apply j)⟩

def Program.consOp : Program w.runtime v.runtime Γ (x.arr (x.list.arr x.list)) :=
  ⟨(Lists.cons _).map (letI := w.types; L.lists.hom), (Lists.cons _).map (letI := v.types; R.lists.hom), fun ρ => by
    simp only [run, Pattern.Includes.eval, Lists.eval_cons]
    exact funext fun i => funext fun is => congrArg₂ List.cons (x.back.apply_symm_apply i) (x.list.back.apply_symm_apply is)⟩

def Program.condOp : Program w.runtime v.runtime Γ (Types.arr .bool (x.arr (x.arr x))) :=
  ⟨(Data.cond _).map (letI := w.types; L.data.hom), (Data.cond _).map (letI := v.types; R.data.hom), fun ρ => by
    simp only [run, Pattern.Includes.eval]
    refine funext fun b => funext fun i => funext fun j => ?_
    cases b <;> exact x.back.apply_symm_apply _⟩

def Binding.cond : Binding w v ids where
  shape := .arr .bool (.arr a (.arr a a))
  src := ⟨_, (letI := w.types; L.data.hom _ .cond), fun _ => a.type ids.src⟩
  dst := ⟨_, (letI := v.types; R.data.hom _ .cond), fun _ => a.type ids.dst⟩
  valid := fun Γ => by
    rw [ids.left, ids.right]; exact ⟨Program.condOp L R Γ (a.types ids.maps), rfl, rfl⟩

def Binding.pair : Binding w v ids where
  shape := .arr a (.arr b (.prod a b))
  src := ⟨_, (letI := w.types; L.data.hom _ .pair), args₂ (a.type ids.src) (b.type ids.src)⟩
  dst := ⟨_, (letI := v.types; R.data.hom _ .pair), args₂ (a.type ids.dst) (b.type ids.dst)⟩
  valid := fun Γ => by
    rw [ids.left, ids.left, ids.right, ids.right]
    exact ⟨Program.pairOp L R Γ (a.types ids.maps) (b.types ids.maps), rfl, rfl⟩

def Binding.nil : Binding w v ids where
  shape := .list a
  src := ⟨_, (letI := w.types; L.lists.hom _ .nil), fun _ => a.type ids.src⟩
  dst := ⟨_, (letI := v.types; R.lists.hom _ .nil), fun _ => a.type ids.dst⟩
  valid := fun Γ => by
    rw [ids.left, ids.right]; exact ⟨Program.nil L R (a.types ids.maps), rfl, rfl⟩

def Binding.cons : Binding w v ids where
  shape := .arr a (.arr (.list a) (.list a))
  src := ⟨_, (letI := w.types; L.lists.hom _ .cons), fun _ => a.type ids.src⟩
  dst := ⟨_, (letI := v.types; R.lists.hom _ .cons), fun _ => a.type ids.dst⟩
  valid := fun Γ => by
    rw [ids.left, ids.right]
    exact ⟨Program.consOp L R Γ (a.types ids.maps), rfl, rfl⟩

variable {k : Key} {t : Ty 0}

def Saved.ref (s : Saved w k t) : Ref w.frag 0 := ⟨_, s.sym, Ty.param⟩

theorem Saved.call {d} (s : Saved w k t) {Γ : Ctx 0 d} (ρ : @Env _ _ w.types Fin.elim0 Γ) :
    run w.runtime (s.ref.term t.subst_id) ρ = w.runtime _ s.sym Fin.elim0 := by
  let _ := w.types
  exact eq_of_heq ((s.ref.eval_term t.subst_id w.runtime Fin.elim0 ρ).trans
    (congr_arg_heq (w.runtime _ s.sym) (funext fun i => i.elim0)))

/-- Keep the actual scheme from the lookup for comparison. Its arity
is zero, so the argument function is empty. -/
@[macro_inline] def Saved.published (s : Saved w k t) : Ref w.frag 0 :=
  let z := (w.lookup k).get (by rw [s.found]; rfl)
  ⟨z.1, z.2, fun _ => .bool⟩

theorem Saved.published_eq (s : Saved w k t) : s.published = s.ref := by
  refine (congrArg (fun z : Entry w.frag => (⟨z.1, z.2, fun _ => .bool⟩ : Ref w.frag 0))
    (Option.some.inj ((Option.some_get _).trans s.found))).trans ?_
  exact congrArg (Ref.mk _ s.sym) (funext fun i => i.elim0)

/-- Reuse a successful comparison as the interpretation of both
published references in subsequent clients. -/
def Certificate.binding (c : Certificate w v k (a.types ids.maps)) : Binding w v ids where
  shape := a
  src := c.src.published
  dst := c.dst.published
  valid := fun Γ => by
    rw [Saved.published_eq, Saved.published_eq]
    refine ⟨⟨c.src.ref.term (Ty.subst_id _), c.dst.ref.term (Ty.subst_id _), ?_⟩, Ref.erase_term .., Ref.erase_term ..⟩
    intro ρ; rw [Saved.call, Saved.call]; exact c.symbols

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
