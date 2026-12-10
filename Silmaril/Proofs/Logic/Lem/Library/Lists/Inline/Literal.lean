module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Literal.Defs

public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Literal.Proofs
open Core Recursion.Spine
open scoped Shallow

private def instance? (t : Ty 1) {F : Fragment} {l} : Linked F 1 l → Option (Fin 1 → Ty 1)
  | .global r => if h : r.scheme = ⟨1, t⟩ then
      some (cast (congrArg (fun s : Scheme => Fin s.arity → Ty 1) h) r.args) else none
  | .lam _ b => instance? t b
  | .app f x => instance? t f <|> instance? t x
  | _ => none

private def headType (r : Bool) := if r then ty else Cons.scheme.body

private def args (d : Op) (r : Bool) :=
  (instance? (headType r) (arms d).cons.erase).get (by cases r <;> cases d <;> lem_rfl)

private theorem args_eq (d : Op) (r : Bool) : args d r = Ty.param := by
  apply funext
  cases d <;> cases r <;> decide +kernel

private abbrev Args := {σ : Fin 1 → Ty 1 // σ = Ty.param}

private def actual (d : Op) (r : Bool) : Args := ⟨args d r, args_eq d r⟩
private def canonical : Args := ⟨Ty.param, rfl⟩

private def ref {F : Fragment} {l} {Γ : Ctx 1 l} (t : Ty 1) (c : F.Const ⟨1, t⟩) (u : Args) :
    Term F Γ t :=
  (Ref.mk ⟨1, t⟩ c u.val).term (by change t.subst u.val = t; rw [u.property, Ty.subst_id])

private abbrev G := world.frag.sum (decl ty)
private abbrev ctx := ((stepCtx elt).push elt.list).push elt.list

private def branch (d : Op) (u v : Args) : Term G (stepCtx elt) ty :=
  let recCall : Term G ctx ty := ref ty (.inr .fresh) u
  let cons : Term G ctx Cons.scheme.body := ref Cons.scheme.body (.inl (.inr .fresh)) v
  .lam (.lam (match d with
    | .append => .app (.app cons (.var 3)) (.app (.app recCall (.var 2)) (.var 0))
    | .reverse => .app (.app recCall (.var 2)) (.app (.app cons (.var 3)) (.var 0))))

private def template (d : Op) (u v : Args) : Arms world.frag elt ty :=
  ⟨.here _, .lam (.lam (.var 0)), branch d u v⟩

private theorem arms_eq (d : Op) : arms d = template d canonical canonical := by
  have h : arms d = template d (actual d true) (actual d false) := by cases d <;> lem_rfl
  have c (r) : actual d r = canonical := Subtype.ext (args_eq d r)
  rwa [c, c] at h

theorem compiles (d : Op) : (compile (arms d)).isSome = true := by
  rw [arms_eq]
  cases d <;> lem_rfl

local instance : TypeModel := world.types

private theorem valid (d : Op) : (arms d).Valid (world.runtime.sum (model d)) := by
  rw [arms_eq]
  intro δ xs
  have impl : world.runtime _ (.inr .fresh) δ = List.cons :=
    Cons.value initial initial.runtime (initial.listsLaw rfl) δ
  cases xs with
  | nil => cases d <;> rfl
  | cons x xs =>
    cases d <;> simp only [template, Focus.At, Arms.value, branch, Term.eval]
    · funext ys
      change expected .append (x :: xs) ys = world.runtime _ (.inr .fresh) δ x (expected .append xs ys)
      rw [impl]
      rfl
    · funext ys
      change expected .reverse (x :: xs) ys = expected .reverse xs (world.runtime _ (.inr .fresh) δ x ys)
      rw [impl]
      unfold expected
      erw [List.reverse_cons, List.append_assoc]
      rfl

theorem value {d : Op} (q : Compiled (arms d)) (δ : TyEnv 1) :
    (body q).value world.runtime δ = expected d := by
  have h := (q.implements world.data world.lists _ world.runtime
    (world.dataLaw rfl) (world.listsLaw rfl) _).mp (valid d)
  exact congrFun (congrFun (congrFun h.symm _) .fresh) δ

private inductive Site where
  | original | empty | append | reverse

private def parameters (ap ra : Binary) (which : Site) : Fin 1 → Ty 1 :=
  (match which with
   | .original => instance? ty (rev ap ra).term.erase
   | .empty => instance? elt.list (rev ap ra).term.erase
   | .append => instance? ty (replacement ap ra).term.erase
   | .reverse => instance? revSig.result (replacement ap ra).term.erase).get
    (by cases which <;> lem_rfl)

private theorem parameters_eq (ap ra : Binary) (which : Site) :
    parameters ap ra which = Ty.param := by
  apply funext
  intro i
  rw [Fin.eq_zero i]
  cases which <;> lem_rfl

private def inferred (ap ra : Binary) (which : Site) : Args :=
  ⟨parameters ap ra which, parameters_eq ap ra which⟩

private theorem inferred_eq (ap ra : Binary) (which : Site) : inferred ap ra which = canonical :=
  Subtype.ext (parameters_eq ap ra which)

private def reverseTerm (ap ra : Binary) (u v : Args) : Closed (before ap ra).frag revSig.result :=
  .lam (.app (.app (ref ty (.inr .fresh) u) (.var 0)) (ref elt.list ((before ap ra).lists _ .nil) v))

private def inlineTerm (ap ra : Binary) (u v : Args) : Closed (ready ap ra).frag ty :=
  .lam (.lam (.app (.app (ref ty (.inl (.inl (.inr .fresh))) u)
    (.app (ref revSig.result (.inr .fresh) v) (.var 1))) (.var 0)))

private theorem rev_eq (ap ra : Binary) (δ : TyEnv 1) (xs : List (δ 0).carrier) :
    (rev ap ra).term.value (before ap ra).runtime δ xs =
      (before ap ra).runtime _ (.inr .fresh) δ xs [] := by
  have h : (rev ap ra).term = reverseTerm ap ra (inferred ap ra .original) (inferred ap ra .empty) := by lem_rfl
  rw [h, inferred_eq, inferred_eq]
  rfl

private theorem replacement_eq (ap ra : Binary) (δ : TyEnv 1) (xs ys : List (δ 0).carrier) :
    (replacement ap ra).term.value (ready ap ra).runtime δ xs ys =
      (ready ap ra).runtime _ (.inl (.inl (.inr .fresh))) δ
        ((ready ap ra).runtime _ (.inr .fresh) δ xs) ys := by
  have h : (replacement ap ra).term = inlineTerm ap ra (inferred ap ra .append) (inferred ap ra .reverse) := by lem_rfl
  rw [h, inferred_eq, inferred_eq]
  rfl

private theorem reverseAt (ap ra : Binary) (δ : TyEnv 1) :
    (before ap ra).runtime _ (.inr .fresh) δ = ra.value world.runtime δ := by
  change (ra.map Hom.left).value (world.extend ["List", "++"] scheme ap).runtime δ = _
  exact Term.eval_map Hom.left (world.extend ["List", "++"] scheme ap).runtime δ ra _

theorem agrees (a : Compiled (arms .append)) (b : Compiled (arms .reverse)) :
    (replacement (body a) (body b)).term.value (ready (body a) (body b)).runtime =
      (ready (body a) (body b)).runtime _ (.inl (.inr .fresh)) := by
  funext δ xs ys
  erw [replacement_eq]
  change (body a).value world.runtime δ ((rev (body a) (body b)).term.value
    (before (body a) (body b)).runtime δ xs) ys =
    (before (body a) (body b)).runtime _ (.inr .fresh) δ xs ys
  erw [rev_eq, reverseAt, value, value]
  simp only [expected]
  erw [List.append_nil]

end Silmaril.Logic.Lem.Library.Lists.Inline.Literal.Proofs
