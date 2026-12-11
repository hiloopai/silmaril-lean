module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Binding
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Opening

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole.Proofs
open Elaboration (Namespace Frame World Key Scope bindingRhs)
open Meaning (DomainForms Meanings values)
variable {T : Core.TypeModel} {w v : Frame} {ns : Namespace} {sig : Signature}
  {initial : Locals sig} {raw e : Surface.ExprNode} {X : DomainForms sig}
  {t : Expr w.frag sig.scheme.ranges (ctx initial) sig.scheme.body}

private theorem read (hd : w.types = Vector.types T) (inh : Populated sig)
    (μ : ∀ ν ok, Meanings (Vector.types T) (X ν ok)) {u : OpenTerm w.frag sig}
    (h : Header ns raw u.locals u.type initial e sig.scheme.body) (close : h.Agrees (u := u) t)
    (body : ∀ ν ok, Meaning.Reads w.lookup ns (w.runtimeAt hd) ok
      (values (ns := ns) hd ok (μ ν ok)) u.locals raw u.term) :
    ∃ (a : Operand ns sig initial raw e) (ys : Trees w ns raw (a.family w inh X)),
      ∀ ν ok δ ρ, a.value hd w.runtime μ ys ν ok δ ρ = t.eval (w.runtimeAt hd) ν ok δ ρ := by
  let _ := Vector.types T
  refine ⟨⟨u.locals, u.type, h⟩, fun i => (body i.val i.property).choose, ?_⟩
  intro ν ok δ ρ
  exact (congrArg (fun f => h.close ν ok δ f ρ) (funext ((body ν ok).choose_spec δ))).trans
    (close T _ ν ok δ ρ)

variable {b : Surface.Binding Surface.Expr} {x : Surface.Name} {rhs : Surface.Expr} {s : Scope}

private theorem prefixValue {qs} {f : Adapter.Forward w ns e sig} (a : Prefix f qs raw)
    (hd : w.types = Vector.types T) (inh : Populated sig) :
    ∃ ys : Trees w ns raw (a.family inh), a.value hd w.runtime ys = f.family.denote (w.runtimeAt hd) := by
  let _ := Vector.types T
  refine ⟨fun _ => .form .applied (fun i => i.elim0), ?_⟩
  funext ν ok δ
  let M := w.runtimeAt hd
  have h := a.recloses ν M ok δ
  have endval : Eq.ndrec (motive := Core.Val δ)
      (Core.Curried.curry δ _ _ (a.meaning ν M ok δ .applied (fun j => j.elim0))) (a.arrow_at ν).symm =
      M _ (f.family.symbol ν ok) δ := by
    rw [h]; exact eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _))
  exact congrArg (cast (congrArg HOL.Pointed.carrier (sig.scheme.body.denote_erase ν δ))) endval

theorem plain (eq : bindingRhs b = some (x, rhs)) (defn : Adapter.Defines T w s x.val rhs v) :
    ∃ (g : Binding T s x.val b rhs v w) (ys : g.Forest), g.Matches ys := by
  let _ := Vector.types T
  obtain ⟨_, _, _, body, hd, hv, pending, _, m, found⟩ := defn
  let out : Export T v (s.key x.val) body.sig := ⟨hv, m.hom, found⟩
  rcases body.lowers with ⟨spec, general, h⟩ | ⟨no, f, ref⟩
  · obtain ⟨u, j, hdr, src, agrees⟩ := open_body h (Outer.binding eq)
    obtain ⟨a, ys, value⟩ := read (X := bare body.sig) hd body.inhabited
      (fun _ _ _ => Reconstruction.Expression.noForms) hdr agrees (fun _ ok => Meaning.read_plain hd ok src)
    refine ⟨.plain _ hd body.inhabited out a pending spec general, ys, ?_⟩
    apply m.denote.trans
    funext ν ok δ
    exact congrArg (cast (congrArg HOL.Pointed.carrier (body.sig.scheme.body.denote_erase ν δ)))
      (value ν ok δ (fun j => j.elim0)).symm
  · obtain ⟨a⟩ := has_prefix eq f
    obtain ⟨ys, value⟩ := prefixValue a hd body.inhabited
    refine ⟨.forward _ hd body.inhabited out f a pending no, ys, ?_⟩
    exact m.denote.trans ((congrArg _ ref).trans ((f.denote _).trans value.symm))

variable {z : World} {i : Adapter.Constrained.Site z}

theorem qualified (eq : bindingRhs b = some (x, rhs)) (defn : Adapter.Constrained.Defines T i s x.val rhs v) :
    ∃ (g : Binding T s x.val b rhs v z.frame) (ys : g.Forest), g.Matches ys := by
  let _ := Vector.types T
  obtain ⟨_, _, _, body, hd, hv, m, found⟩ := defn
  let out : Export T v (s.key x.val) body.sig.lower := ⟨hv, m.hom, found⟩
  obtain ⟨u, j, hdr, src, agrees⟩ := open_body body.checked.lowers (Outer.binding eq)
  obtain ⟨a, ys, value⟩ := read (w := z.frame) (X := Meaning.Methods body.scope body.sig.needs)
    hd body.inhabited (fun _ _ => Meaning.Methods.value (z.runtimeAt hd)) hdr agrees
    (fun _ ok => Meaning.read_qualified hd (Meaning.qualifiedData i hd) ok src)
  let g := Binding.qualified i body.sig body.scope hd body.inhabited out a
    body.declared body.frozen body.pending body.context
  let trees := fun ns => Trees z.frame ns b.body.val g.family
  refine ⟨g, Eq.ndrec (motive := trees) ys body.context.1, ?_⟩
  have cancel : Eq.ndrec (motive := trees) (Eq.ndrec (motive := trees) ys body.context.1)
    body.context.1.symm = ys := eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq (φ := trees) body.context.1 ys))
  apply (body.sig.dictionaryEquiv _).eq_symm_apply.mpr
  change body.sig.uncurry (out.value v.runtime) = a.qualified hd z.runtime _
  refine Eq.trans ?_ (congrArg (a.qualified hd z.runtime) cancel.symm)
  apply ((congrArg body.sig.uncurry m.denote).trans (body.uncurry_denote hd)).trans
  funext ν ok δ ds
  exact congrArg (cast (congrArg HOL.Pointed.carrier (body.sig.plain.scheme.body.denote_erase ν δ)))
    (value ν ok δ (Adapter.Constrained.supply ν δ [] (fun j => j.elim0) body.sig.needs ds)).symm

end Silmaril.Logic.Lem.Numeric.Source.Whole.Proofs
