module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Definition
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Opening
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Symbolic

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
open Elaboration (Namespace Frame World Scope bindingRhs)
open Whole (Header OpenTerm Operand Trees Populated Outer Export Binding Prefix bare)
variable {T : Core.TypeModel} {w v : Frame} {ns : Namespace} {sig : Signature}
  {initial : Locals sig} {raw e : Surface.ExprNode} {X : DomainForms sig}
  {t : Expr w.frag sig.scheme.ranges (ctx initial) sig.scheme.body}

private theorem unwrap (M : Incoming w) {ν : Assignment sig.params.sizes.length}
    {ok : Satisfies sig.scheme.ranges ν} {u : OpenTerm w.frag sig} {a}
    (h : Header ns raw u.locals u.type initial e a) :
    payloads w M ν ok (h.wrap u.term) → payloads w M ν ok u.term := by
  induction h with
  | raw => exact id
  | typed _ _ ih | convert _ _ ih | lam _ _ _ ih => exact ih
  | capture c _ _ _ ih => exact fun p => ih (Meaning.Proofs.close_payloads M c _ _ p.2)

private theorem unabstract (M : Incoming w) {ν : Assignment sig.params.sizes.length}
    {ok : Satisfies sig.scheme.ranges ν} (ls : Locals sig) (a : sig.params.Ty) (ds : Adapter.Constrained.Needs sig)
    (t : Expr w.frag sig.scheme.ranges (ctx (Adapter.Constrained.locals ls ds)) a) :
    payloads w M ν ok (Adapter.Constrained.abstract ls a ds t) → payloads w M ν ok t := by
  induction ds generalizing ls with
  | nil => exact id
  | cons p ps ih => exact ih _ t

theorem operand (hd : w.types = Vector.types T) (inh : Populated sig) {P : Incoming w → Prop}
    (μ : Incoming w → ∀ ν ok, Meanings (Vector.types T) (X ν ok)) {u : OpenTerm w.frag sig}
    (h : Header ns raw u.locals u.type initial e sig.scheme.body)
    (exactTerm : h.wrap u.term = t) (close : h.Agrees (u := u) t)
    (body : ∀ ν ok, Reads hd ns ok P (fun M => μ M ν ok) u.locals raw u.term) :
    ∃ (a : Operand ns sig initial raw e) (ys : Trees w ns raw (a.family w inh X)),
      ∀ M, P M → ∀ ν ok, payloads w M ν ok t → ∀ δ ρ,
        a.value hd M (μ M) ys ν ok δ ρ = t.eval (atModel hd M) ν ok δ ρ := by
  let _ := Vector.types T
  refine ⟨⟨u.locals, u.type, h⟩, fun i => (body i.val i.property).choose, ?_⟩
  intro M valid ν ok inputs δ ρ
  have use := unwrap M h (exactTerm.symm ▸ inputs)
  exact (congrArg (fun f => h.close ν ok δ f ρ) (funext ((body ν ok).choose_spec M valid use δ))).trans
    (close T _ ν ok δ ρ)

variable {b : Surface.Binding Surface.Expr} {x : Surface.Name} {rhs : Surface.Expr} {s : Scope}

private theorem prefixValue {qs} {f : Adapter.Forward w ns e sig} (a : Prefix f qs raw)
    (hd : w.types = Vector.types T) (inh : Populated sig) :
    ∃ ys : Trees w ns raw (a.family inh), ∀ N, a.value hd N ys = f.family.denote (atModel hd N) := by
  let _ := Vector.types T
  refine ⟨fun _ => .form .applied (fun i => i.elim0), fun N => ?_⟩
  funext ν ok δ
  let M := atModel hd N
  have h := a.recloses ν M ok δ
  have endval : Eq.ndrec (motive := Core.Val δ)
      (Core.Curried.curry δ _ _ (a.meaning ν M ok δ .applied (fun j => j.elim0))) (a.arrow_at ν).symm =
      M _ (f.family.symbol ν ok) δ := by
    rw [h]; exact eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _))
  exact congrArg (cast (congrArg HOL.Pointed.carrier (sig.scheme.body.denote_erase ν δ))) endval

theorem plain (eq : bindingRhs b = some (x, rhs)) (defn : Adapter.Defines T w s x.val rhs v) :
    Nonempty (Definition T s x.val b rhs v w) := by
  let _ := Vector.types T
  obtain ⟨_, _, _, body, hd, hv, pending, _, m, found⟩ := defn
  let out : Export T v (s.key x.val) body.sig := ⟨hv, m.hom, found⟩
  rcases body.lowers with ⟨spec, general, h⟩ | ⟨no, f, ref⟩
  · obtain ⟨u, j, hdr, src, exactTerm, close⟩ := Whole.open_body_eq h (Outer.binding eq)
    obtain ⟨a, ys, val⟩ := operand (X := bare body.sig) hd body.inhabited
      (fun _ _ _ _ => Reconstruction.Expression.noForms) hdr exactTerm close (fun _ ok => read_plain hd ok src)
    let g := Binding.plain _ hd body.inhabited out a pending spec general
    have agree (M : Incoming w) (inputs : ∀ ν ok, payloads w M ν ok body.term) :
        g.value ys M = body.sig.scheme.denote (atModel hd M) body.term := by
      funext ν ok δ
      exact congrArg (cast (congrArg HOL.Pointed.carrier (body.sig.scheme.body.denote_erase ν δ)))
        (val M trivial ν ok (inputs ν ok) δ (fun j => j.elim0))
    exact ⟨g, ys, body.term, .plain body,
      m.denote.trans (agree w.runtime (fun ν ok => runtime_payloads ν ok _)).symm, fun M _ => agree M⟩
  · obtain ⟨a⟩ := Whole.has_prefix eq f
    obtain ⟨ys, val⟩ := prefixValue a hd body.inhabited
    let g := Binding.forward _ hd body.inhabited out f a pending no
    have agree (M : Incoming w) : g.value ys M = body.sig.scheme.denote (atModel hd M) body.term :=
      (val M).trans ((f.denote _).symm.trans (congrArg _ ref.symm))
    exact ⟨g, ys, body.term, .plain body, m.denote.trans (agree w.runtime).symm, fun M _ _ => agree M⟩

variable {z : World} {i : Adapter.Constrained.Site z}

theorem qualified (eq : bindingRhs b = some (x, rhs)) (defn : Adapter.Constrained.Defines T i s x.val rhs v) :
    Nonempty (Definition T s x.val b rhs v z.frame) := by
  let _ := Vector.types T
  obtain ⟨_, _, _, body, hd, hv, m, found⟩ := defn
  let out : Export T v (s.key x.val) body.sig.lower := ⟨hv, m.hom, found⟩
  obtain ⟨u, j, hdr, src, exactTerm, close⟩ := Whole.open_body_eq body.checked.lowers (Outer.binding eq)
  obtain ⟨a, ys, val⟩ := operand (w := z.frame) (X := Methods (s := body.sig.plain) body.scope body.sig.needs)
    hd body.inhabited (fun M _ _ => Methods.value (atModel (w := z.frame) hd M)) hdr exactTerm close
    (fun _ ok => read_qualified hd ok src)
  let g := Binding.qualified i body.sig body.scope hd body.inhabited out a
    body.declared body.frozen body.pending body.context
  let trees := fun ns => Trees z.frame ns b.body.val g.family
  let forest := Eq.ndrec (motive := trees) ys body.context.1
  have cancel : Eq.ndrec (motive := trees) forest body.context.1.symm = ys :=
    eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq (φ := trees) body.context.1 ys))
  have agree (M : Incoming z.frame) (valid : data z.frame M)
      (inputs : ∀ ν ok, payloads z.frame M ν ok body.term) :
      g.value forest M = body.sig.lower.scheme.denote (atModel (w := z.frame) hd M) body.term := by
    let N := atModel (w := z.frame) hd M
    apply (body.sig.dictionaryEquiv _).symm_apply_eq.mpr
    change a.qualified hd M _ = body.sig.uncurry (body.sig.lower.scheme.denote N body.term)
    refine (congrArg (a.qualified hd M) cancel).trans ?_
    funext ν ok δ ds
    simp only [Adapter.Constrained.Signature.uncurry, Scheme.denote, Equiv.symm_apply_apply]
    have use := unabstract M [] _ body.sig.needs body.checked.term (inputs ν ok)
    exact congrArg (cast (congrArg HOL.Pointed.carrier (body.sig.plain.scheme.body.denote_erase ν δ)))
      ((val M valid ν ok use δ _).trans
        (Adapter.Constrained.eval_abstract N ν ok δ [] (fun j => j.elim0) _ body.sig.needs body.checked.term ds).symm)
  have ref := agree z.runtime (z.dataLaw (by simp [i.enabled])) (fun ν ok => runtime_payloads ν ok _)
  exact ⟨g, forest, body.term, .qualified body, m.denote.trans ref.symm, agree⟩

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
