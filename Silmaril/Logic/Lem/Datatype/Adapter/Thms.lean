module

public import Silmaril.Logic.Lem.Datatype.Adapter.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Datatype guarantees after further linked files -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration
variable (P : Prepared)

theorem Prepared.advance_agrees (s : Scope) (k : Key) (ds : List Surface.TypeDef)
    (b : Source.Batch s.path (environment P.ledger s.visible ds) ds) :
    Agrees P.ledger.heads (P.advance s k ds b).types P.types :=
  fun c hc => b.checked.agrees P.types c (Source.Groups.heads b.declared hc)

/-- Clients can add new interpretations before startup, provided all
previously protected interpretations stay the same. -/
@[expose] def Prepared.rebase (D : TypeModel) (same : Agrees P.ledger.heads D P.types) : Prepared :=
  { P with
    types := D
    realizes := fun g mem =>
      (P.realizes g mem).congr (fun c hc => same c (P.covers g mem (List.mem_append_right _ hc)))
        (fun i => same _ (P.covers g mem (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))) }

variable {P} {w v : World} (e : Extension w v) {H : Header} {G : Group H}

/-- A public constructor retains both its canonical identity and its
runtime equation through the extension of any number of files. -/
theorem Exposes.after {h : G.Realizes w.types} {i : H.Index} {c : G.Tag i} {name : String}
    (hc : Exposes w.frame h i c name) :
    letI := w.types
    ∃ z : v.frag.Const (scheme G i c), v.lookup (H.modulePath ++ [name]) = some ⟨_, z⟩ ∧
      ∀ δ xs, Curried.uncurry δ _ _ (v.runtimeAt e.types_eq _ z δ) xs = h.make anchor δ i c xs := by
  obtain ⟨z, k, eq⟩ := hc
  refine ⟨e.hom _ z, e.lookup k, fun δ xs => ?_⟩
  exact (congrArg (fun (M : @Model w.types w.frag) => @Curried.uncurry _ w.types δ _ _ _ (M _ z δ) xs)
    e.runtime_reduct).trans (eq δ xs)

/-- Transport the entire family through any subsequent file extensions.
The specialization at each width still computes the tagged introduction. -/
theorem family_after {D : TypeModel} (hd : w.types = D) (h : G.Realizes D)
    (f : Pattern.Includes (w.runtimeAt hd) h.model) (i : H.Index) (c : G.Tag i)
    (ν : Sizes H.lengths) (ok : Numeric.Satisfies (G.ctorScheme i c).ranges ν) (δ : TyEnv H.params) :
    HEq ((v.runtimeAt (e.types_eq.trans hd)) _
      ((((G.ctorFamily i c).map f.hom).map e.hom).symbol ν ok) δ)
      (Curried.curry δ _ _ (h.make ν δ i c)) := by
  let g := e.includes hd f
  exact (heq_of_eq ((G.ctorFamily i c).eval_map g.hom _ _ g.agrees ν ok δ)).trans
    (G.ctorFamily_eval i c h ν ok δ)

variable {ps ls : List String} {Γ : Ctx ps.length ls.length} {ns : Namespace} {fs : Fields}
  {R : Record P w.types ps.length} {base : Option (Child w.frag Γ R.branch.self)}

theorem Inputs.observe_after (xs : Inputs R ns fs base)
    (f : @Pattern.Includes w.types _ _ w.runtime R.branch.law.model)
    (δ : TyEnv ps.length) (ρ : @Env _ _ w.types δ Γ) (j : R.branch.Slot) :
    letI := w.types
    R.branch.project δ (((xs.emit f).map e.hom).eval (v.runtimeAt e.types_eq) δ ρ) j =
      (xs.slots j).meaning w.runtime δ ρ := by
  let _ := w.types
  rw [Term.eval_map, e.runtime_reduct]
  exact xs.observe f δ ρ j

end Silmaril.Logic.Lem.Datatype.Adapter
