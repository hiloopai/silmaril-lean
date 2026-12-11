module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Defs

/-! # Locality and composition of typed external operation requests -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Proofs
open Core Elaboration Reconstruction Expression
variable {t : Surface.Target} {p : Standard.Prepared t} {w : World} {ns : Namespace} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}
  {K L : Operations w.types} {σ : Fin ps.length → Ty 0}

theorem local_value (u : Template p w ns ps ls Γ e a)
    (h : Supplied K t σ u.needs) (g : Supplied L t σ u.needs)
    (agrees : ∀ x ∈ u.needs, K t x.1 (x.2.subst σ) = L t x.1 (x.2.subst σ)) :
    u.value K σ h = u.value L σ g := by
  have eq : @meaning _ p w ns ps K σ _ h = @meaning _ p w ns ps L σ _ g := by
    funext q n qs tag cs
    cases tag with
    | token mem =>
      have key := agrees _ mem
      simp only [meaning, lookup, key]
    | source | restricted | itself => rfl
  unfold Template.value
  rw [eq]

theorem extend (u : Template p w ns ps ls Γ e a) {more : Needs ps.length}
    (inc : u.needs ⊆ more) (h : Supplied K t σ more) (g : Supplied K t σ u.needs) :
    letI := w.types
    (u.tree.mapForms (Form.extend inc)).denote w.runtime (environment w.types σ) (meaning K σ h) =
      u.value K σ g := by
  let _ := w.types
  rw [Tree.denote_mapForms]
  have eq : @Handler.pull _ _ _ _ (Form.extend (p := p) (w := w) (ns := ns) inc) (meaning K σ h) =
      @meaning _ p w ns ps K σ _ g := by
    funext q n qs tag cs
    cases tag <;> rfl
  rw [eq]; rfl

theorem call (u : Template p w ns ps ls Γ e a)
    (on : w.rules.isSome) (h : Supplied K t σ u.needs)
    (code : Handler (Form p w ns ps u.needs) (Site.Code w.frag))
    (ok : Condition (Form p w ns ps u.needs) w.frag) (ready : u.tree.Meets code ok)
    (body : Term w.frag Γ a) (eq : (beta (u.tree.emit code)).erase = (beta body).erase)
    {m} {Δ : Ctx ps.length m} (actuals : Inline.Sub w.frag Γ Δ) :
    letI := w.types
    let δ := environment w.types σ
    Realizes w.runtime δ code ok (meaning K σ h) → ∀ ρ : Env δ Δ,
      u.value K σ h (fun i => (actuals i).eval w.runtime δ ρ) =
        (Inline.subst actuals body).eval w.runtime δ ρ := by
  let _ := w.types
  intro δ law ρ
  rw [Inline.eval_subst]
  let env := fun i => (actuals i).eval w.runtime δ ρ
  have eval := u.tree.eval_emit (w.dataLaw on) (w.listsLaw on) law ready
  exact (congrFun eval.symm env).trans ((eval_beta _ δ env _).symm.trans
    ((congrArg (fun t : Term w.frag Γ a => t.eval w.runtime δ env) (Term.erase_injective eq)).trans
      (eval_beta _ δ env _)))

theorem size_value {D : TypeModel} {δ : TyEnv 1} {n : Nat} (hd : w.types = D)
    (c : w.frag.Const Library.Word.Symbol.nativeSize.scheme)
    (h : w.runtimeAt hd _ c δ = n) : w.runtime _ c δ = n := by cases hd; exact h

theorem supplied (r : Size) (τ : Fin 1 → Ty 0) (P : Library.Word.Profile) (ok : r.printed t) :
    Supplied (Size.table P w.types) t τ (r.body p w ns).needs := by
  obtain ⟨op, witness⟩ := r.entries (D := w.types) P τ ok
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact Option.isSome_iff_exists.mpr ⟨_, op⟩
  · cases List.mem_singleton.mp mem; exact witness

namespace Unsigned
open Core Elaboration Printers.Unsigned
variable {w : World} {p : Standard.Prepared .isabelle} {ns : Namespace}
  (u : Unsigned) {x y : String} (slots : u.Slots x y)
  {K : Operations w.types} {o : Library.Word.Shift} {repr : Value w.types ≃ BitVec 32}

theorem value (eqs : Equations repr o K u.text) (h : Supplied K .isabelle Fin.elim0 u.needs)
    (ρ : Fin 2 → Value w.types) :
    repr ((u.body p w ns slots).value (ps := []) K Fin.elim0 h ρ) =
      o.run (repr (ρ 0)) (repr (ρ 1)).toNat := by
  change repr (((lookup K .isabelle Fin.elim0 "" infixHead).get _) (ρ 0)
    ((lookup K .isabelle Fin.elim0 u.text shift).get _)
    (((lookup K .isabelle Fin.elim0 "unat" (word.arr .nat)).get _) (ρ 1))) = _
  rw [Option.get_of_eq_some _ eqs.empty, Option.get_of_eq_some _ eqs.op, Option.get_of_eq_some _ eqs.count]
  exact repr.apply_symm_apply _

end Unsigned

end Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Proofs
