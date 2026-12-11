module

public import Silmaril.Logic.Lem.Pattern.Source.Names.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Rows

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Proofs
open Core Linker Reconstruction.Expression Elaboration
open NameRestriction (Safe Allowed Table rowNames)

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps ls : List String} {Γ : Ctx ps.length ls.length} {l : Locals ps.length} {a r : Ty ps.length}
  {R : Resolver M ps.length} {rows : Pattern.Expression.Rows} {ns : Namespace} {rs : Table}

private theorem localRow_eq {b e} (h : localAgrees R ns (.letIn b e)) :
    Shape.localRow ns b = Pattern.Expression.localBinding R b := by
  rcases b with ⟨head,ann,body⟩
  cases head with
  | value => rfl
  | function x qs =>
    simp only [localAgrees, beq_iff_eq] at h
    simp only [Shape.localRow, Pattern.Expression.localBinding, Pattern.Expression.localBindingWith,
      components, List.map_nil, h]

private theorem cast_branch {T : Telescope ps.length} (eq : (⟨_, l.ctx⟩ : Telescope ps.length) = T)
    (u : Term F l.ctx .bool) (v z : Term F l.ctx r) :
    ∃ f x y w, (cast (congrArg (fun ts : Telescope ps.length => Term F ts.2 r) eq)
      (branch R.data u v z)).erase = .app (.app (.app (.global f) x) y) w := by
  cases eq
  exact ⟨_,_,_,_,rfl⟩

private theorem input_rows (s : SameScope l ls Γ) {e src} (h : Input R e src rows)
    (localOK : localAgrees R ns e) (u : Term F l.ctx a) (z : Term F l.ctx r)
    {cs : List (Clause M l a r)}
    (names : List.Forall₂ (fun row c => rowNames ns ls row.1 = (c.pat.scope []).map Prod.fst) rows cs)
    (safe : Safe rs ns ls Γ e (s.outward (compile R.data u z cs).value).erase) :
    ∀ c ∈ cs, ∀ b ∈ c.pat.scope [], Allowed rs b.2 b.1 := by
  apply NameRestriction.input_rows src R.data s u z names
  cases h with
  | cases => exact safe
  | letIn b body =>
    cases cs with
    | nil => cases names
    | cons c more =>
      obtain ⟨f,x,y,w,eq⟩ := cast_branch (R := R) s.types (c.pat.test R.data u)
        (c.pat.feed u (c.pat.close l c.body)) (compile R.data u z more).value
      change (s.outward (compile R.data u z (c :: more)).value).erase = _ at eq
      rw [eq] at safe ⊢
      obtain ⟨_,sites,ok⟩ := safe
      cases sites with
      | letDirect mode _ _ _ => exact (NameRestriction.matrix_not_direct _ _ _ _ mode).elim
      | letCases sub =>
        unfold NameRestriction.localCases at sub
        rw [localRow_eq localOK] at sub
        exact ⟨_,sub,ok⟩

private theorem typed_names (A : Arms R l a rows) (bs : ∀ i, (A.sites r i).Code F)
    (h : rows.all fun row => rowNames ns ls row.1 == Pattern.Expression.namesWith (R.bindsName l) row.1) :
    List.Forall₂ (fun row c => rowNames ns ls row.1 = (c.pat.scope []).map Prod.fst) rows (A.clauses bs) :=
  ((aligned A bs).names_iff _).mpr (fun row mem => eq_of_beq (List.all_eq_true.mp h row mem))

private theorem named_of_rows (A : Arms R l a rows) (bs : ∀ i, (A.sites r i).Code F)
    (ok : ∀ c ∈ A.clauses bs, ∀ b ∈ c.pat.scope [], Allowed rs b.2 b.1) : A.Named rs :=
  fun i => ok (A.clause bs i) (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem named_of_safe (L : Includes M Lists.model) {q : Site ps} {n} {qs : Fin n → Site ps}
    (tag : Form R q qs) (bs : ∀ i, (qs i).Code F) (h : tag.agrees ns)
    (safe : Safe rs ns q.locals q.ctx q.node (code L tag bs).erase) : tag.Named rs := by
  cases tag with
  | @input ls Γ e src rows l a r s input A =>
    let ys : ∀ i, (A.sites r i).Code F := fun i => bs i.succ
    let u := (scope l).property.inward (bs 0)
    obtain ⟨head,names⟩ := Bool.and_eq_true_iff.mp h
    have hn := typed_names A ys names
    apply named_of_rows A ys
    change Safe rs ns ls Γ e (s.outward (Partial.atInput R L u (A.clauses ys))).erase at safe
    unfold Partial.atInput compileTotal? at safe
    split at safe <;> exact input_rows s input head u _ hn safe
  | @function ls Γ e k rows l r s ts hf A =>
    apply named_of_rows A bs
    have hn := typed_names A bs h
    change Safe rs ns ls Γ e (s.outward (functionCode R L ts (A.clauses bs))).erase at safe
    unfold functionCode at safe
    split at safe <;>
      exact NameRestriction.parameter_rows R.data s hf (Pattern.Expression.currier R.data r ts) _ hn safe

theorem named_iff (A : Arms R l a rows) :
    A.Named rs ↔ ∀ i, ∀ o ∈ (A.pat i).occurrences, Allowed rs o.type o.name := by
  simp only [Arms.Named, ← Pat.occurrences_scope, List.forall_mem_map]

private theorem allowed_entries {δ : TyEnv ps.length} {x : Val δ a}
    {os : List (BindingAt F a)} {es : List (Entry (I := D) δ)}
    (law : List.Forall₂ (BindingAt.Exact M δ x) os es)
    (ok : ∀ o ∈ os, Allowed rs o.type o.name) :
    ∀ b ∈ es, Allowed rs b.2.1 b.1 := by
  induction law with
  | nil => simp
  | cons eq _ ih =>
    obtain ⟨_,rfl,_⟩ := eq
    rw [List.forall_mem_cons] at ok ⊢
    exact ⟨ok.1, ih ok.2⟩

theorem named_bindings (A : Arms R l a rows) (ok : A.Named rs)
    {δ : TyEnv ps.length} {ρ : Env δ l.ctx} {x : Val δ a} {i σ} (hit : A.Priority δ ρ x i σ) :
    ∃ es, ((A.pat i).scope l).entries δ σ = es ++ l.entries δ ρ ∧
      List.Forall₂ (BindingAt.Exact M δ x) (A.pat i).occurrences es ∧
      (∀ b ∈ es, Allowed rs b.2.1 b.1) ∧
      (A.pat i).occurrences.map BindingAt.name = Pattern.Expression.namesWith (R.bindsName l) (rows.get i).1 := by
  obtain ⟨⟨es,eq,law⟩,names⟩ := A.binds hit
  exact ⟨es,eq,law,allowed_entries law ((named_iff A).mp ok i),names⟩

end Silmaril.Logic.Lem.Pattern.Source.Proofs
