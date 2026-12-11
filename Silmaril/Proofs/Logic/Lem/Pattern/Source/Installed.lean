module

public import Silmaril.Logic.Lem.Pattern.Source.Thms
import Silmaril.Logic.Lem.Datatype.Operators.Transport
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Rows
import Silmaril.Proofs.Logic.Lem.Pattern.Source.License

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Proofs
open Core Linker Reconstruction.Expression Elaboration
open Pattern.Expression (Rows packed pack)
variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps ls : List String} {Γ : Ctx ps.length ls.length} {l : Locals ps.length} {a r : Ty ps.length}
  {R : Resolver M ps.length} {rows : Rows}

private theorem unalign {cs : List (Clause M l a r)} (h : Aligned R rows cs)
    (ne : rows ≠ []) (ar : TupleArity.Consistent rows.arities) :
    ∃ (A : Arms R l a rows) (ys : ∀ i, (A.sites r i).Code F), A.clauses ys = cs := by
  let get (i : Fin rows.length) := cs.get (Fin.cast h.1 i)
  have resolved (i : Fin rows.length) :
      R.resolve l (rows.get i).1 a = .ok ⟨(get i).pat,(get i).linear⟩ := by
    obtain ⟨p,x,atRow,hp⟩ := h.2 i.val (get i) (List.getElem?_eq_getElem (Fin.cast h.1 i).isLt)
    rw [List.getElem?_eq_getElem i.isLt] at atRow
    rw [List.get_eq_getElem, Option.some.inj atRow]
    exact hp
  let A : Arms R l a rows := ⟨fun i => (get i).pat, fun i => (get i).linear, resolved, ar, ne⟩
  let ys : ∀ i, (A.sites r i).Code F := fun i => (scope _).property.outward (get i).body
  refine ⟨A,ys,List.ext_getElem (by simpa [Arms.clauses] using h.1) ?_⟩
  intro j hj hk
  simp only [Arms.clauses, List.getElem_ofFn, Arms.clause, ys, A, SameScope.in_out]
  rfl

variable {q : Site ps}

private def Observed (R : Resolver M ps.length) (t : q.Code F) {n} (step : Fin n → Premise F ps) : Prop :=
  ∃ tag : Form R q (fun i => site (step i)), strict tag (fun i => (step i).term) ∧
    ∀ δ, t.eval M δ = meaning δ tag (fun i => (step i).term.eval M δ)

private theorem on_premises {t : q.Code F} {n} {qs : Fin n → Site ps}
    (tag : Form R q qs) (ys : ∀ i, (qs i).Code F) (ok : strict tag ys)
    (law : ∀ δ, t.eval M δ = meaning δ tag (fun i => (ys i).eval M δ)) :
    Observed (q := q) R t (premises qs ys).get := by
  let jobs : Fin n → Premise F ps := fun i => premise (qs i) (ys i)
  have h : Observed (q := q) R t jobs := ⟨tag,ok,law⟩
  have eq : (⟨_,(List.ofFn jobs).get⟩ : Σ k, Fin k → Premise F ps) = ⟨n,jobs⟩ := by
    apply Sigma.ext List.length_ofFn
    exact (Fin.heq_fun_iff List.length_ofFn).mpr (by intro i; simp)
  exact Eq.mpr (congrArg (fun v => Observed (q := q) R t v.2) eq) h

private theorem observed (s : SameScope l ls Γ) {e : Surface.ExprNode} {t : Term F l.ctx r}
    {cs : List (Premise F ps)} (h : Denotes R l e t cs) :
    Observed (q := ⟨ls,Γ,e,r⟩) R (s.outward t) cs.get := by
  cases h with
  | @input src rows a _ u cs _ srcEq align cover win ar =>
    have ne : rows ≠ [] := by
      cases srcEq
      · intro he
        exact Covers.ne_nil cover (List.eq_nil_of_length_eq_zero (by rw [← align.1, he]; rfl))
      · exact List.cons_ne_nil _ _
    obtain ⟨A,ys,rfl⟩ := unalign align ne ar
    let xs : ∀ i, Site.Code F (Fin.cons (α := fun _ => Site ps) (atScope l src a) (A.sites r) i) :=
      Fin.cases ((scope l).property.outward u) ys
    have ip : premises (Fin.cons (atScope l src a) (A.sites r)) xs =
        child l src u :: bodies rows (A.clauses ys) := by
      rw [input_premises]
      change child l src ((scope l).property.inward ((scope l).property.outward u)) :: _ = _
      rw [SameScope.in_out]
      rfl
    have iv δ ρ : (xs 0).eval M δ (toScope (scope _).property δ ρ) = u.eval M δ ρ := by
      erw [← child_eval src]
      change ((scope l).property.inward ((scope l).property.outward u)).eval M δ ρ = _
      rw [SameScope.in_out]
    rw [← ip]
    refine on_premises (.input s srcEq A) xs ?_ ?_
    · cases srcEq
      · exact (A.exhaustive_iff ys).mpr cover
      · intro δ ρ
        rw [iv]
        exact (hits A ys).mpr (cover δ ρ)
    · intro δ
      funext ρ
      change (s.outward t).eval M δ ρ = A.select δ (fun i => (ys i).eval M δ)
        (s.env δ ρ) ((xs 0).eval M δ (toScope (scope _).property δ (s.env δ ρ))) _
      rw [iv, ← s.eval_inward, s.in_out]
      exact returns A ys (.inl (win δ (s.env δ ρ)))
  | @function k rows r ts cs t srcEq align cover win ar =>
    have ne : rows ≠ [] := fun he =>
      cover.ne_nil (List.eq_nil_of_length_eq_zero (by rw [← align.1, he]; rfl))
    obtain ⟨A,ys,rfl⟩ := unalign align ne ar
    rw [bodies_eq A ys]
    refine on_premises (.function s ts srcEq A) ys ((A.exhaustive_iff ys).mpr cover) ?_
    intro δ
    funext ρ
    rw [← s.eval_inward, s.in_out, ← Datatype.curry_uncurry δ ts r (t.eval M δ (s.env δ ρ))]
    unfold meaning
    apply congrArg (Curried.curry δ ts r)
    funext xs
    exact returns A ys (.inl (win δ (s.env δ ρ) xs))

theorem installed {G} {N : Model G} (f : Includes N M) (s : SameScope l ls Γ)
    {e : Surface.ExprNode} {t : Term F Γ r} {cs : List (Premise F ps)}
    (h : Denotes R l e (s.inward t) cs) :
    ∃ tag : Form R ⟨ls,Γ,e,r⟩ (fun i => site (cs.get i)), strict tag (fun i => (cs.get i).term) ∧
      ∀ δ (children : ∀ i, (site (cs.get i)).Value δ),
        (∀ i, children i = ((cs.get i).term.map f.hom).eval N δ) →
        (t.map f.hom).eval N δ = meaning δ tag children := by
  obtain ⟨tag,ok,eq⟩ := observed s h
  refine ⟨tag,ok,fun δ children agree => ?_⟩
  rw [s.out_in] at eq
  rw [show (t.map f.hom).eval N δ = t.eval M δ from funext (fun ρ => f.eval δ t ρ), eq δ]
  apply congrArg (meaning δ tag)
  funext i
  rw [agree]
  funext ρ
  rw [Term.eval_map, f.agrees]

theorem origin {P : Profile} {v : World} {ns : Namespace} {e : Surface.ExprNode} {t : Term v.frag Γ r}
    (h : Linker.Origin P v ns ps ls Γ e r t.erase) :
    ∃ (w : World) (f : Extension w v) (lib : Imports w.frame) (ev : P.Evidence w.frame)
      (cs : List (Premise w.frag ps))
      (tag : Form (P.resolver ev lib ns ps) ⟨ls,Γ,e,r⟩ (fun i => site (cs.get i))),
      strict tag (fun i => (cs.get i).term) ∧
      (∀ c ∈ cs, (site c).Lowered v ns (c.term.map f.hom)) ∧
      (letI := w.types
       ∀ δ (children : ∀ i, (site (cs.get i)).Value δ),
         (∀ i, children i = ((cs.get i).term.map f.hom).eval (v.runtimeAt f.types_eq) δ) →
         t.eval (v.runtimeAt f.types_eq) δ = meaning δ tag children) := by
  obtain ⟨w,f,b,cs,eq,⟨lib,ev,l,s,ok⟩,lowered⟩ := h
  let _ := w.types
  obtain ⟨tag,strict,law⟩ := installed (N := v.runtimeAt f.types_eq) ⟨f.hom, f.runtime_reduct⟩ s ok
  rw [Term.erase_injective eq]
  exact ⟨w,f,lib,ev,cs,tag,strict,lowered,law⟩

end Silmaril.Logic.Lem.Pattern.Source.Proofs
