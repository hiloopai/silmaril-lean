module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Defs
public import Silmaril.Logic.Lem.Sugar.Operators.Thms
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter

public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Proofs
open Core Elaboration Library.Collections

section
variable {D : TypeModel} {F : Fragment} {M : @Model D F}
  (i : Inputs M) (δ : TyEnv 1) (h : Carriers D) (off : Op.fold.Value D)

private theorem callback (insert : M _ i.insert δ = lift .insert h.insert δ)
    (ρ : Env δ ctx) (x : Val δ elt) (k : Val δ xsTy) :
    (step i).eval M δ ρ x k = if (show Bool from ρ 1 x) then h.insert δ x k else k := by
  let env := (ρ.push (a := elt) x).push (a := xsTy) k
  have ins : (insertOp i).eval M δ env = M _ i.insert δ :=
    eq_of_heq (Ref.eval_term ⟨_, i.insert, Ty.param⟩ (Ty.subst_id _) M δ env)
  change (Pattern.branch (Γ := inner) (r := xsTy) i.logic.data (.app (a := elt) (.var 3) (.var 1))
    (lem_app% (insertOp i) [.var 4, .var 1, .var 0]) (.var 0)).eval M δ env = _
  erw [eval_branch]
  change (if (show Bool from ρ 1 x) then (insertOp i).eval M δ env (ρ 2) x k else k) = _
  erw [ins, insert]
  rfl

theorem body_eq (insert : M _ i.insert δ = lift .insert h.insert δ)
    (fold : M _ i.fold (params (D := D) δ) = h.fold off (params (D := D) δ)) :
    (body i).value M δ = filter h off δ := by
  funext d f xs
  let ρ : Env δ ctx := (((show Env δ Fin.elim0 from fun j => j.elim0).push (a := .bool) d).push
    (a := testTy) f).push (a := xsTy) xs
  have fo : (foldOp i).eval M δ ρ = M _ i.fold (params (D := D) δ) :=
    eq_of_heq (Ref.eval_term ⟨_, i.fold, args⟩ rfl M δ ρ)
  have st : (step i).eval M δ ρ = fun x k => if (show Bool from f x) then h.insert δ x k else k :=
    funext fun x => funext fun k => callback i δ h insert ρ x k
  change (foldOp i).eval M δ ρ ((step i).eval M δ ρ) xs
    ((i.codec.write (a := elt)).eval M δ ρ (fun _ => false)) = _
  erw [fo, fold, st, Sugar.Sets.Codec.write_eq]
  rfl

private theorem accumulate (f : (δ 0).carrier → Bool) (xs : List (δ 0).carrier)
    (z : Val δ xsTy) (y : (δ 0).carrier) :
    y ∈ h.elts δ elt (xs.foldr (fun x k => if f x then h.insert δ x k else k) z) ↔
      (y ∈ xs ∧ f y = true) ∨ y ∈ h.elts δ elt z := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons]
    by_cases yes : f x = true
    · erw [ite_eq_left yes, Carriers.insert_eq, Set.mem_union, Set.mem_singleton_iff, ih, List.mem_cons]
      grind
    · erw [ite_eq_right yes, ih, List.mem_cons]
      grind

theorem mem (d : Bool) (f : (δ 0).carrier → Bool) (xs : Val δ xsTy)
    (fin : (h.elts δ elt xs).Finite) (y : (δ 0).carrier) :
    y ∈ h.elts δ elt (filter h off δ d f xs) ↔ y ∈ h.elts δ elt xs ∧ f y = true := by
  let g := fun x k => if f x then h.insert δ x k else k
  let z := (h.pred δ elt).symm (fun _ => false)
  obtain ⟨ws, enum, eq⟩ := h.fold_spec off (params (D := D) δ) g xs fin z
  have ok : y ∈ ws ↔ y ∈ h.elts δ elt xs := enum.2 y
  have empty : y ∉ h.elts δ elt z := by
    simp only [z, Carriers.elts, Equiv.apply_symm_apply]
    exact Bool.false_ne_true
  change y ∈ h.elts δ elt (h.fold off (params (D := D) δ) g xs z) ↔ _
  erw [← eq, accumulate δ h f, ok]
  simp only [empty, or_false]

end

variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {fs : List Surface.File} {b : DevelopmentWith r p.types fs}

private theorem meaning {o : Op} (a : Installed p b o) {f : o.Value p.types}
    (ok : Realized o f b.world.frame) (δ : TyEnv o.profile.plain.arity) :
    a.ref.apply δ = @lift p.types o f δ := by
  obtain ⟨_, c, found, law⟩ := ok
  have e := a.ref.found.symm.trans ((congrArg b.world.lookup a.canonical).trans found)
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj e)).2
  exact law δ

theorem exported (c : Verified p inc b) (imports : Client.Schemas.Imports p b) :
    ∃ off, p.collections?.bind (fun m => m.off p.types .fold) = some off ∧
      ∀ δ, c.code.ref.apply δ = filter p.carriers off δ := by
  obtain ⟨ff, hf, ef⟩ := imports .fold (by decide) c.fold.job
  obtain ⟨fi, hi, ei⟩ := imports .insert (by decide) c.insert.job
  cases hm : p.collections? with
  | none => rw [p.collections_none hm] at hf; cases hf
  | some m =>
    rw [p.collections_eq hm] at hf hi
    change (m.off p.types .fold).map p.carriers.fold = some ff at hf
    obtain ⟨off, hoff, rfl⟩ := Option.map_eq_some_iff.mp hf
    have same : p.carriers.insert = fi := Option.some.inj hi
    subst fi
    refine ⟨off, hoff, fun δ => ?_⟩
    let _ := p.types
    erw [← c.code.ref.saved_eq c.code.saved δ, congrFun (c.code.agrees _ _) δ]
    exact body_eq _ δ p.carriers off (meaning c.insert ei δ) (meaning c.fold ef _)

private theorem importsOver {extra : Supply p.types}
    (same : ∀ o, o ≠ .ordered → extra o = p.collections o)
    (decl : ∀ w s l x a ty pub v, r.declaration w s ⟨l, .spec x a ty⟩ pub v →
      p.rules.declaration w s ⟨l, .spec x a ty⟩ pub v ∨ Declaration extra t w s ⟨l, .spec x a ty⟩ pub v)
    (step : ∀ w s d pub v cs, r.declarationStep w s d pub v cs → p.rules.declarationStep w s d pub v cs) :
    Client.Schemas.Imports p b := by
  intro o ne has
  obtain ⟨j, mem, found⟩ := List.any_eq_true.mp has
  unfold Client.installs at found
  split at found
  · obtain ⟨hk, rfl⟩ := of_decide_eq_true found
    obtain ⟨w, i, tail, _⟩ := b.installed mem
    have hr := (i.extension.comp tail).rules_eq.symm.trans b.files.extension.rules_eq
    obtain ⟨_, reg, proven⟩ := i.justified
    cases Option.some.inj (reg.symm.trans hr)
    rcases proven with std | ⟨cs, st, _⟩
    · rcases decl _ _ _ _ _ _ _ _ std with selected | supplement
      · obtain ⟨_, f, _, eq, ok⟩ := named (p.collectionSpec hk (.inl selected)) hk
        exact ⟨f, eq, ok.map tail⟩
      · obtain ⟨_, f, _, eq, ok⟩ := named supplement hk
        exact ⟨f, (same o ne).symm.trans eq, ok.map tail⟩
    · obtain ⟨_, f, _, eq, ok⟩ := named (p.collectionSpec hk (.inr ⟨cs, step _ _ _ _ _ _ st⟩)) hk
      exact ⟨f, eq, ok.map tail⟩
  · cases found

open Library.Lists in
theorem imports (p : Standard.Prepared t)
    (b : DevelopmentWith ((Unfoldr.rules t).union p.pointRules rfl) p.types fs) : Client.Schemas.Imports p b := by
  apply importsOver (extra := p.collections) (fun _ _ => rfl)
  · rintro _ _ _ _ _ _ _ _ (⟨_, no, _⟩ | std)
    · cases no
    · exact .inl std
  · rintro _ _ _ _ _ _ (no | std)
    · exact no.elim
    · exact std

open Library.Lists in
theorem orderedImports (p : Standard.Prepared .hol) (arb : Ordered.Arbitrary)
    (b : DevelopmentWith ((Unfoldr.rules .hol).union (Pattern.Partial.rules p.patterns (Ordered.policy p arb)) rfl)
      p.types fs) : Client.Schemas.Imports p b := by
  apply importsOver (fun _ h => Ordered.unchanged p arb h)
  · rintro _ _ _ _ _ _ _ _ (⟨_, no, _⟩ | c | std)
    · cases no
    · exact .inr c
    · exact .inl std
  · rintro _ _ _ _ _ _ (no | no | std)
    · exact no.elim
    · exact no.elim
    · exact std

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Proofs
