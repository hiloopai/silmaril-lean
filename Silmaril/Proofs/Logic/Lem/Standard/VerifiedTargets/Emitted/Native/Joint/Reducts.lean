module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Thms

/-! # Extending interpretations along families of signature maps -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Joint.Proofs
open Core
open Institution.Metatheory (HolSig)
open CategoryTheory (homOfLE)
universe u

/-- Fill one declaration from any contributor, or use a default
outside the union. The hypotheses concern only the contributors. -/
private theorem fill {ι : Type} {V : Type u} (fallback : V) {W : ι → Type u}
    (types : ∀ i, W i = V) (v : ∀ i, W i) (ok : ∀ i j, HEq (v i) (v j)) :
    ∃ x : V, ∀ i, HEq x (v i) := by
  by_cases h : Nonempty ι
  · obtain ⟨i⟩ := h
    exact ⟨cast (types i) (v i), fun j => (cast_heq _ _).trans (ok i j)⟩
  · exact ⟨fallback, fun i => (h ⟨i⟩).elim⟩

variable {ι : Type}
section Lem
variable {F : ι → Fragment} {G : Fragment}

private theorem interp_ext {F : Fragment} {A B : Interpretation F} (h : A.types = B.types)
    (eq : ∀ s c, HEq (A.terms s c) (B.terms s c)) : A = B := by
  cases A; cases B; cases h
  exact congrArg (Interpretation.mk _) (funext fun s => funext fun c => eq_of_heq (eq s c))

theorem core_iff (f : ∀ i, Hom (F i) G) (M : ∀ i, Interpretation (F i)) (D : TypeModel) :
    (∃ N : Interpretation G, N.types = D ∧ ∀ i, N.reduct (f i) = M i) ↔
    (∀ i, (M i).types = D) ∧
      ∀ i j s c d, f i s c = f j s d → HEq ((M i).terms s c) ((M j).terms s d) := by
  constructor
  · rintro ⟨N, rfl, eq⟩
    refine ⟨fun i => congrArg Interpretation.types (eq i).symm, ?_⟩
    intro i j s c d h
    rw [← eq i, ← eq j]
    exact heq_of_eq (congrArg (N.terms s) h)
  rintro ⟨types, ok⟩
  let V (s : Scheme) (T : TypeModel) := (δ : TyEnv s.arity) → @Val _ T δ s.body
  have slot (s : Scheme) (c : G.Const s) :
      ∃ x : V s D, ∀ i d, f i s d = c → HEq x ((M i).terms s d) := by
    let U := Σ i, {d // f i s d = c}
    obtain ⟨x, hx⟩ := fill (V := V s D) (fun δ => (s.body.denote δ).point)
      (fun i : U => congrArg (V s) (types i.1)) (fun i => (M i.1).terms s i.2.val)
      (fun i j => ok _ _ _ _ _ (i.2.property.trans j.2.property.symm))
    exact ⟨x, fun i d e => hx ⟨i, d, e⟩⟩
  let N : Interpretation G := ⟨D, fun s c => (slot s c).choose⟩
  exact ⟨N, rfl, fun i => interp_ext (types i).symm (fun s c => (slot s _).choose_spec i c rfl)⟩

end Lem

section HOL4
variable {O : HOL4.TypeOps} {S : ι → HOL4.Signature O} {T : HOL4.Signature O}

theorem hol4_signature_iff :
    (∃ T, ∀ i, S i ≤ T) ↔
    ∀ i j q s t, (S i).lookup q = some s → (S j).lookup q = some t → s = t := by
  classical
  constructor
  · rintro ⟨T, f⟩ i j q s t h k
    exact Option.some.inj ((f i _ _ h).symm.trans (f j _ _ k))
  intro agree
  have slot (q : HOL4.QName) : ∃ x : Option (HOL4.Scheme O),
      (∀ i s, (S i).lookup q = some s → x = some s) ∧ (∀ s, x = some s → q.external) := by
    by_cases h : ∃ i s, (S i).lookup q = some s
    · obtain ⟨i, s, hs⟩ := h
      exact ⟨some s, fun j t ht => congrArg some (agree i j q s t hs ht), fun _ _ => (S i).external _ _ hs⟩
    · exact ⟨none, fun i s hs => (h ⟨i, s, hs⟩).elim, fun _ hs => nomatch hs⟩
  exact ⟨⟨fun q => (slot q).choose, fun q => (slot q).choose_spec.2⟩, fun i q => (slot q).choose_spec.1 i⟩

private theorem hol4_ext {A B : HOL4.Model T} (h : A.families = B.families)
    (eq : ∀ q s hs, HEq (A.value q s hs) (B.value q s hs)) : A = B := by
  cases A; cases B; cases h
  exact congrArg (HOL4.Model.mk _) (funext fun q => funext fun s => funext fun hs => eq_of_heq (eq q s hs))

theorem hol4_iff (inc : ∀ i, S i ≤ T) (M : ∀ i, HOL4.Model (S i)) (H : HOL4.Families O) :
    (∃ N : HOL4.Model T, N.families = H ∧ ∀ i, N.reduct (inc i) = M i) ↔
    (∀ i, (M i).families = H) ∧
      ∀ i j q s h k, HEq ((M i).value q s h) ((M j).value q s k) := by
  constructor
  · rintro ⟨N, rfl, eq⟩
    refine ⟨fun i => congrArg HOL4.Model.families (eq i).symm, ?_⟩
    intro i j q s h k; rw [← eq i, ← eq j]; rfl
  rintro ⟨types, ok⟩
  have slot (q : HOL4.QName) (s : HOL4.Scheme O) :
      ∃ x : s.Meaning H, ∀ i h, HEq x ((M i).value q s h) := by
    let U := {i // (S i).lookup q = some s}
    obtain ⟨x, hx⟩ := fill (V := s.Meaning H) (fun σ => @HOL.defaultValue _ H.toHOL (s.type.subst σ).lower)
      (fun i : U => congrArg s.Meaning (types i.val)) (fun i => (M i.val).value q s i.property)
      (fun i j => ok _ _ _ _ i.property j.property)
    exact ⟨x, fun i h => hx ⟨i, h⟩⟩
  let N : HOL4.Model T := ⟨H, fun q s _ => (slot q s).choose⟩
  exact ⟨N, rfl, fun i => hol4_ext (types i).symm (fun q s h => (slot q s).choose_spec i h)⟩

end HOL4

section Isabelle
variable {S : ι → HolSig} {T : HolSig}

private theorem isabelle_ext {A B : (Isabelle.HOL.inst.{u}.I.obj T).Mod}
    (h : A.obj.as.object.toTypeModel = B.obj.as.object.toTypeModel)
    (eq : ∀ n s hs, HEq (A.obj.as.object.constant n s hs) (B.obj.as.object.constant n s hs)) : A = B := by
  have judge (X : (Isabelle.HOL.inst.{u}.I.obj T).Mod) := (Isabelle.HOL.models_iff X.obj.as).mp
    (Institution.AxiomFamily.models_axioms Isabelle.Pure.inst T X)
  have j := (judge A).trans (judge B).symm
  rcases A with ⟨⟨⟨⟨a, f⟩, x⟩⟩, ha⟩
  rcases B with ⟨⟨⟨⟨b, g⟩, y⟩⟩, hb⟩
  cases h; cases j
  have : f = g := funext fun n => funext fun s => funext fun hs => eq_of_heq (eq n s hs)
  cases this; rfl

theorem isabelle_iff (inc : ∀ i, S i ≤ T) (M : ∀ i, (Isabelle.HOL.inst.{u}.I.obj (S i)).Mod)
    (H : HOLLight.TypeModel.{u}) :
    (∃ N : (Isabelle.HOL.inst.{u}.I.obj T).Mod, N.obj.as.object.toTypeModel = H ∧
      ∀ i, (Isabelle.HOL.inst.{u}.I.map (homOfLE (inc i))).mod.obj N = M i) ↔
    (∀ i, (M i).obj.as.object.toTypeModel = H) ∧
      ∀ i j n s h k, HEq ((M i).obj.as.object.constant n s h) ((M j).obj.as.object.constant n s k) := by
  constructor
  · rintro ⟨N, rfl, eq⟩
    refine ⟨fun i => congrArg (fun X : (Isabelle.HOL.inst.{u}.I.obj (S i)).Mod => X.obj.as.object.toTypeModel) (eq i).symm, ?_⟩
    intro i j n s h k; rw [← eq i, ← eq j]; rfl
  rintro ⟨types, ok⟩
  let V (s : HOLLight.Scheme) (A : HOLLight.TypeModel.{u}) :=
    (args : List HOLLight.Carrier.{u}) → (s.body.denote A (HOLLight.Carrier.assignment args)).val
  have slot (n : Nat) (s : HOLLight.Scheme) :
      ∃ x : V s H, ∀ i h, HEq x ((M i).obj.as.object.constant n s h) := by
    let U := {i // (S i).sig.consts[n]? = some s}
    obtain ⟨x, hx⟩ := fill (V := V s H) (fun args => Classical.choice (s.body.denote H _).property)
      (fun i : U => congrArg (V s) (types i.val)) (fun i => (M i.val).obj.as.object.constant n s i.property)
      (fun i j => ok _ _ _ _ i.property j.property)
    exact ⟨x, fun i h => hx ⟨i, h⟩⟩
  let N := Isabelle.HOL.model (S := T) ⟨H, fun n s _ => (slot n s).choose⟩
  exact ⟨N, rfl, fun i => isabelle_ext (types i).symm (fun n s h => (slot n s).choose_spec i h)⟩

end Isabelle
section Linked
open Development (follow Contract InstallPolicy Embedding)
variable {u v : Elaboration.World} {a b : ι → Elaboration.World}
  (e : Elaboration.Extension u v) (P : InstallPolicy) (C : Contract u.frag)
  (l : ∀ i, Elaboration.Extension (a i) (b i)) (Q : ι → InstallPolicy) (B : ∀ i, Contract (a i).frag)
  (f : ∀ i, Embedding ⟨b i, follow (Q i) (l i) (B i)⟩ ⟨v, follow P e C⟩)
  (M : ∀ i, ↥(follow (Q i) (l i) (B i)).admitted)

theorem linked_iff :
    (∃ N : ↥(follow P e C).admitted, ∀ i, (f i).reduct N = M i) ↔
    ∃ I : Interpretation (Imports e), restore e I ∈ (follow P e C).admitted ∧
      ∀ i, (restore e I).reduct ((includeImports (l i)).comp (f i).hom) =
        (M i).val.reduct (includeImports (l i)) := by
  constructor
  · rintro ⟨N, h⟩
    refine ⟨N.val.reduct (includeImports e), ?_⟩
    rw [restore_reduct e N.property]
    exact ⟨N.property, fun i => by rw [← h i]; rfl⟩
  · rintro ⟨I, adm, ok⟩
    let N : ↥(follow P e C).admitted := ⟨restore e I, adm⟩
    refine ⟨N, fun i => Subtype.ext ?_⟩
    exact reduct_injOn (l i) ((f i).reduct N).property (M i).property (ok i)

end Linked

section Placements
open ImportsTable
variable {α : Type} {A : α → Ty 0} {F : ι → Fragment} {D : TypeModel}
  (I : ∀ i, ImportsTable (F i)) (J : ImportsTable (Ground.fragment A))
  (p : ∀ i, (I i).Placement J) (M : ∀ i, @Model D (F i))
  (unique : Set.InjOn J.key {r | r ∈ J.instances})

include unique in
theorem placements_iff :
    (∃ N : @Model D (Ground.fragment A), ∀ i, (p i).Agrees (M i) N) ↔
    ∀ i j r s, r ∈ (I i).instances → s ∈ (I j).instances →
      (I i).key r = (I j).key s → HEq (r.eval (M i) Fin.elim0) (s.eval (M j) Fin.elim0) := by
  let U := Σ i, {r // r ∈ (I i).instances}
  let ref := fun x : U => x.2.val.map (p x.1).map
  let val := fun x : U => x.2.val.eval (M x.1) Fin.elim0
  have same (x : U) : J.key (ref x) = (I x.1).key x.2.val := (p _).key_eq x.2.property
  have criterion := Ground.realizable_iff J ref val unique (fun x => (p x.1).mem _ x.2.property)
  constructor
  · rintro ⟨N, ok⟩ i j r s hr hs eq
    apply criterion.mp ⟨N, fun x => ok x.1 _ x.2.property⟩ ⟨i, r, hr⟩ ⟨j, s, hs⟩
    rw [same, same]; exact eq
  intro ok
  obtain ⟨N, h⟩ := criterion.mpr (fun x y eq =>
    ok _ _ _ _ x.2.property y.2.property ((same x).symm.trans (eq.trans (same y))))
  exact ⟨N, fun i r hr => h ⟨i, r, hr⟩⟩

include unique in
theorem isabelle_placements_iff (locals : List (Ty 0)) {T : HolSig} (h : (J.layout locals).sign ≤ T) :
    (∃ Z : (Isabelle.HOL.inst.{0}.I.obj T).Mod,
      let Y := (Isabelle.HOL.inst.{0}.I.map (homOfLE h)).mod.obj Z
      ∃ E : Lem.ToHOL.AtomEquiv D (J.layout locals) Fin.elim0 Y.obj.as.object,
        ∀ i, (p i).Agrees (M i) (Ground.fromIsabelle J locals Y E)) ↔
    ∀ i j r s, r ∈ (I i).instances → s ∈ (I j).instances →
      (I i).key r = (I j).key s → HEq (r.eval (M i) Fin.elim0) (s.eval (M j) Fin.elim0) := by
  rw [← placements_iff I J p M unique]
  constructor
  · rintro ⟨Z, E, ok⟩; exact ⟨_, ok⟩
  rintro ⟨N, ok⟩
  let M₀ := (J.binding locals).model N Fin.elim0
  let Z := Isabelle.HOL.model (Institution.Metatheory.HOL.Model.expand h M₀)
  refine ⟨Z, ?_⟩
  have eq : (Isabelle.HOL.inst.{0}.I.map (homOfLE h)).mod.obj Z = Isabelle.HOL.model M₀ :=
    congrArg Isabelle.HOL.model (Institution.Metatheory.HOL.Model.reduct_expand h M₀)
  rw [eq]
  obtain ⟨E, same⟩ := J.canonical_alignment locals N
  exact ⟨E, fun i r hr => (Ground.eval_ofRead _ _).trans ((same _ ((p i).mem _ hr)).trans (ok i r hr))⟩

end Placements
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Joint.Proofs
