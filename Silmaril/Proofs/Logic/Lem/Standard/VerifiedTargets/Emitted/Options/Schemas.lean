module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Comparing option operations before closing the four propositions -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas.Proofs
open Core Library.Structural Shallow.MaybeClaims
open scoped Shallow
variable {D : TypeModel} {old : List TypeCtor} {G : Datatype.Group (Maybe.header old)}
  (e : G = Maybe.group old) (h : G.Realizes D) (A B : HOL.Pointed)

theorem inputs_unique {t ss} {d : Standard.Linked t ss} {L : Options.Inputs d.development.world}
    (ok : Options.inputs? d = some L) : Standard.Variant.Unique d.prepared.groups (Maybe.schema L.old) := by
  unfold Options.inputs? at ok
  obtain ⟨g, hg, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj ok
  unfold Standard.Variant.exports? at hg
  obtain ⟨v, _, hg⟩ := Option.bind_eq_some_iff.mp hg
  dsimp only at hg
  split at hg
  next yes => cases Option.some.inj hg; exact yes.2.2
  next => cases hg

theorem interpretation_of_inputs {t ss} (d : Standard.Linked t ss) (p : Standard.Prepared t) (prep : d.prepared = p)
    (f : Datatype.Adapter.Family) (mem : f ∈ p.groups.families)
    (old : List TypeCtor) (hdr : f.schema.header = Maybe.header old)
    {G : Datatype.Group (Maybe.header old)}
    (e : G = Maybe.group old) (h : G.Realizes p.types)
    (L : Options.Inputs d.development.world) (ok : Options.inputs? d = some L) :
    interpretation rfl L.valid = interpretation e h := by
  subst p
  have path := congrArg Datatype.Header.modulePath hdr
  have names := congrArg Datatype.Header.names hdr
  have layout := (inputs_unique ok).1 f mem path names
  have eq := (congrArg Datatype.Header.old hdr).symm.trans (congrArg (fun x => x.header.old) layout)
  exact (interpretation_eq e h L eq d.development.files.extension.types_eq.symm).symm

theorem absent_eq : coordinates e h A none = nothing e h A := by
  subst G
  exact (Equiv.symm_apply_eq _).mpr (ToIsabelle.Maybe.make_none h Source.sizes (fun _ => A)
    (A := ⟨A.carrier, ⟨A.point⟩⟩) (Equiv.refl _)).symm

theorem present_eq (v : A.carrier) : coordinates e h A (some v) = just e h A v := by
  subst G
  have hj : just rfl h A v = h.make Source.sizes (fun _ => A) 0 (1 : Fin 2) (fun _ => v) := by
    unfold just ctor Datatype.Group.Realizes.evalOp
    congr 4; funext i; cases Fin.eq_zero i; rfl
  rw [hj]
  exact (Equiv.symm_apply_eq _).mpr (ToIsabelle.Maybe.make_some h Source.sizes (fun _ => A)
    (A := ⟨A.carrier, ⟨A.point⟩⟩) (Equiv.refl _) v).symm

theorem elim_eq {T : Type} (d : T) (f : A.carrier → T) (o : Input D A) :
    ((coordinates e h A).symm o).elim d f = cases e h A d f o := by
  obtain ⟨x, rfl⟩ := (coordinates e h A).surjective o
  rw [Equiv.symm_apply_apply]
  cases x with
  | none => rw [absent_eq, cases_nothing]; rfl
  | some _ => rw [present_eq, cases_just]; rfl

theorem map_eq (f : A.carrier → B.carrier) (o : Input D A) :
    coordinates e h B (((coordinates e h A).symm o).map f) =
      cases e h A (nothing e h B) (fun v => just e h B (f v)) o := by
  rw [← elim_eq]
  cases (coordinates e h A).symm o
  · exact absent_eq ..
  · exact present_eq ..

theorem bind_eq (o : Input D A) (f : A.carrier → Input D B) :
    coordinates e h B (((coordinates e h A).symm o).bind ((coordinates e h B).symm ∘ f)) =
      cases e h A (nothing e h B) f o := by
  rw [← elim_eq]
  cases (coordinates e h A).symm o
  · exact absent_eq ..
  · exact Equiv.apply_symm_apply ..

open Library.Structural.Maybe (ty)

private def symbols : List (Σ s, Sym s) :=
  [⟨_, .both⟩, ⟨_, .neg⟩, ⟨_, .eq⟩, ⟨_, .every⟩, ⟨_, .identity⟩,
   ⟨_, .absent⟩, ⟨_, .present⟩, ⟨_, .test false⟩, ⟨_, .test true⟩,
   ⟨_, .first⟩, ⟨_, .last⟩, ⟨_, .map⟩, ⟨_, .bind⟩]

private theorem in_symbols {s} (x : Sym s) : ⟨s, x⟩ ∈ symbols := by
  cases x <;> simp [symbols]

private theorem symbols_distinct (isa : Bool) :
    (symbols.map fun x => key isa x.2).Nodup := by cases isa <;> decide +kernel

private theorem option_inj {m n} (σ τ : Fin m → Ty n) (i : Fin m) :
    (ty (.param i)).subst σ = (ty (.param i)).subst τ ↔ σ i = τ i := by
  change ty (σ i) = ty (τ i) ↔ _
  exact ⟨fun e => congrFun (eq_of_heq (Ty.named.inj e).2.2) 0, congrArg ty⟩

private theorem type_inj {n} {s} (x : Sym s) (σ τ : Fin s.arity → Ty n)
    (eqn : s.body.subst σ = s.body.subst τ) : σ = τ := by
  cases x <;> simp only [Ty.subst, Ty.arr.injEq, option_inj, and_self, and_true] at eqn <;>
    simp [funext_iff, Fin.forall_fin_succ, *]

theorem typed_key_injective {n} (isa : Bool) :
    Function.Injective (fun r : Ref fragment n => (key isa r.sym, r.type)) := by
  rintro ⟨s, x, σ⟩ ⟨t, y, τ⟩ eqn
  have e := List.inj_on_of_nodup_map (symbols_distinct isa) (in_symbols x) (in_symbols y) (congrArg Prod.fst eqn)
  cases e
  cases type_inj x σ τ (congrArg Prod.snd eqn)
  rfl

theorem specializes_eval {w} (L : Options.Inputs w) (o : Options.Op) (ho : o ≠ .ne) :
    letI := w.types
    HEq ((specialize o ho).eval (model (coordinates rfl L.valid)) Fin.elim0)
        ((ref o).eval (Options.model L.view) Fin.elim0) := by
  cases o <;> try first | exact (ho rfl).elim | rfl
  · apply heq_of_eq; funext x y
    change Bool at x y
    change equal bit x y = (x == y)
    exact Bool.eq_iff_iff.mpr (by simp [equal])
  · apply heq_of_eq; funext x y
    change equal (Shallow.MaybeClaims.opt w.types bit) x y = (L.view x == L.view y)
    exact Bool.eq_iff_iff.mpr (by simp only [equal, decide_eq_true_eq, beq_iff_eq]; exact L.view.injective.eq_iff.symm)

private theorem logic : Bool.and = conj ∧ Bool.not = Shallow.MaybeClaims.neg ∧
    equal ⟨Bool, false⟩ = equiv := by
  refine ⟨?_, ?_, ?_⟩
  · funext x y; cases x <;> cases y <;> lem_rfl
  · funext x; cases x <;> lem_rfl
  · funext x y; cases x <;> cases y <;> simp [equal] <;> lem_rfl

private theorem cmp : equal A = Shallow.Manual.cmp A := by
  funext x y
  exact Bool.eq_iff_iff.mpr (by simp only [equal, decide_eq_true_eq, Shallow.Manual.cmp_iff])

private noncomputable def tagTest (r : Coordinates D) (isa : Bool)
    (A : HOL.Pointed) (positive : Bool) (o : Input D A) :=
  if isa then (if positive then !(equal (Shallow.MaybeClaims.opt D A) o (r A none)) else equal (Shallow.MaybeClaims.opt D A) o (r A none))
  else if positive then ((r A).symm o).isSome else ((r A).symm o).isNone

private theorem test_eq (isa p : Bool) (o : Input D A) :
    tagTest (coordinates e h) isa A p o = rows e h A p o := by
  unfold rows
  rw [← elim_eq]
  obtain ⟨u, rfl⟩ := (coordinates e h A).surjective o
  cases u <;> cases isa <;> cases p <;> simp [tagTest, equal]

-- The comparison is made before applying any theorem that proves
-- the source lemmas. Type assignments are unchanged.
private theorem close_iff {n d : Nat} (v : Claim n) (r : Coordinates D) (Γ : Ctx n d) :
    v.close.holds ⟨D, model r⟩ ↔ ∀ (δ : TyEnv n) (_ : @Env _ _ D δ Γ), v.value (model r) δ = true := by
  refine ⟨fun H δ _ => H δ _, fun H δ ρ => ?_⟩
  cases (show ρ = (fun i => i.elim0) from funext fun i => i.elim0)
  exact H δ (fun i => ((Γ i).denote δ).point)

private noncomputable def tagBody (r : Coordinates D) (isa : Bool) (δ : TyEnv 3) :=
  let t := tagTest r isa
  Bool.and (allT fun o => equal ⟨Bool,false⟩ (t (δ 0) false o) (Bool.not (t (δ 0) true o)))
    (Bool.and (allT fun v => t (δ 1) true (r (δ 1) (some v))) (t (δ 2) false (r (δ 2) none)))

private theorem tag_eval (isa : Bool) (r : Coordinates D) (δ : TyEnv 3) :
    (tag isa).value (model r) δ = tagBody r isa δ := by cases isa <;> rfl

private theorem tag_iff (isa : Bool) : (tag isa).close.holds ⟨D, model (coordinates e h)⟩ ↔ tagNative e h := by
  rw [close_iff _ _ (Fin.elim0 : Ctx 3 0)]
  simp only [tagNative, tag_eval, tagBody, test_eq, present_eq, absent_eq, logic.1, logic.2.1, logic.2.2]
  rfl

private noncomputable def fromBody (r : Coordinates D) (δ : TyEnv 2) :=
  let get := fun A d x => ((r A).symm x).elim d id
  Bool.and (allT fun d => allT fun v => equal (δ 0) (get (δ 0) d (r (δ 0) (some v))) v)
    (allT fun d => equal (δ 1) (get (δ 1) d (r (δ 1) none)) d)

private theorem from_eval (isa : Bool) (r : Coordinates D) (δ : TyEnv 2) :
    (fromMaybe isa).value (model r) δ = fromBody r δ := by cases isa <;> rfl

private theorem from_iff (isa : Bool) : (fromMaybe isa).close.holds ⟨D, model (coordinates e h)⟩ ↔ fromNative e h := by
  rw [close_iff _ _ (dictionaries 0 1)]
  simp only [fromNative, from_eval, fromBody, elim_eq, present_eq, absent_eq, logic.1, cmp]
  rfl

private noncomputable def functionBody (r : Coordinates D) (B : HOL.Pointed → HOL.Pointed)
    (run : ∀ A T, (A.carrier → (B T).carrier) → Input D A → Input D T)
    (lift : ∀ T, (B T).carrier → Input D T) (δ : TyEnv 4) :=
  Bool.and (allT fun f => equal (Shallow.MaybeClaims.opt D (δ 1)) (run (δ 0) (δ 1) f (r (δ 0) none)) (r (δ 1) none))
    (allT fun f => allT fun v => equal (Shallow.MaybeClaims.opt D (δ 3))
      (run (δ 2) (δ 3) f (r (δ 2) (some v))) (lift (δ 3) (f v)))

private theorem map_eval (r : Coordinates D) (δ : TyEnv 4) :
    Schemas.map.value (model r) δ = functionBody r id (fun A T f o => r T (((r A).symm o).map f))
      (fun T v => r T (some v)) δ := rfl

private theorem bind_eval (r : Coordinates D) (δ : TyEnv 4) :
    Schemas.bind.value (model r) δ = functionBody r (Shallow.MaybeClaims.opt D)
      (fun A T f o => r T (((r A).symm o).bind ((r T).symm ∘ f))) (fun _ => id) δ := rfl

private theorem map_iff : Schemas.map.close.holds ⟨D, model (coordinates e h)⟩ ↔ mapNative e h := by
  rw [close_iff _ _ (dictionaries 1 3)]
  simp only [mapNative, laws, map_eval, functionBody, map_eq, absent_eq, present_eq, logic.1, cmp]
  rfl

private theorem bind_iff : Schemas.bind.close.holds ⟨D, model (coordinates e h)⟩ ↔ bindNative e h := by
  rw [close_iff _ _ (dictionaries 1 3)]
  simp only [bindNative, laws, bind_eval, functionBody, bind_eq, absent_eq, present_eq, logic.1, cmp, id_eq]
  rfl

theorem comparison (isa : Bool) (l : Law) :
    (l.sentence isa).holds ⟨D, model (coordinates e h)⟩ ↔ l.source e h := by
  cases l
  · exact tag_iff e h isa
  · exact from_iff e h isa
  · exact map_iff e h
  · exact bind_iff e h

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas.Proofs
