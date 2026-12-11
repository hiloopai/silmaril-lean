module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Vocabulary
public import Silmaril.Logic.HOL4.FromLem.Names.Pin

/-! # Realizing the finite-map names in one HOL4 interpretation -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Native.Proofs
open Standard.VerifiedTargets.Emitted HOL4.FromLem

variable {O : HOL4.TypeOps} (L : HOL4.FromLem.Library O) (S : HOL4.Signature O)
    (N : HOL4.Model S) (std : @HOL4.FromLem.Standard _ hol4Types L N.families)

private theorem ref_value (δ : Core.TyEnv 0) (x : Op) :
    HEq (@Core.Ref.eval _ hol4Types _ (model hol) δ (ref instanceNB x)) (meaning hol x) := by
  unfold Core.Ref.eval
  apply (cast_heq _ _).trans
  have h (e : Core.TyEnv 0) : HEq (model hol _ (.op x) e) (meaning hol x) := by
    cases Subsingleton.elim e Fin.elim0; rfl
  exact h _

include std in
theorem logic :
    ∀ r ∈ primitive.map (ref instanceNB), Globals.AgreesAt (globals L S) (model hol) N Fin.elim0 r := by
  simp only [primitive, List.map_cons, List.map_nil, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, by simp⟩
  · exact fun Δ η =>
      (Boolean.operation (D := hol4Types) L N (Boolean.ref .neg) Δ η).trans (ref_value _ .neg).symm
  · exact fun Δ η =>
      (Boolean.operation (D := hol4Types) L N (Boolean.ref (.bin .conj)) Δ η).trans (ref_value _ .conj).symm
  · exact fun Δ η =>
      (Boolean.operation (D := hol4Types) L N (Boolean.ref (.bin .disj)) Δ η).trans (ref_value _ .disj).symm
  · classical
    intro Δ η
    refine HEq.trans ?_ (ref_value _ .eqGraph).symm
    exact (Basic.eqT_heq_iff N _ η (value_ty std Fin.elim0 instanceNB.set) _).mpr
      (fun _ _ => decide_eq_true_iff)

private def key : HOL4.QName := ⟨"finite_map", "fmap"⟩

private def pin (fresh : O key = none) : L.Pin :=
  ⟨⟨mapHead, Fin.elim0⟩, key, by decide, by decide, by decide, by decide, fresh⟩

local infixr:55 " ⇒ " => Core.Ty.arr
private abbrev pairPred := (K.prod V) ⇒ .bool

/-- Supply polymorphic finite-map and pair declarations, specializing
them only at lookup. All the type parameters occur in each scheme. -/
private def signature : HOL4.Signature O where
  lookup q := if q.external then
    match q.thy, q.name with
    | "finite_map", "FEMPTY" =>
      some ⟨2, HOL4.FromLem.ty L KV, by change ∀ i : Fin 2, i ∈ [0, 1]; decide⟩
    | "finite_map", "FUPDATE" =>
      some ⟨2, HOL4.FromLem.ty L (KV ⇒ K.prod V ⇒ KV), by change ∀ i : Fin 2, i ∈ [0, 1, 0, 1, 0, 1]; decide⟩
    | "finite_map", "FEVERY" =>
      some ⟨2, HOL4.FromLem.ty L (pairPred ⇒ KV ⇒ .bool), by change ∀ i : Fin 2, i ∈ [0, 1, 0, 1]; decide⟩
    | "lem", "FMAP_TO_SET" =>
      some ⟨2, HOL4.FromLem.ty L (KV ⇒ pairPred), by change ∀ i : Fin 2, i ∈ [0, 1, 0, 1]; decide⟩
    | "pair", "UNCURRY" =>
      some ⟨3, HOL4.FromLem.ty L ((.param 0 ⇒ .param 1 ⇒ .param 2) ⇒ .prod (.param 0) (.param 1) ⇒ .param 2),
        by change ∀ i : Fin 3, i ∈ [0, 1, 2, 0, 1, 2]; decide⟩
    | "pair", "," => some (Basic.Product.mkScheme L)
    | "num", "0" => some ⟨0, HOL4.FromLem.ty L .nat, fun i => i.elim0⟩
    | "num", "SUC" => some ⟨0, HOL4.FromLem.ty L (.nat ⇒ .nat), fun i => i.elim0⟩
    | _, _ => none
    else none
  external q _ h := by by_contra e; simp [e] at h

example (fresh : O key = none) : declared (pin L fresh).library (.empty _) = false := rfl

theorem available :
    ∃ (O : HOL4.TypeOps) (L : HOL4.FromLem.Library O) (S : HOL4.Signature O), L.Separated ∧ declared L S := by
  obtain ⟨_, B, sep, _, free⟩ := exists_library_fresh 0
  let p := pin B (free key (by decide))
  exact ⟨_, p.library, signature p.library, p.separated sep, rfl⟩


variable {S} (K : HOL4.KernelModel O)

section
variable {s : Instance} {D : Core.TypeModel} (B : Tables s D) (g : Globals L (F s) S 0)
    (hstd : @HOL4.FromLem.Standard _ D L K.families)

include hstd in
/-- At any represented type instance, including higher-order uses of
the derived term. Only the leaves used by this term need alignment. -/
theorem hol4_value {a} (u : Closed (F s) a)
    (ok : ∀ x ∈ Lem.ToHOL.refs u, Globals.AgreesAt g (model B) (K.restrict S) Fin.elim0 x) :
    HEq ((translateWith (Δ := []) g u (fun j => j.elim0)).closed (K.restrict S)) (eval B u) := by
  let v := translateWith (Δ := []) g u (fun j => j.elim0)
  have h := (v.closed_subst_ground (K.restrict S) Fin.elim0).symm.trans
    (eval_with hstd Fin.elim0 u ((Mapping.onUses_iff _ _).mpr ok) _ (fun j => j.elim0) _ (fun j => j.elim0))
  rw [show params (K.restrict S).families (Fin.elim0 : Fin 0 → _) = Fin.elim0 from funext fun j => j.elim0] at h
  exact h

end

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Native.Proofs
