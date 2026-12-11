module

public import Silmaril.Logic.Lem.Numeric.Shallow.Elimination
public import Silmaril.Logic.Lem.Numeric.Vector.Church.Canonical.Thms

/-! # Equality at all admitted sizes on unrestricted target carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Scheme

open Core (Fragment Model Hom TyEnv TypeModel Term)
open Vector.Church (normalize eval_normalize Readback SlotFree)
variable {G : Fragment} {n k : Nat} {s : Scheme n k} (g : Hom Core.Data.fragment G) (l : Hom Core.Lists.fragment G)

/-- Normalize the result at its entire type, including higher-order
inputs. The original admission and type parameters are unchanged. -/
def canonicalCode (c : s.Code G) : s.Code G :=
  fun ν ok => .app (normalize g l (s.body.erase ν)) (c ν ok)

theorem canonicalCode_free (c : s.Code G) (ν : Assignment k) (ok : Satisfies s.ranges ν)
    (hc : SlotFree (c ν ok)) : SlotFree (canonicalCode g l c ν ok) :=
  ⟨Vector.Church.normalize_free g l _, hc⟩

variable {T U : TypeModel} {N : @Model U G}
  (D : @Pattern.Includes U _ _ N (@Core.Data.model U))
  (L : @Pattern.Includes U _ _ N (@Core.Lists.model U))
  (h : s.Readable T U) (c b : s.Code G)

/-- Normalization changes no native member. -/
theorem nativeCode_canonical :
    nativeCode h (canonicalCode D.hom L.hom c) N = nativeCode h c N := by
  let _ := U
  funext ν ok δ
  simp only [nativeCode, readCode, canonicalCode, Term.value, Term.eval, eval_normalize D L δ _ (h ν ok δ), Readback.read_put]

theorem canonical_eval_iff (ν : Assignment k) (ok : Satisfies s.ranges ν) (δ : TyEnv n)
    (ρ : @Core.Env _ _ U δ Fin.elim0) :
    letI := U
    (canonicalCode D.hom L.hom c ν ok).eval N δ ρ = (canonicalCode D.hom L.hom b ν ok).eval N δ ρ ↔
      nativeCode h c N ν ok δ = nativeCode h b N ν ok δ := by
  have eq : ρ = (fun i => i.elim0) := funext fun i => i.elim0
  simp only [eq, canonicalCode, Term.eval, eval_normalize D L δ _ (h ν ok δ), Readback.put_inj,
    nativeCode, readCode, Term.value, cast_inj]

theorem canonical_equations_iff :
    letI := U
    (∀ ν ok δ ρ, (canonicalCode D.hom L.hom c ν ok).eval N δ ρ = (canonicalCode D.hom L.hom b ν ok).eval N δ ρ) ↔
    nativeCode h c N = nativeCode h b N := by
  let eq := canonical_eval_iff D L h c b
  exact ⟨fun he => funext fun ν => funext fun ok => funext fun δ => (eq ν ok δ (fun i => i.elim0)).mp (he ..),
    fun he ν ok δ ρ => (eq ν ok δ ρ).mpr (by rw [he])⟩

open HOL4.FromLem in
theorem canonical_hol4_iff (v : Family.Vocabulary n) :
    (∀ ν ok, Family.family.holds ⟨U, N⟩
      (Basic.comparison v (canonicalCode D.hom L.hom c ν ok) (canonicalCode D.hom L.hom b ν ok))) ↔
    nativeCode h c N = nativeCode h b N := by
  simp only [Basic.comparison_iff]
  exact canonical_equations_iff D L h c b

theorem canonical_isabelle_iff :
    (∀ ν ok, ToIsabelle.family.holds ⟨U, N⟩
      (ToIsabelle.comparison (canonicalCode D.hom L.hom c ν ok) (canonicalCode D.hom L.hom b ν ok))) ↔
    nativeCode h c N = nativeCode h b N := by
  simp only [ToIsabelle.comparison_iff]
  exact canonical_equations_iff D L h c b

/-- Substitute all vector primitives. A parent such as
`Elaboration.World.initial` can supply both products and lists. -/
def eliminateCanonical (e : s.Body initial) : s.Code G :=
  canonicalCode g l fun ν ok => (eliminate e ν ok).map g

theorem eliminateCanonical_free (e : s.Body initial) (ν : Assignment k) (ok : Satisfies s.ranges ν) :
    SlotFree (eliminateCanonical g l e ν ok) :=
  canonicalCode_free g l _ ν ok ((eliminate_free e ν ok).2.map g)

private theorem mapped_eq (e : s.Body initial) :
    nativeCode h (fun ν ok => (eliminate e ν ok).map D.hom) N = s.denote (initialModel T) e := by
  rw [← eliminate_eq h e]
  funext ν ok δ
  simp only [nativeCode, Term.value, Term.eval_map, D.agrees]

theorem eliminateCanonical_eq (e : s.Body initial) :
    nativeCode h (eliminateCanonical D.hom L.hom e) N = s.denote (initialModel T) e :=
  (nativeCode_canonical D L h _).trans (mapped_eq D h e)

include h

open HOL4.FromLem in
theorem eliminateCanonical_hol4_iff (v : Family.Vocabulary n) (e f : s.Body initial) :
    (∀ ν ok, Family.family.holds ⟨U, N⟩
      (Basic.comparison v (eliminateCanonical D.hom L.hom e ν ok) (eliminateCanonical D.hom L.hom f ν ok))) ↔
    s.denote (initialModel T) e = s.denote (initialModel T) f := by
  rw [← mapped_eq D h e, ← mapped_eq D h f]
  exact canonical_hol4_iff D L h _ _ v

theorem eliminateCanonical_isabelle_iff (e f : s.Body initial) :
    (∀ ν ok, ToIsabelle.family.holds ⟨U, N⟩
      (ToIsabelle.comparison (eliminateCanonical D.hom L.hom e ν ok) (eliminateCanonical D.hom L.hom f ν ok))) ↔
    s.denote (initialModel T) e = s.denote (initialModel T) f := by
  rw [← mapped_eq D h e, ← mapped_eq D h f]
  exact canonical_isabelle_iff D L h _ _

end Silmaril.Logic.Lem.Numeric.Scheme
