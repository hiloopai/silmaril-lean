module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Combined

public section
namespace Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Readback

open Silmaril.Logic Lem HOL4 HOL4.FromLem HOL4.FromLem.Basic
open HOL4.FromLem.Basic.Lowering HOL4.FromLem.Basic.Lowering.Readback
open Lem.Standard.VerifiedTargets.Emitted (Fields)

variable {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {O : TypeOps} {L : Library O} (u : Wrapper d)

attribute [local irreducible] Readback.checked Readback.batch

theorem native_value (K : KernelModel O)
    (adm : ∀ p ∈ theory L, (kernelRoom O).Sat (.mk K) p) (call v : Bool) :
    (native L call v).closed (K.restrict _) = v := by
  let _ := K.families.toHOL
  let _ := K.terms
  let ν := HOL.defaultFreeEnv (Sig := Symbol O)
  let q := Lem.Standard.fullPredicates
  have h : HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (checked q L call v).native.lower.tm .boolTy v := by
    cases call
    · simpa only [run_value] using observe_kernel q L K ν v (adm _ (.inl rfl))
    · simpa only [run_value] using client_kernel q L K ν v (adm _ (.inr (.inr rfl))) (adm _ (.inr (.inl rfl)))
  have eq := ((checked q L call v).native.eval_lower_iff K ν _ _).1 h
  cases call
  · rwa [observed] at eq
  · rwa [client] at eq

theorem comparisons_witness (c : Comparisons d) (sep : L.Separated) :
    ∃ K : KernelModel O, (∀ t ∈ theory L ∪ c.combinedTheory L, (kernelRoom O).Sat (.mk K) t) ∧
      (∀ i, (c.exports L i).Realizes K) ∧
      (∀ (p : Mapping.Plan), (∀ r ∈ p.val, ∃ i, r = (c.exports L i).route) →
        ∀ S k (q : Shallow.NamedClaim d.development k) rs xs (r : ReadClaim p L S q rs xs),
          r.native.closed (K.restrict S) = q.claim.run) := by
  obtain ⟨K, std, hp, hx, hr⟩ := Comparator.Export.models (c.exports L) (c.distinct L) sep
  refine ⟨K, ?_, ?_, ?_⟩
  · rintro p ((rfl | rfl | rfl) | (rfl | ⟨i, rfl⟩))
    · exact hp _ _
    · exact hp _ _
    · exact hx .sameFunction _
    · exact hp _ _
    · exact hx i _
  · intro i σ ν
    let x := c.exports L i
    exact (Comparator.Checked.kernel_iff L x.name x.covers x.checked K σ (value_ty std σ x.operand) ν).mpr (hx i σ)
  · intro p routes S k q rs xs r
    exact r.expands.claim_run ⟨r.term, rfl⟩ std
      ((Mapping.onUses_iff _ _).mpr (fun t _ => hr p routes S 0 _ t))

theorem together_value (c : Comparisons d) (K : KernelModel O) (h : ∀ p ∈ c.combinedTheory L, (kernelRoom O).Sat (.mk K) p) :
    (c.together L).closed (K.restrict _) = true := by
  let P := K.restrict (Product.sig L)
  let M := K.restrict (c.signature L)
  let mk := (Term.const (Γ := []) (S := Product.sig L)
    ⟨(Product.comma (O := O)).key, Product.mkScheme L, Client.bools⟩ rfl).closed P
  have pairs := (Product.equations_iff P .bool .bool).mp ((sat_lower _ _).mp (h _ (.inl rfl)))
  have calls (i) : (c.call L i).closed M = (c.exports L i).decl.meaning P (c.atBool L i) :=
    ((c.exports L i).decl.equation_iff _ _).mp ((sat_lower _ _).mp (h _ (.inr ⟨i, rfl⟩)))
  have ne : mk true false ≠ mk false true := by
    unfold mk
    rw [← Product.mkT_args L Client.bools]
    intro e
    have bad := congrArg ((Product.fstT L .bool .bool).closed P) e
    exact Bool.false_ne_true ((pairs.left false true).symm.trans (bad.symm.trans (pairs.left true false)))
  let tf := mk true false
  change (c.call L .equal).closed M (mk ((c.call L .unequal).closed M tf (mk false true))
    ((c.call L .samePair).closed M tf tf)) (mk true ((c.call L .sameFunction).closed M id id)) = true
  simp only [calls]
  let e : Env P.families [] := @HOL.emptyBoundEnv _ P.families.toHOL
  apply (eqT_true P (Product.prod L .bool .bool) e _ _).mpr
  have h₁ := (neT_true P (Product.prod L .bool .bool) e _ _).mpr ne
  have h₂ := (eqT_true P (Product.prod L .bool .bool) e tf tf).mpr rfl
  have h₃ := (eqT_true P (.arr .bool .bool) e id id).mpr rfl
  exact congrArg₂ mk h₁ (h₂.trans h₃.symm)

include u in
theorem witness (sep : L.Separated) :
    ∃ K : KernelModel O, (∀ p ∈ theory L, (kernelRoom O).Sat (.mk K) p) ∧
      ∀ {k} (q : Shallow.NamedClaim d.development k) rs xs
        (r : ReadClaim Client.plan L (Source.functionDecl L).target q rs xs),
        r.native.closed (K.restrict _) = q.claim.run := by
  let f := Source.functionDecl L
  obtain ⟨K, std, hw, hp, hr⟩ := Comparator.Checked.models L f.scheme.covers f.name u (p := Client.plan) rfl sep
  refine ⟨K, ?_, ?_⟩
  · rintro p (rfl | rfl | rfl)
    · exact hp _ _
    · exact hp _ _
    · exact hw _
  · intro k q rs xs r
    exact r.expands.claim_run ⟨r.term, rfl⟩ std ((Mapping.onUses_iff _ _).mpr (fun t _ => hr 0 _ t))

variable {u} {call v : Bool} {xs : Fields} (r : Observation L u call v xs)

theorem result (sep : L.Separated) : r.source.claim.run = v := by
  obtain ⟨K, adm, h⟩ := witness u sep
  rw [← h r.source _ _ r.read, r.shape]
  exact native_value K adm call v

theorem entails (sep : L.Separated) : (kernelRoom O).Entails (theory L) r.read.native.lower ↔ r.source.Holds := by
  change _ ↔ r.source.claim.run = true
  rw [result r sep, r.shape]
  constructor
  · intro valid
    obtain ⟨K, adm, _⟩ := witness u sep
    exact (native_value K adm call v).symm.trans ((sat_lower K _).mp (valid (.mk K) adm))
  · intro h K adm
    exact (sat_lower K.as _).mpr ((native_value K.as adm call v).trans h)

end Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Readback
