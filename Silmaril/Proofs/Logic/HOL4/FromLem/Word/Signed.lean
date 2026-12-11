module

public import Silmaril.Logic.HOL4.FromLem.Word.Signed.Defs
public import Silmaril.Logic.HOL4.Definition.Parallel.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Conversions.Thms

public section

/-! # Signed conversion at finite index types -/

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Word.Signed

open Silmaril.Logic HOL4 HOL4.FromLem.Word HOL4.FromLem.Word.Signed

variable {O : TypeOps} (H : Families O)

theorem resize_bits (k l : Nat) (x : BitVec (2 ^ k)) :
    resize H k l (bits H k x) = bits H l (x.signExtend (2 ^ l)) := by
  apply ext
  intro i
  rw [resize_law, get_bits, get_bits, BitVec.getLsbD_signExtend, decide_eq_true i.isLt,
    Bool.true_and, BitVec.msb_eq_getLsbD_last]
  unfold select
  split <;> rfl

theorem unsigned_iff (k l : Nat) (x : BitVec (2 ^ k)) :
    resize H k l (bits H k x) = bits H l (x.setWidth (2 ^ l)) ↔
      2 ^ l ≤ 2 ^ k ∨ x.msb = false := by
  rw [resize_bits, (bits_injective H l).eq_iff]
  constructor
  · intro eq
    by_cases small : 2 ^ l ≤ 2 ^ k
    · exact .inl small
    · right
      have e := congrArg (fun y => y.getLsbD (2 ^ k)) eq
      simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth] at e
      simpa [Nat.lt_of_not_ge small] using e
  · exact fun h => h.elim (x.signExtend_eq_setWidth_of_le) BitVec.signExtend_eq_setWidth_of_msb_false

theorem law_iff (k l : Nat) (f : Vector H k → Vector H l) :
    Law H k l f ↔ ∀ x, f (bits H k x) = bits H l (x.signExtend (2 ^ l)) := by
  constructor
  · intro h x
    rw [← resize_bits]
    exact ext H _ (fun i => (h _ i).trans (resize_law H k l _ i).symm)
  · intro eq x i
    obtain ⟨b, rfl⟩ := (equiv H k).surjective x
    change get H l (f (bits H k b)) i = _
    rw [eq, ← resize_bits]
    exact resize_law H k l _ i

private theorem index_inj : Function.Injective (indexTy O) := by
  intro k l eq
  induction k generalizing l with
  | zero => cases l <;> cases eq; rfl
  | succ k ih =>
    cases l with
    | zero => cases eq
    | succ l => exact congrArg Nat.succ (ih (Fam.arg.inj eq).2)

private theorem inhabited (other : (scheme O).Meaning (families H)) : ∃ v : (scheme O).Meaning (families H),
    ∀ k l, v (args O k l) = resize H k l := by
  classical
  have chooseAt (σ : Fin 2 → Ty (ops O) 0) :
      ∃ v : Value (families H) ((scheme O).type.subst σ),
        ∀ k l, σ = args O k l → HEq v (resize H k l) := by
    by_cases inRange : ∃ k l, σ = args O k l
    · obtain ⟨a, b, rfl⟩ := inRange
      refine ⟨resize H a b, fun k l eq => ?_⟩
      have ka : a = k := index_inj (congrFun eq 0)
      have lb : b = l := index_inj (congrFun eq 1)
      subst k; subst l
      rfl
    · exact ⟨other σ, fun k l eq => (inRange ⟨k, l, eq⟩).elim⟩
  exact ⟨fun σ => (chooseAt σ).choose, fun k l => eq_of_heq ((chooseAt _).choose_spec k l rfl)⟩

variable (m : @HOL.TermModel _ _ (families H).toHOL)
  {S : Signature (ops O)} (decl : S.lookup key = some (scheme O)) (k l : Nat)

theorem kernel_iff : Matches H m decl k l (BitVec.signExtend (2 ^ l)) ↔ Law H k l (native H m decl k l) := by
  let K := KernelModel.mk (families H) m
  let _ := K.families.toHOL
  have eval := (ref decl k l).eval_lower_iff K
  rw [law_iff]
  constructor
  · intro h
    let ν : HOL.FreeEnv (Symbol (ops O)) := fun _ t => HOL.defaultValue t
    obtain ⟨f, he, hx⟩ := h ν
    have e : native H m decl k l = f := (eval ν HOL.emptyBoundEnv f).mp he
    exact e.symm ▸ hx
  · intro h ν
    exact ⟨_, (eval ν HOL.emptyBoundEnv _).mpr rfl, h⟩

theorem models (free : S.lookup key = none) :
    ∃ m' : @HOL.TermModel _ _ (families H).toHOL,
      (KernelModel.mk (families H) m').restrict S = (KernelModel.mk (families H) m).restrict S ∧
      ∀ a b, Law H a b (native H m' ((name free).declared (scheme O)) a b) := by
  let M := (KernelModel.mk (families H) m).restrict S
  let f := name free
  let old := (KernelModel.mk (families H) m).restrict (f.declare (scheme O))
  obtain ⟨v, ok⟩ := inhabited H (old.value f.key (scheme O) (f.declared _))
  let N := f.assign (scheme O) M v
  refine ⟨N.toKernel.terms, ?_, fun a b => ?_⟩
  · exact (congrArg (Model.reduct (f.inclusion _)) N.restrict_toKernel).trans (f.reduct_assign _ M v)
  · have e : native H N.toKernel.terms (f.declared (scheme O)) a b = resize H a b := by
      let t := ref (f.declared (scheme O)) a b
      have result : t.closed N = resize H a b :=
        (congrFun (f.value_assign (scheme O) M v) (args O a b)).trans (ok a b)
      exact eq_of_heq ((congrArg (fun U => HEq (t.closed U) (resize H a b)) N.restrict_toKernel).mpr (heq_of_eq result))
    rw [e]
    exact resize_law H a b

theorem wrapper_iff (f : FreshName S) (ok : Law H k l (native H m decl k l))
    (ν : @HOL.FreeEnv _ (families H).toHOL) :
    letI := (families H).toHOL
    letI := m
    let d := wrapper decl k l f
    (∃ v, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (d.ref (Γ := []) Fin.elim0).lower.tm
      (d.scheme.type.subst Fin.elim0).lower v ∧ HEq v (resize H k l)) ↔
      (kernelRoom _).Sat (.mk ⟨families H, m⟩) (d.equation Fin.elim0).lower := by
  let K := KernelModel.mk (families H) m
  let d := wrapper decl k l f
  let M := (K.restrict d.target).reduct d.inclusion
  have value : native H m decl k l = resize H k l :=
    funext fun x => ext H l (fun i => (ok x i).trans (resize_law H k l x i).symm)
  have body : HEq (d.meaning M Fin.elim0) (resize H k l) :=
    ((ref decl k l).closed_subst_ground M Fin.elim0).trans (heq_of_eq value)
  exact d.eval_heq_iff (Γ := []) K Fin.elim0 body ν (@HOL.emptyBoundEnv _ K.families.toHOL)

theorem clients : ∃ m : @HOL.TermModel _ _ (families H).toHOL,
    (∀ k l, Law H k l (native H m (visible O) k l)) ∧
    (∀ w τ, (kernelRoom _).Sat (.mk ⟨families H, m⟩) ((client O w).equation τ).lower) := by
  let S := Signature.empty (ops O)
  let empty := Model.empty (families H)
  obtain ⟨m, _, law⟩ := models H empty.toKernel.terms (S := S) rfl
  let M := (KernelModel.mk (families H) m).restrict (sig O)
  have inj : Function.Injective (fun w => (client O w).key) := by
    intro i j h
    cases i <;> cases j <;> first | rfl | simp [client, wrapper, clientName, clientKey] at h
  obtain ⟨⟨G, m'⟩, parent, child⟩ := Definition.parallel_models (client O) M inj
  have fam : G = families H := congrArg Model.families parent
  subst G
  refine ⟨m', fun k l => ?_, fun w τ => ?_⟩
  · let t := ref (visible O) k l
    have eq : native H m' (visible O) k l = native H m (visible O) k l :=
      eq_of_heq ((congrArg (fun N => HEq (t.closed N) (t.closed M)) parent).mpr .rfl)
    rw [eq]; exact law k l
  · rw [sat_lower, child]
    exact (client O w).expand_models M τ

theorem extend_clients :
    ∃ m' : @HOL.TermModel _ _ (families H).toHOL,
      (∀ S : Signature (ops O), (∀ q ∈ keys, S.lookup q = none) →
        (KernelModel.mk (families H) m').restrict S = (KernelModel.mk (families H) m).restrict S) ∧
      (∀ k l, Law H k l (native H m' (visible O) k l)) ∧
      (∀ w τ, (kernelRoom _).Sat (.mk ⟨families H, m'⟩) ((client O w).equation τ).lower) := by
  let _ := (families H).toHOL
  obtain ⟨n, law, holds⟩ := clients H
  let K : KernelModel (ops O) := ⟨families H, { denote := fun
    | .const c, t, h => @HOL.TermModel.denote _ _ _ (if c.key ∈ keys then n else m) (.const c) t h }⟩
  have same (p : @HOL.TermModel _ _ (families H).toHOL) (S : Signature (ops O))
      (hp : ∀ q s, S.lookup q = some s → (if q ∈ keys then n else m) = p) :
      K.restrict S = (KernelModel.mk (families H) p).restrict S := by
    unfold KernelModel.restrict
    congr 1
    funext q s h σ
    exact congrArg (fun x => @HOL.TermModel.denote _ _ _ x (.const ⟨q, s, σ⟩) _ rfl) (hp q s h)
  refine ⟨K.terms, fun S free => same m S ?_, fun k l => ?_, fun w τ => ?_⟩
  · intro q s h
    exact ite_eq_right (fun mem => by rw [free q mem] at h; cases h)
  · exact law k l
  · rw [sat_lower, same n]
    · exact (sat_lower _ _).mp (holds w τ)
    · intro q s h
      apply ite_eq_left
      by_cases hq : q = (client O w).key
      · subst q
        cases w <;> simp [keys, client, wrapper, clientName]
      by_contra absent
      have hk : q ≠ key := fun e => absent (e.symm ▸ List.mem_cons_self)
      simp [Definition.target, Definition.name, FreshName.declare, sig, Signature.empty, fresh, name, hq, hk] at h

variable (narrow : Law H 6 5 (native H m decl 6 5))
  (widen : Law H 5 6 (native H m decl 5 6))

include narrow widen in
theorem roundTrip32 (x : Vector H 5) : native H m decl 6 5 (native H m decl 5 6 x) = x := by
  obtain ⟨b, rfl⟩ := (equiv H 5).surjective x
  change native H m decl 6 5 (native H m decl 5 6 (bits H 5 b)) = bits H 5 b
  rw [(law_iff H 5 6 _).1 widen, (law_iff H 6 5 _).1 narrow,
    Lem.Library.Numbers.Conversions.narrow_wide (by decide)]

include narrow widen in
theorem roundTrip64_iff (x : BitVec 64) :
    native H m decl 5 6 (native H m decl 6 5 (bits H 6 x)) = bits H 6 x ↔
      -2 ^ 31 ≤ x.toInt ∧ x.toInt < 2 ^ 31 := by
  erw [(law_iff H 6 5 _).1 narrow, (law_iff H 5 6 _).1 widen, (bits_injective H 6).eq_iff]
  exact Lem.Library.Numbers.Conversions.wide_narrow_iff (w := 32) (by decide) (by decide) x

end Silmaril.Proofs.Logic.HOL4.FromLem.Word.Signed
