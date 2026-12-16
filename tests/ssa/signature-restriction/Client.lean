module

import Silmaril.SSA.SignatureRestriction.Thms

/-! Public uses of signature restriction on Neel Krishnaswami's SC heap. -/

open SSA SSA.Nom SSA.Designated.Ref SSA.Designated.SC
open SSA.SignatureRestriction SSA.SignatureRestriction.Coins
open scoped SSA.ProdAlg

local notation "p" => restriction (B := baseDes) merge heap rfl rfl
local notation "a" => SignatureTransport.Restriction.annotations (N := thrDes) p std

-- The same annotation map as for derivations, including a non-injective map of sorts.
example : merge.base (.loc, true) = merge.base (.loc, false) := rfl

example : coin false ≠ coin true ∧ (a).term (coin false) = (a).term (coin true) :=
  ⟨different, same_image⟩

example : PoolEqAt (coin false) (coin true) .emp := coins_equal

example : CValidReg exits (coin true) .emp := by
  have hc := (validReg_iff (B := baseDes) (N := thrDes) merge heap rfl rfl std exits (coin false) .emp).mpr coin_valid
  rw [same_image] at hc
  exact (validReg_iff (B := baseDes) (N := thrDes) merge heap rfl rfl std exits (coin true) .emp).mp hc

-- Strict and independently chosen ghost sorts.
example (k : Bool) :
    (specification (B := baseDes) (k := k) merge heap rfl rfl
      Designated.SC.Std.flipSpec .unit rfl).Valid False :=
  specification_valid (B := baseDes) (k := k) merge heap rfl rfl
    Designated.SC.Std.flipSpec .unit rfl Designated.SC.Std.flipSpec_valid

example (k : Bool) : (Coins.spec k).Valid False := coin_contract k

-- No client-side proof of safety, absence of other opcodes or finite execution.
example (k : Bool) (w : Heap ℕ) :
    model.Mt.withSched.Blocked (run (St.init (Tree.forget ((coin k).den PUnit.unit)))) w ↔
      heap.Mt.withSched.Blocked (run (St.init (Tree.forget (((a).term (coin k)).den PUnit.unit)))) w :=
  (scheduled_reg (B := baseDes) (N := thrDes) merge heap rfl rfl std
    SSA.Std.equivariantD16 (coin k) PUnit.unit w).blocked

example (w : Heap ℕ) :
    model.Mt.withSched.out (run (St.init (Tree.forget ((coin false).den PUnit.unit)))) w =
      model.Mt.withSched.out (run (St.init (Tree.forget ((coin true).den PUnit.unit)))) w := by
  have eq := fun k => (scheduled_reg (B := baseDes) (N := thrDes) merge heap rfl rfl std
    SSA.Std.equivariantD16 (coin k) PUnit.unit w).outcomes
  have hf := eq false
  rw [same_image] at hf
  exact hf.trans (eq true).symm

-- A nonempty family of source axioms. There is no uniqueness requirement
-- on the original opcodes and no assumption on the source effect algebra.
private def coincident : CAx thr :=
  fun _ r u _ => (a).term r = (a).term u

example : coincident exits (coin false) (coin true) .emp := same_image

local notation "e₀" => equivariant (B := baseDes) merge heap rfl rfl SSA.Std.equivariantD16
local notation "i₀" => noInvent (B := baseDes) merge heap rfl rfl SSA.Std.noInventD16
local notation "l₀" => localActions (B := baseDes) merge heap rfl rfl SSA.Std.localActD16

example (E : CEffAlg thr) :
    (EqSem.ofTEq thr e₀ i₀ Heap.w1).Sat (EffSem.std e₀ i₀ Heap.w1 l₀) E coincident false := by
  apply (innerSat_iff (B := baseDes) (N := thrDes) merge heap rfl rfl std
    SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 coincident).mpr
  intro Γ ξ L J r u H he hr _
  change term (B := baseDes) (N := thrDes) merge heap rfl rfl std r =
    term (B := baseDes) (N := thrDes) merge heap rfl rfl std u at he
  rw [← he]
  exact (ceqReg_ofTEq_iff_teqAt SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1).mp
    (CEqReg.refl SSA.Std.equivariantD16 Heap.w1 hr)

-- The raw fork counterexample becomes safe once zero is known.
local notation "emptyPart" => (SepAlg.emp (self := NomSepAlg.toSepAlg ℕ) : SSA.Part ℕ (Heap ℕ) (SSA.Std.Fml ℕ))

example : ∃ t : thr.Tr (model.lab (.arr (.sum .unit .unit))),
    ¬ model.Mt.SafeDRev thr.sem (fun _ => Set.univ) (fun _ => ∅) ∅ t emptyPart ∧
      model.Mt.SafeDRev thr.sem (fun _ => Set.univ) (fun _ => ∅) {0} t emptyPart := by
  obtain ⟨t, ht, hn, hm⟩ := root_support_matters
  refine ⟨t, hn, ?_⟩
  erw [threadMachine (B := baseDes) merge heap rfl rfl]
  apply safe_back (actionReplies (B := baseDes) merge heap rfl rfl) ht
  exact hm.unfold.safe.weaken (Finset.empty_subset _) (fun _ _ _ => subset_rfl)
    (fun _ _ _ => subset_rfl)
