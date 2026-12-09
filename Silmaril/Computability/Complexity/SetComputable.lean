module

public import Silmaril.Computability.Complexity.Set
public import Mathlib.Computability.RE

@[expose] public section

namespace Silmaril.Computability.Complexity.ClassSet

open Silmaril.Computability
open Silmaril.Computability.Pds.Represent
open Silmaril.Logic.Arithmetic
open Function

instance uInt8Primcodable : Primcodable UInt8 :=
  Primcodable.ofEquiv (Fin 256) {
    toFun := fun b => b.toFin.cast (by decide)
    invFun := fun b => UInt8.ofNat b.1
    left_inv := by intro b; exact UInt8.toFin_inj.mp (by simp [UInt8.ofNat_toNat])
    right_inv := by intro b; apply Fin.ext; simp }

/-! ## Total computable characteristic functions -/

def ComputableSet (L : NatSet) : Prop :=
  ∃ characteristic : Nat → Bool, Computable characteristic ∧
    ∀ n, characteristic n = true ↔ n ∈ L

def COMPUTABLE : Class := {L | ComputableSet L}

@[simp] theorem mem_COMPUTABLE {L : NatSet} : L ∈ COMPUTABLE ↔ ComputableSet L := Iff.rfl

def ComputableBits (L : BitSet) : Prop :=
  ∃ characteristic : Bits → Bool, Computable characteristic ∧
    ∀ bs, characteristic bs = true ↔ bs ∈ L

def ComputableBytes (L : ByteSet) : Prop :=
  ∃ characteristic : Bytes → Bool, Computable characteristic ∧
    ∀ bs, characteristic bs = true ↔ bs ∈ L

def COMPUTABLEBits : Set BitSet := {L | ComputableBits L}

def COMPUTABLEBytes : Set ByteSet := {L | ComputableBytes L}

abbrev BitsCOMPUTABLE : Set BitSet := COMPUTABLEBits

abbrev BytesCOMPUTABLE : Set ByteSet := COMPUTABLEBytes

structure CodecLawful {α : Type*} (encode : α → Nat) (decode : Nat → Option α) : Prop where
  decode_encode : ∀ a, decode (encode a) = some a
  decode_iff : ∀ n a, decode n = some a ↔ encode a = n

def codecLanguage {α : Type*} (decode : Nat → Option α) (L : Set α) : NatSet :=
  {n | ∃ a, decode n = some a ∧ a ∈ L}

theorem codecLanguage_eq_of_lawful {α : Type*} {encode : α → Nat}
    {decode : Nat → Option α} (lawful : CodecLawful encode decode) (L : Set α) :
    codecLanguage decode L = {n | ∃ a, encode a = n ∧ a ∈ L} := by
  ext n
  constructor
  · rintro ⟨a, ha, hL⟩
    exact ⟨a, (lawful.decode_iff n a).mp ha, hL⟩
  · rintro ⟨a, ha, hL⟩
    exact ⟨a, (lawful.decode_iff n a).mpr ha, hL⟩

theorem computableSet_codecLanguage {α : Type*} [Primcodable α]
    {decode : Nat → Option α}
    {L : Set α} (hdecode : Computable decode)
    (hL : ∃ characteristic : α → Bool, Computable characteristic ∧
      ∀ a, characteristic a = true ↔ a ∈ L) :
    ComputableSet (codecLanguage decode L) := by
  obtain ⟨f, hf, hL⟩ := hL
  let characteristic : Nat → Bool := fun n => ((decode n).map f).getD false
  have hcharacteristic : Computable characteristic := by
    dsimp [characteristic]
    exact Computable.option_getD
      (Computable.option_map hdecode (hf.comp Computable.snd |>.to₂)) (Computable.const false)
  refine ⟨characteristic, hcharacteristic, fun n => ?_⟩
  cases h : decode n with
  | none => simp [characteristic, h, codecLanguage]
  | some a =>
      simp only [characteristic, h, Option.map_some, Option.getD_some]
      constructor
      · intro ha
        exact ⟨a, h, (hL a).mp ha⟩
      · rintro ⟨b, hb, hmem⟩
        have hab : a = b := Option.some.inj (h.symm.trans hb)
        subst b
        exact (hL a).mpr hmem

theorem bitsCodec_lawful :
    CodecLawful encodeBits decodeBits := by
  constructor
  · exact decodeBits_encodeBits
  · intro n bs
    exact decodeBits_eq_some_iff n bs

theorem bytesCodec_lawful :
    CodecLawful Carrier.natCode Carrier.natDecode := by
  constructor
  · exact Carrier.natDecode_natCode
  · intro n bs
    exact Carrier.natDecode_eq_some_iff

theorem computableSet_bitsNatLanguage_of_computableCodec
    (hdecode : Computable decodeBits) (L : BitSet) (hL : ComputableBits L) :
    ComputableSet (bitsNatLanguage L) := by
  change ComputableSet {n | ∃ a, encodeBits a = n ∧ a ∈ L}
  rw [← codecLanguage_eq_of_lawful bitsCodec_lawful L]
  exact computableSet_codecLanguage hdecode hL

theorem computableSet_bytesNatLanguage_of_computableCodec
    (hdecode : Computable Carrier.natDecode) (L : ByteSet) (hL : ComputableBytes L) :
    ComputableSet (bytesNatLanguage L) := by
  change ComputableSet {n | ∃ a, Carrier.natCode a = n ∧ a ∈ L}
  rw [← codecLanguage_eq_of_lawful bytesCodec_lawful L]
  exact computableSet_codecLanguage hdecode hL

theorem computableSet_iff_pred {L : NatSet} :
    ComputableSet L ↔ ComputablePred (fun n => n ∈ L) := by
  constructor
  · rintro ⟨f, hf, hL⟩
    rw [ComputablePred.computable_iff]
    refine ⟨f, hf, funext fun n => ?_⟩
    apply propext
    exact (hL n).symm
  · intro h
    obtain ⟨f, hf, hL⟩ := ComputablePred.computable_iff.mp h
    refine ⟨f, hf, fun n => ?_⟩
    exact Iff.of_eq (congrFun hL n).symm

theorem computableSet_compl {L : NatSet} (hL : ComputableSet L) :
    ComputableSet Lᶜ := by
  apply computableSet_iff_pred.mpr
  simpa only [Set.mem_compl_iff] using (computableSet_iff_pred.mp hL).not

theorem computableSet_union {A B : NatSet} (hA : ComputableSet A)
    (hB : ComputableSet B) : ComputableSet (A ∪ B) := by
  obtain ⟨f, hf, hfa⟩ := ComputablePred.computable_iff.mp
    (computableSet_iff_pred.mp hA)
  obtain ⟨g, hg, hgb⟩ := ComputablePred.computable_iff.mp
    (computableSet_iff_pred.mp hB)
  apply computableSet_iff_pred.mpr
  rw [ComputablePred.computable_iff]
  refine ⟨fun n => f n || g n, Primrec.or.to_comp.comp hf hg, funext fun n => ?_⟩
  apply propext
  simp only [Set.mem_union, Bool.or_eq_true]
  rw [congrFun hfa n, congrFun hgb n]

theorem computableSet_inter {A B : NatSet} (hA : ComputableSet A)
    (hB : ComputableSet B) : ComputableSet (A ∩ B) := by
  obtain ⟨f, hf, hfa⟩ := ComputablePred.computable_iff.mp
    (computableSet_iff_pred.mp hA)
  obtain ⟨g, hg, hgb⟩ := ComputablePred.computable_iff.mp
    (computableSet_iff_pred.mp hB)
  apply computableSet_iff_pred.mpr
  rw [ComputablePred.computable_iff]
  refine ⟨fun n => f n && g n, Primrec.and.to_comp.comp hf hg, funext fun n => ?_⟩
  apply propext
  simp only [Set.mem_inter_iff, Bool.and_eq_true]
  rw [congrFun hfa n, congrFun hgb n]

theorem computableSet_diff {A B : NatSet} (hA : ComputableSet A)
    (hB : ComputableSet B) : ComputableSet (A \ B) := by
  exact computableSet_inter hA (computableSet_compl hB)

theorem computableSet_preimage {A : NatSet} {f : Nat → Nat}
    (hA : ComputableSet A) (hf : Computable f) :
    ComputableSet (f ⁻¹' A) := by
  obtain ⟨g, hg, hA⟩ := ComputablePred.computable_iff.mp
    (computableSet_iff_pred.mp hA)
  apply computableSet_iff_pred.mpr
  rw [ComputablePred.computable_iff]
  refine ⟨fun n => g (f n), hg.comp hf, funext fun n => ?_⟩
  exact congrFun hA (f n)

theorem computableSet_shift_preimage (A : NatSet) (c : Nat)
    (hA : ComputableSet A) :
    ComputableSet ((fun n => n + c) ⁻¹' A) :=
  computableSet_preimage hA (Primrec.nat_add.to_comp.comp Computable.id (Computable.const c))

def shiftImage (c : Nat) (A : NatSet) : NatSet := (fun n => n + c) '' A

theorem mem_shiftImage_iff (c : Nat) (A : NatSet) (n : Nat) :
    n ∈ shiftImage c A ↔ c ≤ n ∧ n - c ∈ A := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Nat.le_add_left c a, by simpa using ha⟩
  · rintro ⟨hn, ha⟩
    exact ⟨n - c, ha, by simp [Nat.sub_add_cancel hn]⟩

theorem computableSet_shiftImage (A : NatSet) (c : Nat)
    (hA : ComputableSet A) : ComputableSet (shiftImage c A) := by
  obtain ⟨f, hf, hA⟩ := hA
  refine ⟨fun n => bif decide (c ≤ n) then f (n - c) else false, ?_, ?_⟩
  · apply Computable.cond
    · exact (Primrec.nat_le.decide.to_comp.comp (Computable.const c) Computable.id)
    · exact hf.comp (Primrec.nat_sub.to_comp.comp Computable.id (Computable.const c))
    · exact Computable.const false
  · intro n
    rw [mem_shiftImage_iff]
    by_cases hn : c ≤ n
    · simp [hn, hA]
    · simp [hn]

/-! Bounded search gives an effective Minkowski sum for arbitrary total
computable characteristic functions. -/

def boundedOrAux (p : Nat → Nat → Bool) (target limit : Nat) : Bool :=
  Nat.rec (p 0 target) (fun i previous => previous || p (i + 1) target) limit

def boundedOr (p : Nat → Nat → Bool) (n : Nat) : Bool := boundedOrAux p n n

theorem boundedOr_eq_true_iff (p : Nat → Nat → Bool) (n : Nat) :
    boundedOr p n = true ↔ ∃ i ≤ n, p i n = true := by
  have aux : ∀ limit target, boundedOrAux p target limit = true ↔
      ∃ i ≤ limit, p i target = true := by
    intro limit
    induction limit with
    | zero =>
        intro target
        simp [boundedOrAux]
    | succ limit ih =>
        intro target
        simp only [boundedOrAux, Bool.or_eq_true]
        change boundedOrAux p target limit = true ∨ p (limit + 1) target = true ↔ _
        rw [ih target]
        constructor
        · rintro (⟨i, hi, hp⟩ | hp)
          · exact ⟨i, hi.trans (Nat.le_succ _), hp⟩
          · exact ⟨limit + 1, Nat.le_refl _, hp⟩
        · rintro ⟨i, hi, hp⟩
          exact (Nat.lt_or_eq_of_le hi).elim
            (fun h => Or.inl ⟨i, Nat.lt_succ_iff.mp h, hp⟩)
            (fun h => Or.inr (h ▸ hp))
  exact aux n n

theorem computable_boundedOr {p : Nat → Nat → Bool} (hp : Computable₂ p) :
    Computable (fun n => boundedOr p n) := by
  have hbase : Computable (fun n => p 0 n) :=
    hp.comp (Primrec.const 0 |>.to_comp) Computable.id
  have hstep : Computable₂ (fun (n : Nat) (q : Nat × Bool) =>
      q.2 || p (q.1 + 1) n) := by
    have hi : Computable₂ (fun (_ : Nat) (q : Nat × Bool) => q.1 + 1) :=
      (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)).to₂
    have hn : Computable₂ (fun (n : Nat) (_ : Nat × Bool) => n) :=
      Computable.fst.to₂
    have hp' : Computable₂ (fun (n : Nat) (q : Nat × Bool) => p (q.1 + 1) n) :=
      hp.comp₂ hi hn
    have previous : Computable₂ (fun (_ : Nat) (q : Nat × Bool) => q.2) :=
      (Computable.snd.comp Computable.snd).to₂
    exact Primrec.or.to_comp.comp previous hp'
  simpa [boundedOr, boundedOrAux, Function.id_def] using
    (Computable.nat_rec (f := id) (g := fun n => p 0 n)
      (h := fun n q => q.2 || p (q.1 + 1) n) Computable.id hbase hstep)

def minkowskiSum (A B : NatSet) : NatSet :=
  {n | ∃ i ≤ n, i ∈ A ∧ n - i ∈ B}

theorem computableSet_minkowskiSum {A B : NatSet} (hA : ComputableSet A)
    (hB : ComputableSet B) : ComputableSet (minkowskiSum A B) := by
  obtain ⟨f, hf, hfa⟩ := hA
  obtain ⟨g, hg, hgb⟩ := hB
  let p : Nat → Nat → Bool := fun i n => f i && g (n - i)
  have hp : Computable₂ p := by
    dsimp [p]
    have hf' : Computable₂ (fun i (_ : Nat) => f i) :=
      (hf.comp Computable.fst).to₂
    have hsub : Computable (fun q : Nat × Nat => q.2 - q.1) :=
      Primrec.nat_sub.to_comp.comp Computable.snd Computable.fst
    have hg' : Computable₂ (fun i n => g (n - i)) :=
      (hg.comp hsub).to₂
    exact Primrec.and.to_comp.comp hf' hg'
  have hb := computable_boundedOr hp
  refine ⟨fun n => boundedOr p n, hb, fun n => ?_⟩
  rw [boundedOr_eq_true_iff]
  simp [minkowskiSum, p, hfa, hgb]

def productSet (A B : NatSet) : NatSet :=
  {n | ∃ a ∈ A, ∃ b ∈ B, a * b = n}

theorem productSet_mem_iff_zero {A B : NatSet} :
    0 ∈ productSet A B ↔ (0 ∈ A ∧ B.Nonempty) ∨ (0 ∈ B ∧ A.Nonempty) := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rcases (Nat.mul_eq_zero.mp hab) with h | h
    · exact Or.inl ⟨h ▸ ha, ⟨b, hb⟩⟩
    · exact Or.inr ⟨h ▸ hb, ⟨a, ha⟩⟩
  · rintro (⟨ha, b, hb⟩ | ⟨hb, a, ha⟩)
    · exact ⟨0, ha, b, hb, Nat.zero_mul b⟩
    · exact ⟨a, ha, 0, hb, Nat.mul_zero a⟩

theorem productSet_mem_iff_pos {A B : NatSet} {n : Nat} (hn : 0 < n) :
    n ∈ productSet A B ↔
      ∃ a ≤ n, a ∈ A ∧ n % a = 0 ∧ n / a ∈ B := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    have hapos : 0 < a := by
      by_contra h
      have : a = 0 := Nat.eq_zero_of_not_pos h
      simp [this] at hab
      omega
    have hbpos : 0 < b := by
      by_contra h
      have : b = 0 := Nat.eq_zero_of_not_pos h
      simp [this] at hab
      omega
    refine ⟨a, (Nat.le_mul_of_pos_right a hbpos).trans_eq hab, ha, ?_, ?_⟩
    · rw [Nat.mod_eq_zero_of_dvd]
      exact ⟨b, hab.symm⟩
    · rw [Nat.div_eq_of_eq_mul_left (n := a) (m := n) (k := b) hapos
        (by simpa [Nat.mul_comm] using hab.symm)]
      exact hb
  · rintro ⟨a, ha, hmem, hmod, hdiv⟩
    refine ⟨a, hmem, n / a, hdiv, ?_⟩
    have h := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    simpa [Nat.mul_comm] using h

theorem computableSet_productSet {A B : NatSet} (hA : ComputableSet A)
    (hB : ComputableSet B) : ComputableSet (productSet A B) := by
  classical
  obtain ⟨f, hf, hfa⟩ := hA
  obtain ⟨g, hg, hgb⟩ := hB
  let p : Nat → Nat → Bool := fun a n =>
    f a && (decide (n % a = 0) && g (n / a))
  have hp : Computable₂ p := by
    dsimp [p]
    have hf' : Computable₂ (fun a (_ : Nat) => f a) :=
      (hf.comp Computable.fst).to₂
    have hmod : Computable₂ (fun a n => decide (n % a = 0)) := by
      exact (Primrec.eq.decide.to_comp).comp
        (Primrec.nat_mod.to_comp.comp Computable.snd Computable.fst)
        (Computable.const 0).to₂
    have hdiv : Computable₂ (fun a n => g (n / a)) := by
      exact (hg.comp (Primrec.nat_div.to_comp.comp Computable.snd Computable.fst)).to₂
    exact Primrec.and.to_comp.comp hf'
      (Primrec.and.to_comp.comp hmod hdiv)
  have hb := computable_boundedOr hp
  let zeroCase : Bool := decide ((0 ∈ A ∧ B.Nonempty) ∨ (0 ∈ B ∧ A.Nonempty))
  let char : Nat → Bool := fun n =>
    bif decide (n = 0) then zeroCase else boundedOr p n
  have hchar : Computable char := by
    dsimp [char]
    apply Computable.cond
    · exact Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 0)
    · exact Computable.const zeroCase
    · exact hb
  refine ⟨char, hchar, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    simp [char, zeroCase, productSet_mem_iff_zero]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [productSet_mem_iff_pos hnpos]
    simp [char, hn, boundedOr_eq_true_iff, p, hfa, hgb]

/-! A singleton embeds naturals into the set of languages. -/

def singletonSet (n : Nat) : NatSet := {n}

def singletonEmbedding : Nat → NatSet := singletonSet

def SingletonSets : Class := Set.range singletonSet

def FiniteSets : Class := {L | L.Finite}

abbrev SINGLETON : Class := SingletonSets

abbrev FINITE : Class := FiniteSets

theorem singletonSet_injective : Function.Injective singletonSet := by
  intro a b h
  simpa [singletonSet] using Set.ext_iff.mp h a

theorem singletonEmbedding_injective : Function.Injective singletonEmbedding :=
  singletonSet_injective

theorem singletonEmbedding_range : Set.range singletonEmbedding = SINGLETON := rfl

theorem mem_SingletonSets_iff {L : NatSet} :
    L ∈ SingletonSets ↔ ∃ n, L = singletonSet n := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩

theorem singletonSets_subset_finiteSets : SingletonSets ⊆ FiniteSets := by
  intro L hL
  obtain ⟨n, h⟩ := hL
  rw [← h]
  change (singletonSet n).Finite
  exact Set.finite_singleton n

theorem computableSet_singleton (n : Nat) : ComputableSet (singletonSet n) := by
  refine ⟨fun m => decide (m = n), ?_, ?_⟩
  · exact Primrec.eq.decide.to_comp.comp Computable.id (Computable.const n)
  · intro m
    simp [singletonSet]

theorem computableSet_finset (s : Finset Nat) : ComputableSet (s : NatSet) := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => false, Computable.const false, by simp⟩
  | @insert a s ha ih =>
      simpa [Finset.coe_insert, Set.mem_insert_iff, singletonSet] using
        computableSet_union (computableSet_singleton a) ih

theorem finiteSets_subset_COMPUTABLE : FiniteSets ⊆ COMPUTABLE := by
  intro L hL
  obtain ⟨s, hs⟩ := hL.exists_finset_coe
  rw [mem_COMPUTABLE]
  simpa [hs] using computableSet_finset s

theorem singletonSets_subset_COMPUTABLE : SingletonSets ⊆ COMPUTABLE :=
  fun L hL => by
    obtain ⟨n, h⟩ := hL
    rw [← h]
    exact computableSet_singleton n

def singletonFormula (n : Nat) : Formula 1 :=
  .equal (.var 0) (.numeral n)

theorem singletonSet_eq_firstOrderArithmeticSet (n : Nat) :
    singletonSet n = firstOrderArithmeticSet (singletonFormula n) := by
  ext m
  have evalNumeral : ∀ k, Term.eval (fun _ : Fin 1 => m) (Term.numeral k : Term 1) = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [Term.eval, ih]
  simp [singletonSet, firstOrderArithmeticSet, singletonFormula, Formula.eval, Term.eval,
    evalNumeral]

theorem singletonSets_subset_firstOrderArithmetic :
    SingletonSets ⊆ firstOrderArithmetic := by
  intro L hL
  obtain ⟨n, rfl⟩ := hL
  exact ⟨singletonFormula n, (singletonSet_eq_firstOrderArithmeticSet n).symm⟩

theorem finiteSets_subset_firstOrderArithmetic :
    FiniteSets ⊆ firstOrderArithmetic := by
  intro L hL
  obtain ⟨s, rfl⟩ := hL.exists_finset_coe
  clear hL
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨.bot, ?_⟩
      ext m
      simp [firstOrderArithmeticSet, Formula.eval]
  | @insert a s ha ih =>
      obtain ⟨φ, hφ⟩ := ih
      refine ⟨.disj (.equal (.var 0) (.numeral a)) φ, ?_⟩
      ext m
      have evalNumeral : ∀ k, Term.eval (fun _ : Fin 1 => m)
          (Term.numeral k : Term 1) = k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simp [Term.eval, ih]
      have hφm : Formula.eval (fun _ : Fin 1 => m) φ ↔ m ∈ (s : Set Nat) := by
        rw [← hφ]
        rfl
      simp [firstOrderArithmeticSet, Formula.eval, Term.eval, evalNumeral, hφm]

theorem finiteSets_closed_union :
    ∀ {A B : NatSet}, A ∈ FiniteSets → B ∈ FiniteSets → A ∪ B ∈ FiniteSets := by
  intro A B hA hB
  exact hA.union hB

theorem finiteSets_closed_inter :
    ∀ {A B : NatSet}, A ∈ FiniteSets → B ∈ FiniteSets → A ∩ B ∈ FiniteSets := by
  intro A B hA hB
  exact hA.inter_of_left B

theorem finiteSets_closed_diff :
    ∀ {A B : NatSet}, A ∈ FiniteSets → A \ B ∈ FiniteSets := by
  intro A B hA
  exact hA.sdiff

end Silmaril.Computability.Complexity.ClassSet
