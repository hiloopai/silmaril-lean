module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Domain

public section

namespace Silmaril.Logic.Isabelle.Logics.HOLCF.Proofs

open OmegaCompletePartialOrder Semantics HOLLight

universe u
variable {I D C : Type u} {R : Operations I D C}

theorem ascending_iff [Preorder D] (Y : ℕ → D) : Ascending Y ↔ Monotone Y :=
  ⟨monotone_nat_of_le_succ, fun h n => h (Nat.le_succ n)⟩

theorem cont_iff {A B : Type*} [OmegaCompletePartialOrder A] [OmegaCompletePartialOrder B]
    (f : A → B) : Cont f ↔ ωScottContinuous f := by
  refine ⟨?_, fun h c => h.isLUB (c := c)⟩
  rintro h _ ⟨c, rfl⟩ _ _ x hx
  rw [ωSup_eq_of_isLUB hx, ← Set.range_comp]
  exact h c

private theorem index_exists (h : ∀ l, R.law l) :
    ∃ e : ℕ ≃ I, e 0 = R.zero ∧ ∀ n, e (n + 1) = R.suc (e n) := by
  let a : ℕ → I := fun n => R.suc^[n] R.zero
  have step (n) : a (n + 1) = R.suc (a n) := Function.iterate_succ_apply' _ _ _
  have inj : Function.Injective a := by
    intro m
    induction m with
    | zero =>
      intro n hn
      cases n with
      | zero => rfl
      | succ n => exact (h .sucNeZero _ ((step n).symm.trans hn.symm)).elim
    | succ m ih =>
      intro n hn
      cases n with
      | zero => exact (h .sucNeZero _ ((step m).symm.trans hn)).elim
      | succ n =>
        rw [step, step] at hn
        exact congrArg Nat.succ (ih (h .sucInj _ _ hn))
  have sur : Function.Surjective a := by
    have reach := h .natInd (fun i => Carrier.ofProp (∃ n, a n = i))
    simp only [Carrier.truth_ofProp] at reach
    exact reach ⟨0, rfl⟩ fun _ ⟨n, hn⟩ => ⟨n + 1, (step n).trans (congrArg R.suc hn)⟩
  exact ⟨Equiv.ofBijective a ⟨inj, sur⟩, rfl, step⟩

section Order

variable [PartialOrder D] (e : ℕ ≃ I)
  (hs : ∀ n, e (n + 1) = R.suc (e n)) (hr : ∀ x y, R.le x y ↔ x ≤ y)

include hr hs in
private theorem chain_iff (Y : I → D) :
    R.chain Y ↔ Monotone (fun n => Y (e n)) := by
  rw [← ascending_iff]
  constructor
  · intro h n
    change Y (e n) ≤ Y (e (n + 1))
    rw [hs]
    exact (hr _ _).mp (h _)
  · intro h i
    obtain ⟨n, rfl⟩ := e.surjective i
    rw [← hs, hr]
    exact h n

include hr in
private theorem lub_iff (Y : I → D) (x : D) :
    R.isLub Y x ↔ IsLUB (Set.range (fun n => Y (e n))) x := by
  have upper (z : D) : (∀ i, R.le (Y i) z) ↔ z ∈ upperBounds (Set.range (fun n => Y (e n))) :=
    ⟨fun h _ ⟨n, hn⟩ => hn ▸ (hr _ _).mp (h _), fun h i =>
      (hr _ _).mpr (h ⟨e.symm i, congrArg Y (e.apply_symm_apply i)⟩)⟩
  simp only [Operations.isLub, ↓upper, hr]
  exact ⟨fun h => ⟨(h x).mpr le_rfl, fun z => (h z).mp⟩,
    fun h z => ⟨fun hz => h.2 hz, fun hx _ hy => (h.1 hy).trans hx⟩⟩

include hs hr in
private theorem forall_chain (P : (I → D) → Prop) :
    (∀ Y, R.chain Y → P Y) ↔ ∀ c : Chain D, P (fun i => c (e.symm i)) := by
  constructor
  · intro h c
    apply h _ ((chain_iff e hs hr _).mpr ?_)
    simp only [Equiv.symm_apply_apply]
    exact c.monotone
  · intro h Y hy
    let c : Chain D := ⟨⟨_, (chain_iff e hs hr Y).mp hy⟩⟩
    have hc : (fun i => c (e.symm i)) = Y := funext fun i => congrArg Y (e.apply_symm_apply i)
    exact hc ▸ h c

include hs hr in
private theorem cpo_iff : R.law .cpo ↔
    ∀ c : Chain D, IsLUB (Set.range c) (R.lub (fun i => c (e.symm i))) := by
  unfold Operations.law
  rw [forall_chain e hs hr]
  simp only [lub_iff e hr, Equiv.symm_apply_apply]

end Order

section Cpo

variable [OmegaCompletePartialOrder D] (e : ℕ ≃ I)
  (hs : ∀ n, e (n + 1) = R.suc (e n)) (hr : ∀ x y, R.le x y ↔ x ≤ y)
  (hl : ∀ c : Chain D, R.lub (fun i => c (e.symm i)) = ωSup c)

include hs hr hl in
private theorem cont_law_iff :
    R.law .contDef ↔ ∀ f, Carrier.Truth (R.cont f) ↔ ωScottContinuous f := by
  unfold Operations.law
  simp only [forall_chain e hs hr, lub_iff e hr, Equiv.symm_apply_apply, hl, ← cont_iff, Cont]

include hs hr hl in
private theorem adm_law_iff :
    R.law .admDef ↔ ∀ P, Carrier.Truth (R.adm P) ↔ Domain.ChainClosed {x | Carrier.Truth (P x)} := by
  have all (P : D → Carrier.bool.{u}) (c : Chain D) :
      (∀ i, Carrier.Truth (P (c (e.symm i)))) ↔ ∀ n, Carrier.Truth (P (c n)) :=
    ⟨fun h n => by simpa using h (e n), fun h i => h (e.symm i)⟩
  unfold Operations.law
  simp only [forall_chain e hs hr, hl, all, Domain.ChainClosed, Set.mem_ofPred_eq]

include hl in
private theorem kleene [OrderBot D] (hb : R.bottom = ⊥) (F : C) (g : D →𝒄 D)
    (hi : ∀ x n, R.iterate F x (e n) = g^[n] x) :
    R.lub (R.iterate F R.bottom) = Domain.fixHom g := by
  have he : R.iterate F R.bottom = fun i => Domain.kleeneChain (g : D →o D) (e.symm i) := by
    funext i
    obtain ⟨n, rfl⟩ := e.surjective i
    rw [hi, hb, e.symm_apply_apply]
    rfl
  rw [he, hl]
  rfl

end Cpo

theorem of_laws (h : ∀ l, R.law l) : Nonempty (Representation R) := by
  obtain ⟨e, hz, hs⟩ := index_exists h
  let po : PartialOrder D := {
    le := R.le
    le_refl := h .belowRefl
    le_trans := h .belowTrans
    le_antisymm := h .belowAntisym }
  have hr : ∀ x y, R.le x y ↔ x ≤ y := fun _ _ => Iff.rfl
  have hl := (cpo_iff e hs hr).mp (h .cpo)
  let cpo : OmegaCompletePartialOrder D := Domain.ofChainComplete fun c => ⟨_, hl c⟩
  let pointed : OrderBot D := { bot := R.bottom, bot_le := h .minimal }
  have lub (c : Chain D) : R.lub (fun i => c (e.symm i)) = ωSup c :=
    (hl c).unique (isLUB_range_ωSup c)
  have cont := (cont_law_iff e hs hr lub).mp (h .contDef)
  let maps : C ≃ (D →𝒄 D) := {
    toFun := fun F => ContinuousHom.ofFun (R.rep F) ((cont _).mp (h .repCont F))
    invFun := fun g => R.abs g
    left_inv := h .absRep
    right_inv := fun g => DFunLike.ext' (h .repAbs g ((cont _).mpr g.ωScottContinuous)) }
  have hi (F x n) : R.iterate F x (e n) = (maps F)^[n] x := by
    induction n with
    | zero => rw [hz, h .iterateZero F x, Function.iterate_zero_apply]
    | succ n ih =>
      rw [hs, h .iterateSuc F x, ih, Function.iterate_succ_apply']
      rfl
  exact ⟨{ index := e, maps := maps, zero := hz, suc := hs, below := hr, bottom := rfl,
           lub := lub, cont := cont, adm := (adm_law_iff e hs hr lub).mp (h .admDef),
           rep := fun _ => rfl, abs := fun _ => rfl, iterate := hi,
           fix := fun F => (h .fixDef F).trans (kleene e lub rfl F (maps F) (hi F)) }⟩

theorem laws (r : Representation R) (l : Law) : R.law l := by
  let _ := r.cpo
  let _ := r.pointed
  cases l with
  | sucNeZero =>
    intro i
    obtain ⟨n, rfl⟩ := r.index.surjective i
    rw [← r.suc, ← r.zero]
    exact fun h => Nat.succ_ne_zero n (r.index.injective h)
  | sucInj =>
    intro i j
    obtain ⟨n, rfl⟩ := r.index.surjective i
    obtain ⟨m, rfl⟩ := r.index.surjective j
    rw [← r.suc, ← r.suc]
    exact fun h => congrArg _ (Nat.succ.inj (r.index.injective h))
  | natInd =>
    intro P hz hs i
    obtain ⟨n, rfl⟩ := r.index.surjective i
    induction n with
    | zero => rwa [r.zero]
    | succ n ih => rw [r.suc]; exact hs _ ih
  | belowRefl => exact fun x => (r.below _ _).mpr le_rfl
  | belowTrans => simp only [Operations.law, r.below]; exact fun _ _ _ => le_trans
  | belowAntisym => simp only [Operations.law, r.below]; exact fun _ _ => le_antisymm
  | minimal => simp only [Operations.law, r.below, r.bottom]; exact fun _ => bot_le
  | cpo =>
    refine (cpo_iff r.index r.suc r.below).mpr fun c => ?_
    rw [r.lub]
    exact isLUB_range_ωSup c
  | contDef => exact (cont_law_iff r.index r.suc r.below r.lub).mpr r.cont
  | admDef => exact (adm_law_iff r.index r.suc r.below r.lub).mpr r.adm
  | repCont => intro F; rw [r.rep, r.cont]; exact (r.maps F).ωScottContinuous
  | repAbs =>
    intro f hf
    let g := ContinuousHom.ofFun f ((r.cont _).mp hf)
    change R.rep (R.abs g) = ⇑g
    rw [r.abs, r.rep, r.maps.apply_symm_apply]
  | absRep => intro F; rw [r.rep, r.abs, r.maps.symm_apply_apply]
  | iterateZero => intro F x; rw [← r.zero, r.iterate, Function.iterate_zero_apply]
  | iterateSuc =>
    intro F x i
    obtain ⟨n, rfl⟩ := r.index.surjective i
    rw [← r.suc, r.iterate, r.iterate, r.rep, Function.iterate_succ_apply']
  | fixDef =>
    intro F
    rw [r.fix, kleene r.index r.lub r.bottom F (r.maps F) (r.iterate F)]

private theorem function_rules (r : Representation R) : R.rule .fixCont ∧ R.rule .lubApp := by
  let _ := r.cpo
  let _ := r.pointed
  have lub (Y : I → D) (c : Chain D) (he : ∀ n, Y (r.index n) = c n) : R.lub Y = ωSup c := by
    rw [← r.lub]
    apply congrArg R.lub
    funext i
    simpa only [r.index.apply_symm_apply] using he (r.index.symm i)
  have maps (Fs : I → C) (h : R.mapChain Fs) :
      ∃ c : Chain (D →𝒄 D), (∀ n, r.maps (Fs (r.index n)) = c n) ∧
        r.maps (R.mapLub Fs) = ωSup c := by
    have hm : Monotone (fun n => r.maps (Fs (r.index n))) :=
      monotone_nat_of_le_succ fun n x => by
        have hx := (r.below _ _).mp (h (r.index n) x)
        rwa [← r.suc, r.rep, r.rep] at hx
    let c : Chain (D →𝒄 D) := ⟨⟨_, hm⟩⟩
    refine ⟨c, fun _ => rfl, ?_⟩
    have he : (fun x => R.lub (fun i => R.rep (Fs i) x)) = ⇑(ωSup c) := by
      funext x
      rw [Domain.continuousHom_ωSup_apply]
      exact lub _ _ fun n => congrFun (r.rep _) x
    rw [Operations.mapLub, he, r.abs, r.maps.apply_symm_apply]
  constructor
  · intro Fs hf
    obtain ⟨c, hc, hl⟩ := maps Fs hf
    rw [r.fix, hl, Domain.fixHom.continuous]
    exact (lub _ _ fun n => (r.fix _).trans (congrArg Domain.fixHom (hc n))).symm
  · intro Fs Y hf hy
    obtain ⟨c, hc, hl⟩ := maps Fs hf
    let d : Chain D := ⟨⟨_, (chain_iff r.index r.suc r.below Y).mp hy⟩⟩
    let cd : Chain ((D →𝒄 D) × D) :=
      ⟨⟨fun n => (c n, d n), fun _ _ h => ⟨c.monotone h, d.monotone h⟩⟩⟩
    rw [r.rep, hl, lub Y d (fun _ => rfl)]
    change _ = Domain.evalHom' (ωSup cd)
    rw [Domain.evalHom'.continuous]
    refine lub _ _ fun n => ?_
    rw [r.rep, hc]
    rfl

theorem rules (r : Representation R) (k : Rule) : R.rule k := by
  let _ := r.cpo
  let _ := r.pointed
  cases k with
  | beta => exact fun f x hf => congrFun (laws r .repAbs f hf) x
  | mono =>
    simp only [Operations.rule, r.rep, r.below]
    exact fun F _ _ h => (r.maps F).monotone h
  | fixCont => exact (function_rules r).1
  | lubApp => exact (function_rules r).2
  | fixEq => intro F; rw [r.fix, r.rep]; exact (Domain.fix_eq _).symm
  | fixLeastBelow =>
    simp only [Operations.rule, r.fix, r.rep, r.below]
    exact fun _ _ h => Domain.fix_le h
  | iterateBelowFix =>
    intro F i
    obtain ⟨n, rfl⟩ := r.index.surjective i
    rw [r.iterate, r.bottom, r.fix, r.below]
    exact Domain.iterate_le_fix _ _
  | fixInd =>
    simp only [Operations.rule, r.adm, r.bottom, r.fix, r.rep]
    exact fun F P ha hb hs => Domain.fix_induction (f := r.maps F)
      (P := fun x => Carrier.Truth (P x)) hb ha hs

theorem standard_rep [OmegaCompletePartialOrder D] [OrderBot D] :
    Nonempty (Representation (standard D)) := by
  refine ⟨{ index := Equiv.ulift.symm, maps := Equiv.refl _, zero := rfl, suc := fun _ => rfl,
            below := fun _ _ => Carrier.truth_ofProp _, bottom := rfl, lub := ?_,
            cont := fun _ => Carrier.truth_ofProp _, adm := fun _ => Carrier.truth_ofProp _,
            rep := fun _ => rfl, abs := ?_, iterate := fun _ _ _ => rfl, fix := fun _ => rfl }⟩
  · intro c
    have hc : Monotone (fun n => c n) := c.monotone
    exact dite_eq_left hc
  · intro g
    exact dite_eq_left g.ωScottContinuous

end Silmaril.Logic.Isabelle.Logics.HOLCF.Proofs
