module

public import Silmaril.SSA.WitnessPackets.Fresh.Thms
public import Silmaril.SSA.WitnessElimination.Combined.Thms
public import Silmaril.SSA.WitnessElimination.Reduction.Thms
public import Silmaril.SSA.WitnessViews.Examples.Thms
public import Silmaril.SSA.RuleCorrespondence.Derived
public import Silmaril.SSA.Krishnaswami.Std.Fml.Defs

/-! Independent controls on Neel Krishnaswami's original label equation.
The cell is owned and its pointer target is unowned.
See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessPackets.Fresh.Client
open SSA.Std Ref Nom RecordBasis RecordSaturation SepAlg BaseRuleRepair WitnessElimination
abbrev I := model ℕ
abbrev Loc : sig.Ty := .base .loc

private theorem equiv (π : FinPerm ℕ) (b : SBase) (a : ℕ) :
    π • named b a = named b (π a) := by cases b <;> rfl

private theorem support (b : SBase) (a : ℕ) :
    supp (𝔸 := ℕ) (named b a) = {a} := by
  cases b <;> first | exact supp_name a | exact Val.supp_name a

/-- Every witness names an atom different from both the argument
and the unowned pointer target. The latter disqualifies the old packet. -/
def input (b : SBase) : Assn I [Loc, .base b] where
  sat δ := {w | ∃ a z : ℕ, δ.1.2 = named b a ∧ δ.2 ≠ z ∧ a ≠ δ.2 ∧ a ≠ z ∧
    w = Heap.single δ.2 (.name z)}
  smul_mem π δ w h := by
    obtain ⟨a, z, e, f, g, t, rfl⟩ := h
    exact ⟨π a, π z, (congrArg (π • ·) e).trans (equiv π b a),
      fun h => f (π.toPerm.injective h), fun h => g (π.toPerm.injective h),
      fun h => t (π.toPerm.injective h), Heap.smul_single ..⟩

variable (b : SBase)

theorem sample (i : ℕ) (hi : 1 < i) :
    Heap.single (0 : ℕ) (.name 1) ∈ (input b).sat (((), named b i), 0) :=
  ⟨i, 1, rfl, Nat.zero_ne_one, Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hi), Nat.ne_of_gt hi, rfl⟩

-- The old context is empty. Only the proof of the sender knows z.
theorem enough : Enough (input b) Loc := by
  rintro γ x w ⟨_, a, z, _, d, _, _, rfl⟩
  refine ⟨z, fun k h => ?_⟩
  change k ∉ supp ((γ, (x : ℕ)), z) ∪ (Heap.single (x : ℕ) (.name z)).dom at h
  rw [supp_prod, supp_name z, Heap.single_dom] at h
  have f : k ≠ x := fun e => h (Finset.mem_union_right _ (Finset.mem_singleton.mpr e))
  have g : k ≠ z := fun e => h (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr e)))
  exact ⟨named b k, by rw [support]; exact Finset.mem_singleton_self _, k, z, rfl, d, f, g, rfl⟩

/-- Actual printed table with arbitrary use of the region schemas. -/
theorem printed {l : sig.LTy} {L : LTyR I [] l} {t u : RTm I [] l (.lab (.arr Loc))} {φ : Fx}
    (d : TypedEquation (RuleCorrespondence.baseSpecs ℕ) (HeapTypicality.effects ℕ)
      L.wk t.wk u.wk (.arr Loc (input b) φ)) :
    TypedEquation (RuleCorrespondence.baseSpecs ℕ) (HeapTypicality.effects ℕ)
      L t u (.arr Loc (hidden (input b)) φ) :=
  withTable (RuleCorrespondence.baseSpecs ℕ) (baseCode .loc) (enough b) d

private theorem eqTarget {x z a : ℕ} (h : Heap.single x (.name z) = Heap.single x (.name a)) :
    z = a := by
  have q := congrArg (fun w : Heap ℕ => w.val x) h
  rw [single_val_self, single_val_self] at q
  exact Val.name.inj (Option.some.inj q)

theorem minimal : Antichain (hidden (input b)) := by
  rintro ⟨γ, x⟩ p f w ⟨_, _, z, _, _, _, _, rfl⟩ ⟨_, _, w', _, _, _, _, rfl⟩ h
  change Join (Heap.single (x : ℕ) (.name z)) f (Heap.single (x : ℕ) (.name w')) at h
  have e := Heap.join_val h (single_val_self (x : ℕ) (.name z))
  rw [single_val_self] at e
  rw [Val.name.inj (Option.some.inj e)] at h
  exact join_cancel (join_comm h) (join_comm (join_emp _))

theorem invisible : (visible (input b)).Entails .bot := by
  rintro ⟨⟨γ, y⟩, x⟩ w ⟨⟨a, _, e, _, f, _, _⟩, h⟩
  change y = named b a at e
  change supp (𝔸 := ℕ) (x : ℕ) ⊆ supp (γ, y) at h
  rw [e, supp_prod, supp_punit, support, Finset.empty_union, supp_name, Finset.singleton_subset_iff,
    Finset.mem_singleton] at h
  exact f h.symm

/-- No packet in the released sense can cover this domain, even with
an arbitrary key sort. -/
theorem noPacket {Z : sig.Ty} (q : Packet ℕ [] Loc Z) : ¬ q.Covers (input b) := by
  intro h
  let w := Heap.single (0 : ℕ) (.name 1)
  have p : w ∈ (hidden (input b)).sat ((), 0) := ⟨_, sample b 2 (by decide)⟩
  have k : w ∈ (basis (hidden (input b))).sat ((), 0) :=
    ⟨p, fun ⟨_, _, g, ⟨_, n⟩, j⟩ => n (minimal b _ _ _ _ g p j)⟩
  rcases packet_bound h () 0 with t | t
  · obtain ⟨y, v⟩ := t k
    exact invisible b (((), y), 0) v
  · have fresh : 1 ∉ supp (𝔸 := ℕ) ((), (0 : ℕ)) ∪ w.dom := by
      simp [supp_prod, supp_punit, supp_name, w, Heap.single_dom]
    obtain ⟨y, m, a, z, e, _, _, ne, v⟩ := t w k 1 fresh
    change y = named b a at e
    rw [e, support, Finset.mem_singleton] at m
    exact ne (m.symm.trans (eqTarget v))

theorem one : OneOrbit (input b) := by
  rintro γ x w y v ⟨a, z, e, _, f, g, rfl⟩ ⟨a', z', e', _, f', g', v'⟩
  obtain rfl := eqTarget v'
  let π := FinPerm.swap a a'
  have fx : π (x : ℕ) = x := FinPerm.swap_apply_of_ne_of_ne f.symm f'.symm
  have fz : π z = z := FinPerm.swap_apply_of_ne_of_ne g.symm g'.symm
  refine ⟨π, rfl, fx, ?_, ?_⟩
  · change π • Heap.single (x : ℕ) (.name z) = Heap.single (x : ℕ) (.name z)
    rw [Heap.smul_single]
    change Heap.single (π (x : ℕ)) (.name (π z)) = _
    rw [fx, fz]
  · change y = named b a at e
    change v = named b a' at e'
    rw [e, e', equiv, show π a = a' from FinPerm.swap_apply_left ..]

theorem noView : ¬ WitnessViews.HasView (input b) := by
  intro h
  have impossible := WitnessViews.symmetry_bound h (one b) (minimal b)
    (sample b 2 (by decide)) (sample b 3 (by decide))
    (by rw [support, support]; simp) (by simp [supp_punit])
  change supp (𝔸 := ℕ) (0 : ℕ) ⊆ supp () at impossible
  simp [supp_name, supp_punit] at impossible

open RuleCorrespondence HeapTypicality
variable {Γ : Ctx sig}
local notation "D" => Der (baseSpecs ℕ) (effects ℕ)

abbrev endAt (Γ : Ctx sig) := LTyR.arr (I := I) (Γ := Γ) .unit .top .one

def once (x : Tm sig .pure Γ Loc) : RTm I Γ (.arr .unit) .reg :=
  .op .write (.pair x (numT 8)) (.app .stoup .unit)

def twice (x : Tm sig .pure Γ Loc) (v : Tm sig .pure Γ (.base .val)) :
    RTm I Γ (.arr .unit) .reg :=
  .op .write (.pair x v) (once x.wk)

private theorem put {P : Assn I Γ} {x : Tm sig .pure Γ Loc} {v : Tm sig .pure Γ (.base .val)}
    {s : RTm I (.unit :: Γ) (.arr .unit) .reg} (h : P.Entails ((ptAny x).star .top))
    (a : D (.reg .part (endAt (.unit :: Γ)) s ((ptAny x.wk).star .top) Fx.none)) :
    D (.reg .part (endAt Γ) (.op .write (.pair x v) s) P Fx.none) := by
  have p : P.Entails ((((baseSpecs ℕ).sp .write).preAt (.pair x v) .unit).star .top) := by
    intro γ w e
    obtain ⟨q, f, ⟨z, g⟩, _, j⟩ := h γ e
    refine ⟨q, f, ⟨z, ?_⟩, trivial, j⟩
    change q = Heap.single ((model ℕ).val (.pair x v) γ).1 z
    rw [val_pair]
    exact g
  refine ((Der.op (𝓔 := effects ℕ) (f := .write) (ε := Fx.none)
    (.pair x v) .unit (a.conseq ?_)).conseq p).subEffectReg (Fx.le_none _)
  intro γ w e
  obtain ⟨q, f, g, _, j⟩ := written_cell (F := .top) x v γ e
  exact ⟨q, f, ⟨_, g⟩, trivial, j⟩

private theorem first {P : Assn I Γ} {x : Tm sig .pure Γ Loc}
    (h : P.Entails ((ptAny x).star .top)) :
    D (.reg .part (endAt Γ) (once x) P Fx.none) :=
  put h ((Der.app .stoup .unit (Fx.one_le _)).conseq (fun _ _ _ => trivial))

private theorem shifted (v : Tm sig .pure [Loc, .base b] (.base .val)) :
    TypedEquation (baseSpecs ℕ) (effects ℕ) (endAt [.base b])
      (.lam (twice (.var .z) v)) (.lam (once (.var .z))) (.arr Loc (input b) .none) := by
  let x : Tm sig .pure [Loc, .base b] Loc := .var .z
  have h : (input b).Entails ((ptAny x).star .top) := by
    rintro δ w ⟨_, z, _, _, _, _, e⟩
    refine ⟨w, emp, ⟨.name z, ?_⟩, trivial, join_emp w⟩
    change w = Heap.single ((model ℕ).val (.var .z) δ) (.name z)
    rw [Model.val_var]; exact e
  have a : D (.reg .part (endAt [Loc, .base b]) (twice x v) (input b) Fx.none) :=
    put h (first (fun _ _ p => p))
  have g := first h
  have e := derive (.writeWrite x v (numT 8) (.app .stoup .unit)) a g
  exact ⟨Der.lam (𝓔 := effects ℕ) (L := endAt [.base b]) a,
    Der.lam (𝓔 := effects ℕ) (L := endAt [.base b]) g, .congLam e⟩

theorem overwrite :
    TypedEquation (baseSpecs ℕ) (effects ℕ) (endAt [])
      (.lam (twice (.var .z) (numT 7))) (.lam (once (.var .z))) (.arr Loc (hidden (input b)) .none) :=
  printed b (shifted b (numT 7))

/-- Use a label cut whose middle *writes* the hidden pointer. The
two closed clients overwrite different numbers with the same value. -/
theorem cut :
    TypedEquation (baseSpecs ℕ) (effects ℕ) (endAt [])
      (.lam (twice (.var .z) (numT 5))) (.lam (twice (.var .z) (numT 7)))
      (.arr Loc (hidden (input .loc)) .none) := by
  have a := shifted .loc (numT 5)
  have v := shifted .loc (.pop (S := sig) .ptr (.var (.s .z)))
  have g := shifted .loc (numT 7)
  have l := a.equation.transLab v.equation.symmLab
  have r := v.equation.transLab g.equation.symmLab
  exact printed .loc ⟨a.left, g.left, l.transLab r⟩

abbrev Word : sig.Ty := .base .val

def zeroCase : Assn I [Loc, Word] where
  sat δ := {w | w = Heap.single δ.2 (.num 0) ∧ δ.1.2 = Val.num 0}
  smul_mem π _ _ h :=
    ⟨(congrArg (π • ·) h.1).trans (Heap.smul_single ..), congrArg (π • ·) h.2⟩

def mixed := zeroCase.or (input .val)

private theorem agree {x : ℕ} {v u : Val ℕ}
    (c : Compatible (Heap.single x v) (Heap.single x u)) : v = u := by
  obtain ⟨w, f, g, j, k⟩ := c
  exact Option.some.inj ((Heap.join_val (join_comm j) (single_val_self x v)).symm.trans
    (Heap.join_val (join_comm k) (single_val_self x u)))

private theorem cell {γ : I.env []} {x : ℕ} {w : Heap ℕ}
    (p : w ∈ (hidden mixed).sat (γ, x)) : ∃ v, w = Heap.single x v := by
  rcases p with ⟨_, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl⟩⟩ <;> exact ⟨_, rfl⟩

private theorem noZero {γ : I.env []} {x : ℕ}
    (h : Heap.single x (.num 0) ∈ (remaining mixed [numT 0]).sat (γ, x)) : False := by
  have step {p q} (e : RecordObstruction.Edge ((hidden mixed).sat (γ, x)) p q) : p = q := by
    obtain ⟨v, rfl⟩ := cell e.1
    obtain ⟨u, rfl⟩ := cell e.2.1
    rw [agree e.2.2]
  have path {p q} (e : Relation.ReflTransGen (RecordObstruction.Edge ((hidden mixed).sat (γ, x))) p q) :
      p = q := by
    induction e with
    | refl => rfl
    | tail _ s ih => exact ih.trans (step s)
  obtain ⟨_, q, ⟨_, bad⟩, walk⟩ := h.2 (numT 0) (by simp)
  rw [path walk] at bad
  apply bad
  refine ⟨_, emp, ?_, trivial, join_emp _⟩
  rw [fiber_at, val_numT]
  exact .inl ⟨rfl, rfl⟩

theorem neitherOutside : ¬ Outside mixed := by
  intro out
  obtain ⟨y, h, k⟩ := out () 0 (Heap.single (0 : ℕ) (.num 0)) ⟨.num 0, .inl ⟨rfl, rfl⟩⟩
  rcases h with ⟨_, e⟩ | ⟨_, z, _, _, _, _, e⟩
  · change y = Val.num 0 at e
    subst y
    apply k
    change supp (𝔸 := ℕ) (Val.num 0 : Val ℕ) ⊆ _
    rw [Val.supp_num]
    exact Finset.empty_subset _
  · have f : Val.num 0 = (.name z : Val ℕ) :=
      agree ⟨_, emp, emp, join_comm (join_emp _), by rw [← e]; exact join_comm (join_emp _)⟩
    cases f

theorem norSpecialization (es : List (Tm sig .pure [] Word)) :
    Heap.single (0 : ℕ) (.name 1) ∈ (remaining mixed es).sat ((), 0) := by
  let w := Heap.single (0 : ℕ) (.name 1)
  have p : w ∈ (hidden mixed).sat ((), 0) := ⟨_, .inr (sample .val 2 (by decide))⟩
  refine ⟨p, fun e _ => ⟨p, w, ⟨p, ?_⟩, .refl⟩⟩
  rintro ⟨q, f, g, _, j⟩
  rw [fiber_at] at g
  rcases g with ⟨rfl, _⟩ | ⟨a, _, h, _⟩
  · have eq : Val.num 0 = (.name 1 : Val ℕ) :=
      agree ⟨w, f, emp, join_comm j, join_comm (join_emp w)⟩
    cases eq
  · have k := supp_cons_val (I := model ℕ) e ()
    change (model ℕ).val e () = named .val a at h
    rw [h, supp_prod, supp_punit, support, Finset.empty_union] at k
    exact Finset.singleton_ne_empty _ k

theorem mixedEnough : Enough (pending mixed [numT 0]) Loc := by
  rintro γ x w ⟨y, h, r⟩
  rcases h with ⟨rfl, _⟩ | h
  · exact (noZero r).elim
  obtain ⟨z, f⟩ := enough .val γ x w ⟨y, h⟩
  refine ⟨z, fun k hk => ?_⟩
  obtain ⟨v, g, p⟩ := f k hk
  exact ⟨v, g, .inr p, r⟩

/-- Neither sufficient test works on its own, but the printed assertion
can be discharged by composing the two. -/
theorem mixedHides {l : sig.LTy} {L : LTyR I [] l} {t u : RTm I [] l (.lab (.arr Loc))} {φ : Fx}
    (d : TypedEquation (baseSpecs ℕ) (effects ℕ) L.wk t.wk u.wk (.arr Loc mixed φ)) :
    TypedEquation (baseSpecs ℕ) (effects ℕ) L t u (.arr Loc (hidden mixed) φ) :=
  combined (baseSpecs ℕ) (baseCode .loc) [numT 0] mixedEnough d

/-- Distinct grades and methods at the two entries. -/
def multi (φ ψ : Fx) :=
  LTyR.prod (.arr Loc mixed φ) (.prod (.arr Loc zeroCase ψ) .top)

theorem nested (φ ψ : Fx) {l : sig.LTy} {L : LTyR I [] l}
    {t u : RTm I [] l (.lab (.prod (.arr Loc) (.prod (.arr Loc) .top)))}
    (d : TypedEquation (baseSpecs ℕ) (effects ℕ) L.wk t.wk u.wk (multi φ ψ)) :
    TypedEquation (baseSpecs ℕ) (effects ℕ) L t u (multi φ ψ).ex := by
  have empty : (remaining zeroCase [numT 0]).Entails .bot := by
    rintro ⟨γ, x⟩ w ⟨_, f⟩
    obtain ⟨_, q, ⟨⟨y, p, _⟩, no⟩, _⟩ := f (numT 0) (by simp)
    apply no
    refine ⟨q, emp, ?_, trivial, join_emp _⟩
    rw [fiber_at, val_numT]
    exact ⟨p, rfl⟩
  refine ex_entries (baseSpecs ℕ) ?_ d
  exact ⟨.inr ⟨[numT 0], .inr ⟨⟨baseCode .loc⟩, Loc, mixedEnough⟩⟩, .inr ⟨_, .inl empty⟩, trivial⟩

end SSA.WitnessPackets.Fresh.Client
