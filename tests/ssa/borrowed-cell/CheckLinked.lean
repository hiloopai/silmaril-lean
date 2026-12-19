module

public import Silmaril.SSA.BorrowedCell.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Defs
public import Silmaril.SSA.RecordBasis.Thms
public import Silmaril.SSA.RuleCorrespondence.Derived
public import Silmaril.SSA.WitnessElimination.Table.Thms
public import Silmaril.SSA.WitnessElimination.Thms
public import Silmaril.SSA.WitnessPackets.Fresh.Thms
public import Silmaril.SSA.WitnessPackets.Names.Thms
public import Silmaril.SSA.WitnessViews.Examples.Defs

/-! # A witness-dependent write at an indirect address

Independent proofs about Neel Krishnaswami's SSA-v2 base label equations,
§4.11. Based on the Silmaril contributors' heap rules, argument recovery
and witness elimination. Developed with OpenAI Codex.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/borrowed-cell.md`. -/

@[expose] public noncomputable section

namespace SSA.BorrowedCell.Client

open Ref SSA.Std Nom SepAlg HeapTypicality RuleCorrespondence BaseRuleRepair
open WitnessViews (Reads)
open RecordSaturation (hidden visible)
open RecordBasis (ambiguous basis OneOrbit Antichain)
open WitnessPackets.Fresh
open WitnessElimination (fiber_at)
open WitnessElimination.Table (core)

abbrev Tid : sig.Ty := .base .tid
abbrev I := model ℕ
local notation "TE" => TypedEquation (baseSpecs ℕ) (effects ℕ)

section

/-- An atom at thread-ID sort identifies a root by an equivariant
assertion. The heap contains an indirect writable slot. The
argument is an unrelated address absent even from the whole input. -/
def linked : Assn I [Loc, Loc, Tid] where
  sat δ := {w | δ.2 ≠ δ.1.2 ∧ δ.2 ≠ δ.1.1.2 ∧
    Join (Heap.single δ.1.2 (.num 0)) (Heap.single δ.1.1.2 (.name δ.1.2)) w}
  smul_mem π δ _ h := by
    have j := NomSepAlg.join_smul π h.2.2
    rw [Heap.smul_single, Heap.smul_single] at j
    exact ⟨fun e => h.1 (π.injective e), fun e => h.2.1 (π.injective e), j⟩

def trail : Assn I [Operand, Tid] where
  sat δ := {f | f.val δ.1.2 = some (.name δ.2.1) ∧ δ.2.2 = .num 0}
  smul_mem π δ f h := by
    change (π • f).val (π δ.1.2) = some (.name (π δ.2.1)) ∧ π • δ.2.2 = Val.num 0
    rw [Heap.smul_val, FinPerm.inv_apply_self, h.1, h.2]
    exact ⟨rfl, rfl⟩

theorem readsTrail : Reads trail := by
  rintro γ w a p b q ⟨k, v⟩ ⟨z, u⟩ j l ⟨h, e⟩ ⟨g, m⟩
  have t := Heap.join_val (join_comm j) h
  have s := Heap.join_val (join_comm l) g
  exact Prod.ext (Val.name.inj (Option.some.inj (t.symm.trans s))) (e.trans m.symm)

theorem works : Encodable (hidden linked) := by
  apply of_guide (baseCode .loc) readsTrail
  rintro γ x w ⟨y, _, _, j⟩
  exact ⟨y, .num 0, _, ⟨single_val_self _ _, rfl⟩, j⟩

theorem hide {l : sig.LTy} {L : LTyR I [Tid] l}
    {t u : RTm I [Tid] l (.lab (.arr Loc))} {φ : Fx}
    (d : TE L.wk t.wk u.wk (.arr Loc linked φ)) :
    TE L t u (.arr Loc (hidden linked) φ) :=
  ex_entries (T := .arr Loc linked φ) works d

def exampleHeap : Heap ℕ := (Heap.single 0 (.name 1)).set 1 (.num 0)

theorem live : exampleHeap ∈ linked.sat ((((), 0), 1), 2) :=
  ⟨by decide, by decide, join_comm (Heap.join_single (by simp) _)⟩

variable {w : Heap ℕ} {γ : I.env [Tid]} {x y : ℕ}

theorem pointer (h : w ∈ linked.sat ((γ, y), x)) : w.val γ.2 = some (.name y) :=
  (of_join_single h.2.2).1

theorem different (h : w ∈ linked.sat ((γ, y), x)) : y ≠ γ.2 := by
  have k := (of_join_single (join_comm h.2.2)).2.1
  rw [Heap.single_dom, Finset.mem_singleton] at k
  exact k

theorem one : OneOrbit linked := by
  intro γ x w y z p q
  have v := Val.name.inj (Option.some.inj ((pointer p).symm.trans (pointer q)))
  exact ⟨1, one_smul _ _, one_smul _ _, one_smul _ _, (one_smul _ _).trans v⟩

theorem minimal : Antichain (hidden linked) := by
  rintro ⟨γ, x⟩ p f w ⟨y, a⟩ ⟨z, b⟩ j
  have h := Heap.join_val j (pointer a)
  have eq : y = z := Val.name.inj (Option.some.inj (h.symm.trans (pointer b)))
  subst z
  have t : p = w := a.2.2.2.trans b.2.2.2.symm
  subst p
  exact join_cancel (join_comm j) (join_comm (join_emp w))

theorem basis_eq : basis (hidden linked) = hidden linked := by
  apply Assn.ext
  intro δ
  ext w
  exact ⟨fun h => h.1, fun h => ⟨h, fun ⟨_, _, b, ⟨_, n⟩, j⟩ => n (minimal δ _ _ _ b h j)⟩⟩

theorem evenFixed : linked.Entails (ambiguous linked) := by
  rintro ⟨⟨⟨_, k⟩, y⟩, x⟩ w h
  let a : ℕ := x
  let b : ℕ := y
  let c : ℕ := k
  let z := a + b + c + 1
  have r : z ≠ a ∧ z ≠ b ∧ z ≠ c := by dsimp only [z]; omega
  exact ⟨h, z, r.1, w, ⟨r.2.1, r.2.2, h.2.2⟩, w, emp, emp, join_comm (join_emp _), join_comm (join_emp _)⟩

theorem survives (es : List (Tm sig .pure [Tid] Loc)) : core linked es = hidden linked := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext w
  refine ⟨fun p => p.1.1, fun p => ?_⟩
  obtain ⟨y, h⟩ := p
  have p : w ∈ (hidden linked).sat (γ, x) := ⟨y, h⟩
  obtain ⟨_, z, ne, q, g, c⟩ := evenFixed _ h
  refine ⟨⟨p, ?_⟩, ⟨p, w, .inl ⟨y, evenFixed _ h⟩, .refl⟩,
    ⟨p, w, ⟨p, z, ne, q, ⟨y, g⟩, c⟩, .refl⟩⟩
  intro v _
  refine ⟨p, w, ⟨p, ?_⟩, .refl⟩
  rintro ⟨q, _, t, _, _⟩
  rw [fiber_at] at t
  have s := supp_cons_val (I := model ℕ) v γ
  change supp (𝔸 := ℕ) ((γ.1, (γ.2 : ℕ)), (I.val v γ : ℕ)) = supp (γ.1, (γ.2 : ℕ)) at s
  rw [supp_prod, supp_prod, supp_punit, supp_name, supp_name, Finset.empty_union] at s
  have m : (I.val v γ : ℕ) ∈ ({γ.2} : Finset ℕ) :=
    s ▸ Finset.mem_union_right _ (Finset.mem_singleton_self _)
  exact different t (Finset.mem_singleton.mp m)

end

/-! ## A label cut through a write at the witness address -/

section

variable {Γ : Ctx sig}
local notation "D" => Der (baseSpecs ℕ) (effects ℕ)

abbrev exitAt (Γ : Ctx sig) := LTyR.arr (I := I) (Γ := Γ) Loc .top .one
def pass (x : Var Γ Loc) : RTm I Γ (.arr Loc) .reg := .app .stoup (.var x)
def touch (k x : Var Γ Loc) : RTm I Γ (.arr Loc) .reg :=
  .op .write (.pair (.var k) (numT 0)) (pass x).wk

def viaHeap : RTm I [Tid] (.arr Loc) (.lab (.arr Loc)) :=
  .lam (.observe Loc (WitnessPackets.swap linked) (touch .z (.s .z)))

def viaWitness : RTm I [Loc, Tid] (.arr Loc) (.lab (.arr Loc)) :=
  .lam (touch (.s .z) .z)

def direct : RTm I [Tid] (.arr Loc) (.lab (.arr Loc)) := .lam (pass .z)

private theorem passType (x : Var Γ Loc) (P : Assn I Γ) :
    D (.reg .part (exitAt Γ) (pass x) P Fx.none) :=
  .conseq (.app .stoup (.var x) (Fx.one_le _)) (fun _ _ _ => trivial)

private theorem doTouch (k x : Var Γ Loc) {P : Assn I Γ}
    (h : P.Entails ((pt (.var k) (numT 0)).star .top)) :
    D (.reg .part (exitAt Γ) (touch k x) P Fx.none) ∧
    D (.eqReg (exitAt Γ) (touch k x) (pass x) P) := by
  let v : Tm sig .pure Γ Operand := .pair (.var k) (numT 0)
  have p : P.Entails ((((baseSpecs ℕ).sp .write).preAt v .unit).star .top) := by
    intro γ w a
    obtain ⟨s, f, m, _, j⟩ := h γ a
    refine ⟨s, f, ⟨I.val (numT 0) γ, ?_⟩, trivial, j⟩
    change s = Heap.single (I.val v γ).1 (I.val (numT 0) γ)
    simp only [v, Model.val.eq_5]
    exact m
  have b : D (.reg .part (exitAt Γ) (touch k x) P Fx.none) :=
    ((Der.op (Sg := baseSpecs ℕ) (𝓔 := effects ℕ) (L := exitAt Γ) (f := .write)
      (ε := Fx.none) (F := .top) v .unit (passType (.s x) _)).conseq p).subEffectReg (Fx.le_none _)
  exact ⟨b, derive (.writeSame (.var k) (numT 0) (pass x) h) b (passType x P)⟩

private abbrev E := [Loc, Loc, Tid]
private def Y : Tm sig .pure E Loc := .var (.s .z)
private def R : Assn I (Loc :: E) := (WitnessPackets.swap linked).ren (Ren.wk.lift.lift)

private theorem evalR (δ : I.env E) (y : ℕ) : R.sat (δ, y) = linked.sat ((δ.1.1, y), δ.2) := by
  change (WitnessPackets.swap linked).sat (I.renEnv (Ren.wk (A := Loc)).lift.lift (δ, y)) = _
  rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk]
  rfl

private theorem readR : Reads R := by
  intro δ _ _ p _ q a b i j h g
  change p ∈ R.sat (δ, a) at h
  change q ∈ R.sat (δ, b) at g
  rw [evalR] at h g
  have m := Heap.join_val (join_comm i) (pointer h)
  have n := Heap.join_val (join_comm j) (pointer g)
  exact Val.name.inj (Option.some.inj (m.symm.trans n))

private theorem holds : linked.Entails ((pt Y (numT 0)).star .top) := by
  intro δ w h
  refine ⟨_, _, ?_, trivial, h.2.2⟩
  change Heap.single δ.1.2 (.num 0) = Heap.single (I.val Y δ) (I.val (numT 0) δ)
  simp only [Y, Model.val_var, val_numT]
  rfl

theorem shifted :
    TE (exitAt [Loc, Tid]) viaHeap.wk viaWitness (.arr Loc linked .none) ∧
    TE (exitAt [Loc, Tid]) viaWitness direct.wk (.arr Loc linked .none) := by
  let r : RTm I (Loc :: E) (.arr Loc) .reg := touch .z (.s .z)
  have h : linked.Entails ((R.subst Y).star .top) := by
    intro δ w p
    refine ⟨w, emp, ?_, trivial, join_emp w⟩
    change w ∈ R.sat (δ, I.val Y δ)
    rw [evalR, show I.val Y δ = δ.1.2 by rw [Y, Model.val_var];rfl]
    exact p
  have owns : (((R.subst Y).star .top).wk.and (Assn.eqTop Y)).Entails
      ((pt (.var .z) (numT 0)).star .top) := by
    rintro ⟨δ, k⟩ w ⟨⟨p, f, g, _, j⟩, e⟩
    change k = I.val Y δ at e
    change p ∈ R.sat (δ, I.val Y δ) at g
    rw [evalR, ← e] at g
    obtain ⟨_, _, i⟩ := join_assoc g.2.2 j
    refine ⟨_, _, ?_, trivial, i⟩
    change Heap.single k (.num 0) = Heap.single (I.val (Γ := Loc :: E) (.var .z) (δ, k)) (I.val (Γ := Loc :: E) (numT 0) (δ, k))
    rw [Model.val_var, val_numT]
    rfl
  have touchBody := (doTouch .z (.s .z) owns).1
  have read : D (.reg .part (exitAt E) (.observe Loc R r) linked Fx.none) :=
    ((Der.observe (L := exitAt E) (𝓔 := effects ℕ) (ε := Fx.none) Y readR touchBody).conseq h).subEffectReg (Fx.le_none _)
  have mid := doTouch (.s .z) .z holds
  have eq : r.subst₁ Y = touch (.s .z) .z := by
    let σ := (Subst.id E).cons Y
    change RTm.op («I» := I) .write
      (Tm.subst σ (.pair (.var .z) (numT 0)))
      (.app .stoup (Tm.subst σ.lift (.var (.s (.s .z))))) = _
    simp only [numT, Tm.subst, Tm.up_pure]
    rfl
  have law := Der.observeLaw Y r readR h read (eq.symm ▸ mid.1)
  rw [eq] at law
  have a := Der.lam (𝓔 := effects ℕ) (L := exitAt [Loc, Tid]) read
  have b := Der.lam (𝓔 := effects ℕ) (L := exitAt [Loc, Tid]) mid.1
  have c := Der.lam (𝓔 := effects ℕ) (L := exitAt [Loc, Tid]) (passType .z linked)
  exact ⟨⟨a, b, .congLam law⟩, ⟨b, c, .congLam mid.2⟩⟩

theorem distinct : viaHeap ≠ direct := by intro h; cases h

/-- A genuine comparison across a write at the free witness address. -/
theorem hiddenCut (φ : Fx) : TE (exitAt [Tid]) viaHeap direct (.arr Loc (hidden linked) φ) := by
  obtain ⟨a, b⟩ := shifted
  exact hide ⟨a.left, b.right, (a.equation.transLab b.equation).effEqLab rfl rfl⟩

end

/-! ## Limits of entry criteria -/

section

variable {w : Heap ℕ} {γ : I.env [Tid]} {x y : ℕ}
theorem owned (p : w ∈ linked.sat ((γ, y), x)) : supp (𝔸 := ℕ) y ⊆ w.dom := by
  rw [supp_name, Heap.join_dom p.2.2, Heap.single_dom]
  exact Finset.subset_union_left

theorem missing (p : w ∈ linked.sat ((γ, y), x)) : ¬ supp (𝔸 := ℕ) x ⊆ supp ((γ, y), w) := by
  obtain ⟨_, free, eq, _⟩ := of_join_single (join_comm p.2.2)
  intro h
  change supp (𝔸 := ℕ) x ⊆ supp (((γ.1, (γ.2 : ℕ)), y), w) at h
  rw [eq, supp_prod, supp_prod, supp_prod, supp_punit, supp_name, supp_name, supp_name,
    Heap.supp_set_fresh free, Heap.supp_single, Val.supp_name, Val.supp_num] at h
  have m := h (Finset.mem_singleton_self x)
  have hy : x ≠ y := p.1
  have hk : x ≠ (γ.2 : ℕ) := p.2.1
  simp [hy, hk] at m

theorem invisible : (visible linked).Entails .bot := by
  rintro ⟨⟨γ, y⟩, x⟩ w ⟨p, s⟩
  apply missing p
  rw [supp_prod]
  exact s.trans Finset.subset_union_left

theorem no_view : ¬ WitnessViews.HasView linked := by
  rintro ⟨_, Q, f, g, e, c⟩
  have id := WitnessViews.irreducible one minimal invisible
    (fun _ _ _ _ => .inl (fun _ h => missing h)) e c
  have no := (WitnessViews.remainder_empty_iff Q).mpr ⟨f, g⟩
  rw [id] at no
  exact no (((), 0), 2) ⟨1, live⟩

theorem no_outside (p : w ∈ linked.sat ((γ, y), x)) :
    supp (𝔸 := ℕ) y ⊆ supp ((γ, x), w) := by
  rw [supp_prod]
  exact (owned p).trans (Heap.dom_subset_supp w |>.trans Finset.subset_union_right)

theorem no_earlier_entries (φ : Fx) :
    ¬ WitnessElimination.Entries (LTyR.arr (I := I) Loc linked φ) := by
  rintro (⟨read, _⟩|⟨es, h⟩)
  · obtain ⟨_, _, ne, _, g, _, _, _, a, b⟩ := evenFixed _ live
    exact ne (read _ b a g live)
  have q : exampleHeap ∈ (core linked es).sat (((), 0), 2) := by
    rw [survives]
    exact ⟨1, live⟩
  rcases h with h|⟨_, ok⟩
  · exact h _ q.1
  · obtain ⟨y, ⟨p, _⟩, no⟩ := (enough_iff.mp ok).1 ((), 0) 2 exampleHeap ⟨1, live, q.1⟩
    exact no (no_outside p)

theorem no_exchange : ¬ EntryExchange.Staged (basis (hidden linked)) := by
  rw [basis_eq]
  intro h
  have q : exampleHeap ∈ (hidden linked).sat (((), 0), 2) := ⟨1, live⟩
  cases h with
  | visible h =>
    have s : supp (𝔸 := ℕ) (2 : ℕ) ⊆ supp ((), (0 : ℕ)) := h _ q
    simp [supp_prod, supp_punit, supp_name] at s
  | recover f =>
    obtain ⟨_, _, ne, _, g, _, _, _, a, b⟩ := evenFixed _ live
    exact ne (f ((), 0) b a ⟨1, g⟩ q)
  | step e _ _ =>
    cases e.slot with
    | s v => cases v

theorem loose_not_encodable : ¬ Encodable (hidden WitnessViews.Unlinked.loose) := by
  intro h
  have p : Heap.single 1 (.num 0) ∈ (hidden WitnessViews.Unlinked.loose).sat ((), 0) :=
    ⟨1, by decide, rfl⟩
  have bad := no_ambient h p (by rw [supp_punit]; simp)
  change supp (𝔸 := ℕ) (0 : ℕ) ⊆ supp () at bad
  simp [supp_name, supp_punit] at bad

theorem no_packet {Z : sig.Ty} (q : WitnessPackets.Packet ℕ [Tid] Loc Z) : ¬ q.Covers linked := by
  intro cov
  have h : exampleHeap ∈ (basis (hidden linked)).sat (((), 0), 2) := by rw [basis_eq]; exact ⟨1, live⟩
  rcases WitnessPackets.packet_bound cov ((), 0) 2 with a|a
  · obtain ⟨_, t⟩ := a h
    exact invisible _ t
  · obtain ⟨k, n⟩ := Infinite.exists_notMem_finset (supp (𝔸 := ℕ) (((), (0:ℕ)), (2:ℕ)) ∪ exampleHeap.dom)
    obtain ⟨y, m, p⟩ := a _ h k n
    exact n (Finset.mem_union_right _ (owned p m))

open WitnessViews.Unlinked (loose)

/-- With argument 0, the singleton inputs at 1 and 2 extend to a common heap.
A first write must select its owned key and thus cannot be functional. -/
theorem loose_no_first (e : Edit ℕ [Loc]) : ¬ e.covers (hidden loose) := by
  intro h
  let w (i : ℕ) := Heap.single i (.num 0)
  have pick (i : ℕ) (n : 0 ≠ i) : ∃ b : Val ℕ, w i ∈ e.put.sat (((), 0), (i, b)) := by
    obtain ⟨_, k, a, b, _, j, _, r, _⟩ := h ((), 0) (w i) ⟨i, n, rfl⟩
    have key : k ∈ (w i).dom := by rw [Heap.join_dom j, Heap.single_dom]; simp
    simp only [w, Heap.single_dom, Finset.mem_singleton] at key
    subst k
    exact ⟨b, r⟩
  obtain ⟨b, u⟩ := pick 1 (by decide)
  obtain ⟨c, v⟩ := pick 2 (by decide)
  have j : Join (w 1) (w 2) ((w 1).union (w 2)) := ⟨by simp [w], rfl⟩
  have eq : (1 : ℕ) = 2 := congrArg Prod.fst (e.readPut ((), 0) (join_comm j) j u v)
  cases eq

/-- The negative test survives *every* specialization and minimization. -/
theorem loose_core (es : List (Tm sig .pure [] Loc)) :
    ¬ Encodable (basis (core loose es)) := by
  let w : Heap ℕ := Heap.single 1 (.num 0)
  have t : w ∈ loose.sat (((), 1), 0) := ⟨by decide, rfl⟩
  have u : w ∈ loose.sat (((), 1), 2) := ⟨by decide, rfl⟩
  have p : w ∈ (hidden loose).sat ((), 0) := ⟨1, t⟩
  have j := join_comm (join_emp w)
  have q : w ∈ (core loose es).sat ((), 0) := by
    refine ⟨⟨p, ?_⟩, ⟨p, w, .inl ⟨1, t, 2, by decide, w, u, w, emp, emp, j, j⟩, .refl⟩,
      ⟨p, w, ⟨p, 2, by decide, w, ⟨1, u⟩, w, emp, emp, j, j⟩, .refl⟩⟩
    intro e _
    have f := supp_cons_val (I := model ℕ) e ()
    change supp (𝔸 := ℕ) ((), (I.val e () : ℕ)) = supp () at f
    simp [supp_prod, supp_name, supp_punit] at f
  obtain ⟨_, _, r, _⟩ := RecordBasis.basis_covers (core loose es) ((), 0) q
  intro h
  have bad := no_ambient h r (by rw [supp_punit]; simp)
  change supp (𝔸 := ℕ) (0 : ℕ) ⊆ supp () at bad
  simp [supp_name, supp_punit] at bad

/-- The obstruction does not preclude even syntactically different clients. -/
theorem loose_projection :
    TypedEquation (baseSpecs ℕ) (effects ℕ) (.arr Loc .top .one)
      (.fst (.pair .stoup .top)) .stoup (.arr Loc (hidden loose) .one) := by
  have a : Der (baseSpecs ℕ) (effects ℕ)
      (.lab .part (.arr Loc .top .one) .stoup (.arr Loc (hidden loose) .none)) :=
    Der.stoup.subLab (.arr (fun _ _ _ => trivial) (Fx.one_le _))
  exact ⟨(a.pair .top).fst, a, (Der.andBeta1 (a.pair .top).fst a).effEqLab rfl rfl⟩

end

end SSA.BorrowedCell.Client
