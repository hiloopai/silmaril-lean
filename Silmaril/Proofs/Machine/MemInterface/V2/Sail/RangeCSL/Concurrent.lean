module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent.Proofs

open _root_.SSA Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {V : Type} (fresh : BitVec 8 → V) (policy : Bulk.Policy)
variable {h f w : Resource V} {c : Bulk.Call}

theorem support_heap (w : Resource V) : supp (𝔸 := Nat) w = ∅ := by
  exact Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)

theorem support_reply (r : Bulk.Outcome) : supp (𝔸 := Nat) r = ∅ := by
  exact Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)

theorem support_result (o : Res Nat (Bulk.Outcome × Resource V)) :
    supp (𝔸 := Nat) o = ∅ := by
  induction o using Res.ind with
  | h B x =>
    have eq : supp (𝔸 := Nat) x = ∅ :=
      Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)
    rw [Res.supp_mk, eq, Finset.empty_sdiff]

theorem w1 : NomSepAlg.W1 Nat (Resource V) := by
  intro h g w _
  simp only [support_heap, Finset.union_self]

theorem noInvent : (machine fresh policy).NoInvent := by
  intro a w O _ o _
  exact (support_result o).symm ▸ Finset.empty_subset _

theorem equivariant : (machine fresh policy).Equivariant := by
  intro π a w
  have eq (o : Res Nat (Bulk.Outcome × Resource V)) : π • o = o :=
    smul_eq_of_fixes_supp (by rw [support_result]; simp)
  have act : π • a = a := by
    obtain ⟨k, v⟩ := a
    cases k <;> rfl
  change (machine fresh policy).step (π • a) w = _
  rw [act]
  cases (machine fresh policy).step a w with
  | none => rfl
  | some O =>
    change some O = some ((fun o : Res Nat (Bulk.Outcome × Resource V) => π • o) '' O)
    simp only [eq]
    exact congrArg some (Set.image_id' O).symm

theorem success (ok : Bulk.Allowed policy c) (owns : OwnsCall w c) :
    (machine fresh policy).step ⟨Action.bulk, c⟩ w =
      some {Res.mk ∅ (Bulk.Outcome.ok c.dst, after fresh c w)} := by
  exact ite_eq_left ⟨ok, owns⟩

theorem domain (c : Bulk.Call) (w : Resource V) :
    (machine fresh policy).step ⟨Action.bulk, c⟩ w ≠ none ↔
      Bulk.Allowed policy c ∧ OwnsCall w c := by
  by_cases o : Bulk.Allowed policy c ∧ OwnsCall w c <;> simp [machine, step, o]
  · exact Option.some_ne_none _
  · rfl

theorem localAct : ∀ a, (machine fresh policy).LocalAct a := by
  rintro ⟨k, c⟩
  cases k with
  | choice => cases c; exact (scheduler fresh policy).localAct
  | bulk =>
    change Bulk.Call at c
    constructor
    · intro h f w enabled j
      obtain ⟨ok, o⟩ := (domain fresh policy c h).mp enabled
      exact (domain fresh policy c w).mpr ⟨ok, owns_join j o⟩
    · intro h f w O B b w' enabled j run mem sub _ _
      obtain ⟨ok, o⟩ := (domain fresh policy c h).mp enabled
      rw [success fresh policy ok (owns_join j o)] at run
      obtain rfl := Option.some.inj run
      obtain ⟨eq, _⟩ := res_eq_empty (Set.mem_singleton_iff.mp mem) sub
      obtain ⟨_, rfl⟩ := Prod.mk.inj eq
      exact ⟨_, after_frame fresh j o⟩
    · intro h f w O B b w' h' g z enabled j run mem sub _ _ j' k _
      obtain ⟨ok, o⟩ := (domain fresh policy c h).mp enabled
      rw [success fresh policy ok (owns_join j o)] at run
      obtain rfl := Option.some.inj run
      obtain ⟨eq, rfl⟩ := res_eq_empty (Set.mem_singleton_iff.mp mem) sub
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain rfl := join_cancel j' (after_frame fresh j o)
      exact ⟨_, _, after_frame fresh k o, success fresh policy ok (owns_join k o), rfl⟩

theorem spec_valid : (spec fresh policy).Valid False := by
  rintro (c : Bulk.Call) (h : Resource V) part ⟨ok, o, e⟩ g w j
  subst part
  refine ⟨_, success fresh policy ok (owns_join j o), Set.singleton_ne_empty _, ?_⟩
  rintro _ rfl
  refine ⟨∅, Bulk.Outcome.ok c.dst, after fresh c h, after fresh c w,
    rfl, Finset.disjoint_empty_left _, after_frame fresh j o, ⟨rfl, rfl⟩, ?_, False.elim⟩
  have eq : supp (𝔸 := Nat) (Bulk.Outcome.ok c.dst, after fresh c h) = ∅ :=
    Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)
  exact eq.symm ▸ Finset.empty_subset _

theorem op {T : ThrModel (model fresh policy)} {Γ : Ctx sig} {l : sig.LTy}
    {L : LTyR T.parts Γ l} (v : Tm sig .pure Γ (.base Base.call))
    (e : Tm sig .pure Γ (.base Base.resource)) {F : CAssn T Γ}
    {r : CTm T (.base Base.reply :: Γ) l .reg}
    (hr : CValidReg L.wk r ((liftA T ((spec fresh policy).postAt v e)).star F.wk)) :
    CValidReg L (.op Action.bulk v r) ((liftA T ((spec fresh policy).preAt v e)).star F) := by
  exact CValidReg.op (equivariant fresh policy) w1 (noInvent fresh policy)
    (localAct fresh policy) (spec fresh policy) (spec_valid fresh policy) v e hr

theorem op_total {T : ThrModel (model fresh policy)} {Γ : Ctx sig} {l : sig.LTy}
    {L : LTyR T.parts Γ l} (v : Tm sig .pure Γ (.base Base.call))
    (e : Tm sig .pure Γ (.base Base.resource)) {F : CAssn T Γ}
    {r : CTm T (.base Base.reply :: Γ) l .reg}
    (hr : CValidRegT L.wk r ((liftA T ((spec fresh policy).postAt v e)).star F.wk)) :
    CValidRegT L (.op Action.bulk v r) ((liftA T ((spec fresh policy).preAt v e)).star F) := by
  exact CValidRegT.op (equivariant fresh policy) w1 (noInvent fresh policy)
    (localAct fresh policy) (spec fresh policy) (spec_valid fresh policy) v e hr

theorem loop_domain {T S : Type} (p : Bulk.Port T S V) (t : T) (s : S)
    (o : OwnsCall w c) :
    (machine p.fresh (p.policy t s)).step ⟨Action.bulk, c⟩ w ≠ none ↔
      ∃ u, p.loop t c s = some (.ok c.dst, u) := by
  rw [domain, Bulk.loop_eq_spec]
  constructor
  · rintro ⟨ok, _⟩
    exact ⟨endpoint p c s, (Bulk.spec_ok _ _ _ _ _ _).mpr ⟨ok, rfl, rfl⟩⟩
  · rintro ⟨u, run⟩
    exact ⟨((Bulk.spec_ok _ _ _ _ _ _).mp run).1, o⟩

theorem realizes {T S : Type} (p : Bulk.Port T S V) (t : T) (s : S)
    (pre : h ∈ (spec p.fresh (p.policy t s)).pre c h)
    (j : Join h f w) (hv : Silmaril.SSA.RangeCSL.Agrees w (p.view s)) :
    let r := Bulk.Outcome.ok c.dst
    let h' := after p.fresh c h
    let w' := after p.fresh c w
    let u := endpoint p c s
    (machine p.fresh (p.policy t s)).step ⟨Action.bulk, c⟩ w = some {Res.mk ∅ (r,w')} ∧
    p.spec t c s = some (r,u) ∧ p.loop t c s = some (r,u) ∧
    h' ∈ (spec p.fresh (p.policy t s)).post c h r ∧
    Join h' f w' ∧ Silmaril.SSA.RangeCSL.Agrees w' (p.view u) := by
  obtain ⟨ok, o, _⟩ := pre
  obtain ⟨specRun, loopRun, hj, hv'⟩ := port_rule p t s ok o j hv
  exact ⟨success p.fresh _ ok (owns_join j o), specRun, loopRun, ⟨rfl, rfl⟩, hj, hv'⟩

theorem framed_ssa {I : Interface.{0,0}} {Tid E Φ : Type} {m : Bulk.Mask}
    (M : Extension.Model I Tid E) (p : Bulk.Port Tid M.State V) (t : Tid)
    (baseInstr : Bulk.SSA.Instr Φ M.State) (k : Bulk.SSA.Prim m) (d x n : Nat)
    (env : Silmaril.Isotope.LambdaSSA.Semantics.Env Silmaril.Sail.BitVec.Atom)
    (s : M.State) (cmd : (Bulk.api m).Cmd)
    (decode : Bulk.SSA.decode k (.pair (env d) (.pair (env x) (env n))) = some cmd)
    {T : ThrModel (model p.fresh policy)} {Γ : Ctx sig}
    (v : Tm sig .pure Γ (.base Base.call)) (e : Tm sig .pure Γ (.base Base.resource))
    (F : CAssn T Γ) (γ : (model p.fresh policy).env Γ) (q : LPart Nat (Resource V) T.Fml)
    (matchCall : (model p.fresh policy).val v γ = cmd.val)
    (guard : Bulk.Allowed policy cmd.val → Bulk.Allowed (p.policy t s) cmd.val)
    (pre : q ∈ ((liftA T ((spec p.fresh policy).preAt v e)).star F).sat γ)
    (hv : Silmaril.SSA.RangeCSL.Agrees q.1.1 (p.view s)) :
    let q' := ((after p.fresh cmd.val q.1.1, q.1.2), q.2)
    let u := endpoint p cmd.val s
    (∀ val z, Silmaril.Isotope.LambdaSSA.Semantics.Tm.Eval
      (Bulk.SSA.instr (Bulk.attach m M p) t baseInstr) env (Bulk.SSA.lower k d x n) s val z ↔
      val = Bulk.SSA.result cmd.val.dst ∧ z = u) ∧
    q' ∈ ((liftA T ((spec p.fresh policy).postAt v e)).star F.wk).sat
      (γ, Bulk.Outcome.ok cmd.val.dst) ∧ Silmaril.SSA.RangeCSL.Agrees q'.1.1 (p.view u) := by
  obtain ⟨a, b, ⟨ha, tok, obs⟩, hb, join⟩ := pre
  change Bulk.Allowed policy ((model p.fresh policy).val v γ) ∧
    OwnsCall ((model p.fresh policy).val e γ) ((model p.fresh policy).val v γ) ∧
    a.1.1 = (model p.fresh policy).val e γ at ha
  rw [matchCall] at ha
  obtain ⟨ok, owns, ghost⟩ := ha
  rw [← ghost] at owns
  obtain ⟨run, hj, hv'⟩ := ssa_rule M p t baseInstr k d x n env s cmd decode
    (guard ok) owns join.1.1 hv
  refine ⟨run, ?_, hv'⟩
  refine ⟨((after p.fresh cmd.val a.1.1, a.1.2), a.2), b, ⟨?_, tok, obs⟩, hb,
    ⟨hj, join.1.2⟩, join.2⟩
  change Bulk.Outcome.ok cmd.val.dst = .ok (Bulk.Call.dst ((model p.fresh policy).val v γ)) ∧
    after p.fresh cmd.val a.1.1 = after p.fresh ((model p.fresh policy).val v γ)
      ((model p.fresh policy).val e γ)
  rw [matchCall, ghost]
  exact ⟨rfl, rfl⟩

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent.Proofs
