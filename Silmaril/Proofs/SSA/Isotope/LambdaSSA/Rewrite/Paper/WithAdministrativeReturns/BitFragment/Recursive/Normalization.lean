module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.BitFragment.Recursive.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithConstructorCaseOperands.WithUnaryReturn.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.BitFragment.Recursive.Syntax
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.BitFragment.Recursive.ProducerShape
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.BranchNormalization.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.BitQuery.RequestTree.Replay.Thms

/-! # Native normalization by structural recursion on the original source -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.BitFragment.Recursive

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Paper.WithAdministrativeReturns
open Paper.WithAdministrativeReturns.BitFragment.Recursive
open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithCaseBind.BitQuery.RequestTree (drop_weakening)
open Paper.WithCaseBind.BitQuery.RequestTree.Readback (Live slots)
open Paper.RetainedLet (returnOnce)
open Paper.UnaryReturn (returnOnce_valueBranches)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open Silmaril.DeBruijn (lift)

local notation "U" => (Ty.unit : Ty Empty)

variable {Seed : VCtx (Ty Empty) → Region signature.Instr → Region signature.Instr →
  LCtx (Ty Empty) → Prop} {split : Prop}

local notation "Replay" => Paper.Extension.Eqv Seed

private theorem beta {Γ : VCtx (Ty Empty)} {L : LCtx (Ty Empty)} {A : Ty Empty}
    {a : Tm signature.Instr} {b : Region signature.Instr}
    (ha : Tm.BranchValue Γ a A) (hb : HasType (A :: Γ) b L) :
    Replay Γ (.let₁ a b) (b.substVars (Tm.singleSubst a)) L :=
  .paper (.cfgEta (.native (.letValue ha hb)))

private theorem seqOnce
    (fuse : ∀ {Γ r s L}, Paper.UnaryReturn.Step Γ r s L → Seed Γ r s L)
    {Γ : VCtx (Ty Empty)} {A : Ty Empty} {a b : Tm signature.Instr}
    (ha : Tm.HasType Γ a A) (hb : Tm.HasType (A :: Γ) b Bit) :
    Replay Γ (returnOnce (.let₁ a b)) (.let₁ a (returnOnce b)) [Bit] :=
  let h := Paper.UnaryReturn.Step.fuse ha hb
  (.extra h.typed.1 h.typed.2 (fuse h) : Replay Γ _ _ [Bit]).symm

set_option backward.isDefEq.respectTransparency false in
private theorem term_to_region
    (fuse : ∀ {Γ r s L}, Paper.UnaryReturn.Step Γ r s L → Seed Γ r s L)
    (splitCase : split → ∀ {Γ r s L}, Paper.WithLetCase.Step Γ r s L → Seed Γ r s L)
    {k n : Nat} (c : Code k n) :
    (RequestFree c ∨ split) → k = 1 → ∀ {m : Nat} (ρ : Fin n → Fin m),
      Replay (Live m) (returnOnce (c.term ρ)) (c.region ρ) [Bit] := by
  induction c with
  | ret out i =>
    intro _ one m ρ
    have zero : out.val = 0 := by have := out.isLt; omega
    have e : Replay (Live m) (returnOnce (.var (ρ i).val))
        (.br 0 (.var (ρ i).val)) [Bit] :=
      beta (.var ((slots m).typed (ρ i))) (.br (ℓ := 0) rfl (.var (i := 0) rfl))
    simpa only [Code.term, Code.region, zero] using e
  | letUnit b ih =>
    intro allowed one m ρ
    simp only [RequestFree] at allowed
    let wk := Ren.wk (Live m) U
    have bound := seqOnce fuse (.unit : Tm.HasType (Live m) (.unit : Tm signature.Instr) U)
      ((term_typed b ρ).rename wk)
    exact bound.trans (.let₁ .unit ((ih allowed one ρ).renameVars wk))
  | letBit a b _ ih =>
    intro allowed one m ρ
    simp only [RequestFree] at allowed
    have bodyAllowed : RequestFree b ∨ split :=
      allowed.elim (fun h => .inl h.2) Or.inr
    exact (seqOnce fuse (term_typed a ρ) (term_typed b (push ρ))).trans
      (.let₁ (term_typed a ρ) (ih bodyAllowed one (push ρ)))
  | ask label q l r il ir =>
    intro allowed one m ρ
    simp only [RequestFree] at allowed
    have canSplit : split := allowed.elim False.elim id
    have h := Paper.WithLetCase.Step.split (request_typed label (q.map ρ))
      (term_typed l (push ρ)) (term_typed r (push ρ))
    have e : Replay (Live m) (returnOnce (.case (request label (q.map ρ))
        (l.term (push ρ)) (r.term (push ρ))))
        (.case (request label (q.map ρ)) (returnOnce (l.term (push ρ))) (returnOnce (r.term (push ρ)))) [Bit] :=
      .extra h.valueBranches.1.hasType h.valueBranches.2.hasType (splitCase canSplit h)
    exact e.trans (.case (request_typed label (q.map ρ))
      (il (.inr canSplit) one (push ρ)) (ir (.inr canSplit) one (push ρ)))

private def select (i : Nat) : Nat → Nat
  | 0 => i
  | j + 1 => j

private theorem substitute_result {k n m : Nat} (b : Code k (n + 1)) (ρ : Fin n → Fin m) (i : Fin m) :
    (b.region (push ρ)).substVars (Tm.singleSubst (.var i.val)) = b.region (Fin.cases i ρ) := by
  have sub : Tm.singleSubst (.var i.val : Tm signature.Instr) = Tm.var ∘ select i.val := by
    funext j
    cases j <;> rfl
  rw [sub, ← Region.renameVars_eq_substVars]
  apply region_rename
  exact Fin.cases rfl (fun _ => rfl)

private theorem lift_body {k n m : Nat} (b : Code k (n + 1)) (ρ : Fin n → Fin m) :
    liftLSubstVars (fun _ => b.region (push ρ)) = fun _ => b.region (push (Fin.succ ∘ ρ)) := by
  funext j
  apply region_rename
  exact Fin.cases rfl (fun _ => rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem bind_replay {k n m : Nat} (t : Normal 1 m) (b : Code k (n + 1))
    (ρ : Fin n → Fin m)
    (body : ∀ (p : Nat) (σ : Fin (n + 1) → Fin p),
      Replay (Live p) (b.region σ) (b.normalize σ).region (Live k)) :
    Replay (Live m) (t.region.lsubst (fun _ => b.region (push ρ)))
      (t.bind (fun _ captures payload => b.normalize (Fin.cases payload (captures ∘ ρ)))).region (Live k) := by
  induction t with
  | ret _ i =>
    change Replay _ ((b.region (push ρ)).substVars (Tm.singleSubst (.var i.val))) _ _
    rw [substitute_result]
    exact body _ (Fin.cases i ρ)
  | ask label i l r il ir =>
    simp only [Normal.region, Normal.bind, Region.lsubst, lift_body]
    exact .case (request_typed label (.read i)) (il (Fin.succ ∘ ρ)) (ir (Fin.succ ∘ ρ))

private theorem post_returnOnce (a : Tm signature.Instr) (k : Region signature.Instr) :
    (returnOnce a).lsubst (fun _ => k) = .let₁ a k :=
  lsubst_bindBranchArguments_br 0 a (fun _ => k)

set_option backward.isDefEq.respectTransparency false in
private theorem request_beta
    (operand : ∀ {Γ r s L}, Paper.WithConstructorCaseOperands.Step Γ r s L → Seed Γ r s L)
    {m k : Nat} (label : Bool) (q : Query m)
    {l r : Region signature.Instr} (hl : ValueBranches (Bit :: Live m) l (Live k))
    (hr : ValueBranches (Bit :: Live m) r (Live k)) :
    Replay (Live m) (.case (request label q) l r) (.case (request label (.read q.slot)) l r) (Live k) := by
  cases q with
  | read i => exact .refl (.case (request_typed label (.read i)) hl.hasType hr.hasType)
  | known tag i dead =>
    let op : signature.Instr := .ask label
    let payload : Tm.BranchValue (Live m) (.var i.val : Tm signature.Instr) Bit :=
      .var ((slots m).typed i)
    let picked : Tm.HasType (Bit :: Live m) (.var 0 : Tm signature.Instr) Bit :=
      .var (i := 0) rfl
    let other : Tm.HasType (Bit :: Live m) (.var (dead.val + 1) : Tm signature.Instr) Bit :=
      .var ((slots m).typed dead)
    cases tag
    · exact (Paper.WithConstructorCaseOperands.Step.caseCall op (.left payload picked other) rfl hl hr).replay.mapSeed operand
    · exact (Paper.WithConstructorCaseOperands.Step.caseCall op (.right payload other picked) rfl hl hr).replay.mapSeed operand

set_option backward.isDefEq.respectTransparency false in
private theorem replayWith
    (operand : ∀ {Γ r s L}, Paper.WithConstructorCaseOperands.Step Γ r s L → Seed Γ r s L)
    (fuse : ∀ {Γ r s L}, Paper.UnaryReturn.Step Γ r s L → Seed Γ r s L)
    (splitCase : split → ∀ {Γ r s L}, Paper.WithLetCase.Step Γ r s L → Seed Γ r s L)
    {k n m : Nat} (c : Code k n) (ρ : Fin n → Fin m) (safe : Producers split c) :
    Replay (Live m) (c.region ρ) (c.normalize ρ).region (Live k) := by
  induction c generalizing m with
  | ret out i => exact .refl (region_typed (.ret out i) ρ).hasType
  | letUnit b ih =>
    simp only [Producers] at safe
    have drop := beta (Seed := Seed) Tm.BranchValue.unit
      ((region_typed b ρ).renameVars (Ren.wk (Live m) U)).hasType
    rw [drop_weakening] at drop
    exact drop.trans (ih ρ safe)
  | @letBit exits _ a b ia ib =>
    simp only [Producers] at safe
    have norm := (term_to_region fuse splitCase a safe.1 rfl ρ).trans (ia ρ safe.2.1)
    have typed : LSubst.HasType (Live m) [Bit] (Live exits) (fun _ => b.region (push ρ)) :=
      fun _ _ hi => (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ (region_typed b (push ρ)).hasType
    have post := Paper.Extension.Eqv.lsubstPost norm (returnOnce_valueBranches (term_typed a ρ))
      (normal_typed (a.normalize ρ)) typed
    rw [post_returnOnce] at post
    exact post.trans (bind_replay (a.normalize ρ) b ρ (fun _ σ => ib σ safe.2.2))
  | ask label q l r il ir =>
    simp only [Producers] at safe
    have same : (q.map ρ).slot = ρ q.slot := by cases q <;> rfl
    have e := request_beta operand label (q.map ρ) (region_typed l (push ρ)) (region_typed r (push ρ))
    rw [same] at e
    exact e.trans (.case (request_typed label (.read (ρ q.slot))) (il (push ρ) safe.1) (ir (push ρ) safe.2))

theorem replay {k n m : Nat} (c : Code k n) (ρ : Fin n → Fin m) :
    Eqv false (Live m) (c.region ρ) (c.normalize ρ).region (Live k) :=
  replayWith (fun h => .inr (.inl h)) (fun h => .inl (.inr h)) (fun _ {_ _ _ _} h => .inr (.inr h))
    c ρ (producers_true c)

theorem replay_of_nodup {k n m : Nat} (c : Code k n) (ρ : Fin n → Fin m)
    (nd : (c.normalize ρ).exitOrder.Nodup) :
    Paper.WithConstructorCaseOperands.WithUnaryReturn.Eqv (Live m) (c.region ρ)
      (c.normalize ρ).region (Live k) :=
  replayWith Or.inl Or.inr False.elim c ρ (producers_of_nodup c ρ nd)

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.BitFragment.Recursive
