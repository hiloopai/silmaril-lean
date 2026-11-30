module

public import Mathlib.Computability.Primrec.List
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Defs
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Defs

/-! Primitive recursion on the locally nameless terms carried by a certificate. -/

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

open Encodable Denumerable Primrec
open Cslib.LambdaCalculus.LocallyNameless

private theorem primrec_pack_unpack : Primrec (fun c => pack (unpack c)) := by
  have h := Nat.Partrec.Code.primrec_recOn (c := id) Primrec.id
    (const (pack (.bvar 0))) (const (pack (.bvar 0)))
    (const (pack (.bvar 0))) (const (pack (.bvar 0)))
    (pr := fun _ _ _ l r => Nat.Partrec.Code.pair l r)
    (Nat.Partrec.Code.primrec₂_pair.comp (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp snd))))
    (co := fun _ i _ _ _ => Nat.Partrec.Code.comp i .zero)
    (Nat.Partrec.Code.primrec₂_comp.comp (fst.comp snd) (const Nat.Partrec.Code.zero))
    (pc := fun _ x _ _ _ => Nat.Partrec.Code.prec x .zero)
    (Nat.Partrec.Code.primrec₂_prec.comp (fst.comp snd) (const Nat.Partrec.Code.zero))
    (rf := fun _ _ t => Nat.Partrec.Code.rfind' t)
    (Nat.Partrec.Code.primrec_rfind'.comp (snd.comp snd))
  apply h.of_eq
  intro c
  induction c <;> simp_all [id, unpack, pack, ofNat_encode]

namespace Proofs

/-- The encoding used internally by the certificate checker. -/
@[implicit_reducible] private def certificatePrimcodable : Primcodable LTerm where
  toEncodable := termEncoding
  prim := Primrec.nat_iff.mp <|
    (Primrec.encode_iff.mpr (option_some.comp
      (Primrec.encode.comp (primrec_pack_unpack.comp (Primrec.ofNat Code))))).of_eq (fun _ => rfl)

attribute [local instance] certificatePrimcodable

private theorem primrec_pack : Primrec pack :=
  ((Primrec.ofNat Code).comp (@Primrec.encode LTerm _)).of_eq (fun t => ofNat_encode (pack t))

private theorem primrec_unpack : Primrec unpack :=
  Primrec.encode_iff.mp (Primrec.encode.comp primrec_pack_unpack)

private theorem primrec_bvar : Primrec (Untyped.Term.bvar : Nat → LTerm) :=
  Primrec.encode_iff.mp <|
    Primrec.encode.comp (Nat.Partrec.Code.primrec₂_comp.comp (Primrec.ofNat Code) (const Nat.Partrec.Code.zero))

private theorem primrec_fvar : Primrec (Untyped.Term.fvar : Nat → LTerm) :=
  Primrec.encode_iff.mp <|
    Primrec.encode.comp (Nat.Partrec.Code.primrec₂_prec.comp (Primrec.ofNat Code) (const Nat.Partrec.Code.zero))

private theorem primrec_abs : Primrec (Untyped.Term.abs : LTerm → LTerm) :=
  Primrec.encode_iff.mp <| Primrec.encode.comp (Nat.Partrec.Code.primrec_rfind'.comp primrec_pack)

private theorem primrec_app : Primrec₂ (Untyped.Term.app : LTerm → LTerm → LTerm) :=
  Primrec₂.encode_iff.mp <|
    Primrec.encode.comp (Nat.Partrec.Code.primrec₂_pair.comp (primrec_pack.comp fst) (primrec_pack.comp snd))

variable {α σ : Type} [Primcodable α] [Primcodable σ]

/-- A fold on certificate terms, with the original subterms available at each node. -/
private theorem primrec_termFold (f : α → LTerm → σ)
    {bvar fvar : α → Nat → σ} {abs : α → LTerm × σ → σ}
    {app : α → (LTerm × LTerm) × (σ × σ) → σ}
    (hb : Primrec₂ bvar) (hf : Primrec₂ fvar) (ha : Primrec₂ abs) (hp : Primrec₂ app)
    (eq_bvar : ∀ a i, f a (.bvar i) = bvar a i)
    (eq_fvar : ∀ a x, f a (.fvar x) = fvar a x)
    (eq_abs : ∀ a t, f a (.abs t) = abs a (t, f a t))
    (eq_app : ∀ a l r, f a (.app l r) = app a ((l, r), (f a l, f a r))) :
    Primrec₂ f := by
  let z := fun p : α × Code => bvar p.1 0
  have hz : Primrec z := hb.comp fst (const 0)
  let fold (a : α) (code : Code) : σ :=
    code.recOn (bvar a 0) (bvar a 0) (bvar a 0) (bvar a 0)
      (fun l r hl hr => app a ((unpack l, unpack r), (hl, hr)))
      (fun i _ _ _ => bvar a (Encodable.encode i))
      (fun x _ _ _ => fvar a (Encodable.encode x))
      (fun t ht => abs a (unpack t, ht))
  have h : Primrec (fun p : α × Code => fold p.1 p.2) :=
    Nat.Partrec.Code.primrec_recOn (c := Prod.snd) snd hz hz hz hz
      (pr := fun p l r hl hr => app p.1 ((unpack l, unpack r), (hl, hr)))
      (hp.comp (fst.comp fst) <|
        ((primrec_unpack.comp (fst.comp snd)).pair
          (primrec_unpack.comp (fst.comp (snd.comp snd)))).pair (snd.comp (snd.comp snd)))
      (co := fun p i _ _ _ => bvar p.1 (Encodable.encode i))
      (hb.comp (fst.comp fst) (Primrec.encode.comp (fst.comp snd)))
      (pc := fun p x _ _ _ => fvar p.1 (Encodable.encode x))
      (hf.comp (fst.comp fst) (Primrec.encode.comp (fst.comp snd)))
      (rf := fun p t ht => abs p.1 (unpack t, ht))
      (ha.comp (fst.comp fst) <| (primrec_unpack.comp (fst.comp snd)).pair (snd.comp snd))
  refine ((h.comp (fst.pair (primrec_pack.comp snd))).of_eq ?_ : Primrec (Function.uncurry f))
  rintro ⟨a, t⟩
  have eq (c : Code) : fold a c = f a (unpack c) := by
    induction c with
    | zero | succ | left | right => exact (eq_bvar a 0).symm
    | pair l r ihl ihr =>
      change app a ((unpack l, unpack r), (fold a l, fold a r)) =
        f a (.app (unpack l) (unpack r))
      rw [eq_app, ihl, ihr]
    | comp i _ _ _ => exact (eq_bvar a (Encodable.encode i)).symm
    | prec x _ _ _ => exact (eq_fvar a (Encodable.encode x)).symm
    | rfind' body ih =>
      change abs a (unpack body, fold a body) = f a (.abs (unpack body))
      rw [eq_abs, ih]
  change fold a (pack t) = f a t
  simpa only [unpack_pack] using eq (pack t)

/-- Computable case analysis on the root constructor of a certificate term. -/
private theorem primrec_termCases {t : α → LTerm} (ht : Primrec t)
    {bvar fvar : α → Nat → σ} {abs : α → LTerm → σ} {app : α → LTerm × LTerm → σ}
    (hb : Primrec₂ bvar) (hf : Primrec₂ fvar) (ha : Primrec₂ abs) (hp : Primrec₂ app) :
    Primrec fun a => match t a with
      | .bvar i => bvar a i
      | .fvar x => fvar a x
      | .abs body => abs a body
      | .app fn arg => app a (fn, arg) :=
  (primrec_termFold (fun a (t : LTerm) => match t with
    | .bvar i => bvar a i
    | .fvar x => fvar a x
    | .abs body => abs a body
    | .app fn arg => app a (fn, arg))
    hb hf (ha.comp fst (fst.comp snd)).to₂ (hp.comp fst (fst.comp snd)).to₂
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)).comp Primrec.id ht

-- Opening and scope use the same context on application children and change
-- it at a binder. Mathlib's well-founded recursion follows those calls.
private theorem primrec_contextFold (f : α → LTerm → σ)
    {next : α → α} (hn : Primrec next)
    {bvar fvar : α → Nat → σ} {abs : σ → σ} {app : σ → σ → σ}
    (hb : Primrec₂ bvar) (hf : Primrec₂ fvar) (ha : Primrec abs) (hp : Primrec₂ app)
    (eq_bvar : ∀ a i, f a (.bvar i) = bvar a i)
    (eq_fvar : ∀ a x, f a (.fvar x) = fvar a x)
    (eq_abs : ∀ a t, f a (.abs t) = abs (f (next a) t))
    (eq_app : ∀ a l r, f a (.app l r) = app (f a l) (f a r)) :
    Primrec₂ f := by
  let children (p : α × LTerm) : List (α × LTerm) := match p.2 with
    | .bvar _ | .fvar _ => []
    | .abs t => [(next p.1, t)]
    | .app l r => [(p.1, l), (p.1, r)]
  let combine (p : α × LTerm) (recs : List σ) : Option σ := match p.2 with
    | .bvar i => some (bvar p.1 i)
    | .fvar x => some (fvar p.1 x)
    | .abs _ => recs[0]?.map abs
    | .app _ _ => recs[0]?.bind fun l => recs[1]?.map (app l)
  have hc : Primrec children :=
    primrec_termCases snd (Primrec₂.const []) (Primrec₂.const [])
      (list_cons.comp ((hn.comp (fst.comp fst)).pair snd) (const [])).to₂
      (list_cons.comp ((fst.comp fst).pair (fst.comp snd))
        (list_cons.comp ((fst.comp fst).pair (snd.comp snd)) (const []))).to₂
  have hg : Primrec₂ combine := by
    change Primrec (Function.uncurry combine)
    exact primrec_termCases (snd.comp fst)
      (option_some.comp (hb.comp (fst.comp (fst.comp fst)) snd)).to₂
      (option_some.comp (hf.comp (fst.comp (fst.comp fst)) snd)).to₂
      ((option_map₁ ha).comp (list_getElem?.comp (snd.comp fst) (const 0))).to₂
      (option_bind (list_getElem?.comp (snd.comp fst) (const 0)) <|
        (option_map (list_getElem?.comp (snd.comp (fst.comp fst)) (const 1))
          (hp.comp (snd.comp fst) snd).to₂).to₂).to₂
  change Primrec (Function.uncurry f)
  refine nat_omega_rec' (Function.uncurry f) (Primrec.encode.comp snd) hc hg ?_ ?_
  · rintro ⟨a, t⟩ ⟨b, s⟩ h
    cases t with
    | bvar | fvar => simp [children] at h
    | abs t =>
      simp [children] at h
      rcases h with ⟨_, rfl⟩
      exact Nat.Partrec.Code.encode_lt_rfind' _
    | app l r =>
      simp [children] at h
      obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := h
      · exact (Nat.Partrec.Code.encode_lt_pair _ _).1
      · exact (Nat.Partrec.Code.encode_lt_pair _ _).2
  · rintro ⟨a, t⟩
    cases t <;> simp [children, combine, Function.uncurry, eq_bvar, eq_fvar, eq_abs, eq_app]

private theorem primrec_open : Primrec₂ (fun p : Nat × LTerm => p.2.openRec p.1) := by
  refine primrec_contextFold (fun p : Nat × LTerm => p.2.openRec p.1)
    (next := fun p => (p.1 + 1, p.2)) ((succ.comp fst).pair snd)
    (bvar := fun p i => if p.1 = i then p.2 else .bvar i)
    (ite (Primrec.eq.comp (fst.comp fst) snd) (snd.comp fst) (primrec_bvar.comp snd)).to₂
    (primrec_fvar.comp snd).to₂ primrec_abs primrec_app ?_ ?_ ?_ ?_
  all_goals intros; rfl

private theorem primrec_lcAt : Primrec₂ (Untyped.Term.LcAt : Nat → LTerm → Bool) :=
  primrec_contextFold _ (next := (· + 1)) succ
    (bvar := fun n i => decide (i < n)) (nat_lt.decide.comp snd fst).to₂
    (Primrec₂.const true) Primrec.id Primrec.and
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

private theorem primrec_serialize : Primrec serialize := by
  have hvar : Primrec fun i : Nat => List.replicate (i + 1) true ++ [false] := by
    refine (nat_iterate succ (const [false]) (list_cons.comp (const true) snd).to₂).of_eq ?_
    intro i
    have eq (n : Nat) : (fun bs : List Bool => true :: bs)^[n] [false] =
        List.replicate n true ++ [false] := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', List.replicate_succ, List.cons_append, ih]
    exact eq (i + 1)
  refine (primrec_termFold (fun (_ : Unit) => serialize)
    (option_some.comp (hvar.comp snd)).to₂ (Primrec₂.const none)
    (abs := fun _ p => p.2.map (false :: false :: ·))
    ((option_map₁ (list_cons.comp (const false) (list_cons.comp (const false) Primrec.id))).comp
      (snd.comp snd)).to₂
    (app := fun _ p => p.2.1.bind fun l => p.2.2.map fun r => false :: true :: (l ++ r))
    (option_bind (fst.comp (snd.comp snd)) <|
      (option_map (snd.comp (snd.comp (snd.comp fst))) <|
        (list_cons.comp (const false) <| list_cons.comp (const true) <|
          list_append.comp (snd.comp fst) snd).to₂).to₂).to₂
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ l r => by cases hl : serialize l <;> cases hr : serialize r <;> simp [serialize, hl, hr])).comp (const ()) Primrec.id

private theorem primrec_freeNames : Primrec freeNames :=
  (primrec_termFold (fun (_ : Unit) => freeNames)
    (Primrec₂.const []) (list_cons.comp snd (const [])).to₂
    (snd.comp snd).to₂ (list_append.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)).comp (const ()) Primrec.id

private def isAbstraction : LTerm → Bool
  | .abs _ => true
  | _ => false

private theorem primrec_isAbstraction : Primrec isAbstraction :=
  (primrec_termCases Primrec.id (Primrec₂.const false) (Primrec₂.const false)
    (Primrec₂.const true) (Primrec₂.const false)).of_eq (fun t => by cases t <;> rfl)

private theorem primrec_countRedexes : Primrec (Untyped.Term.countRedexes : LTerm → Nat) :=
  (primrec_termFold (fun (_ : Unit) (t : LTerm) => t.countRedexes)
    (Primrec₂.const 0) (Primrec₂.const 0) (snd.comp snd).to₂
    (app := fun _ p => (p.2.1 + p.2.2) + (bif isAbstraction p.1.1 then 1 else 0))
    (nat_add.comp (nat_add.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))
      ((primrec_isAbstraction.comp (fst.comp (fst.comp snd))).cond (const 1) (const 0))).to₂
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ l r => by cases l <;> rfl)
    ).comp (const ()) Primrec.id

private theorem primrec_optionAny {β : Type} [Primcodable β]
    {f : α → Option β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).any (p a) :=
  (option_casesOn hf (const false) hp).of_eq (fun a => by cases f a <;> rfl)

private def appView : LTerm → Option (LTerm × LTerm)
  | .app l r => some (l, r)
  | _ => none

private theorem primrec_appView : Primrec appView :=
  (primrec_termCases Primrec.id (Primrec₂.const none) (Primrec₂.const none)
    (Primrec₂.const none) (option_some.comp snd).to₂).of_eq (fun t => by cases t <;> rfl)

private def absView : LTerm → Option LTerm
  | .abs body => some body
  | _ => none

private theorem primrec_absView : Primrec absView :=
  (primrec_termCases Primrec.id (Primrec₂.const none) (Primrec₂.const none)
    (option_some.comp snd).to₂ (Primrec₂.const none)).of_eq (fun t => by cases t <;> rfl)

private theorem primrec_pairedView {β : Type} [Primcodable β] {f : LTerm → Option β} (hf : Primrec f) :
    Primrec fun p : LTerm × LTerm => (f p.1).bind fun l => (f p.2).map fun r => (l, r) :=
  option_bind (hf.comp fst) <| (option_map (hf.comp (snd.comp fst)) <|
    (pair (snd.comp fst) snd).to₂).to₂

private theorem primrec_root : Primrec root := by
  let redex (p : LTerm × LTerm) : Option (LTerm × LTerm) :=
    (appView p.1).bind fun (fn, arg) => (absView fn).map (·, arg)
  have hr : Primrec redex := option_bind (primrec_appView.comp fst) <|
    (option_map (primrec_absView.comp (fst.comp snd)) ((pair snd (snd.comp (snd.comp fst))).to₂)).to₂
  have check : Primrec₂ fun (p : LTerm × LTerm) (ba : LTerm × LTerm) =>
      (Untyped.Term.abs ba.1).LcAt 0 && ba.2.LcAt 0 && decide (ba.1.open' ba.2 = p.2) := by
    have body : Primrec fun q : (LTerm × LTerm) × (LTerm × LTerm) => q.2.1 := fst.comp snd
    have arg : Primrec fun q : (LTerm × LTerm) × (LTerm × LTerm) => q.2.2 := snd.comp snd
    exact (Primrec.and.comp
      (Primrec.and.comp (primrec_lcAt.comp (const 0) (primrec_abs.comp body))
        (primrec_lcAt.comp (const 0) arg))
      (Primrec.eq.decide.comp (primrec_open.comp ((const 0).pair arg) body) (snd.comp fst))).to₂
  apply (primrec_optionAny hr check).of_eq
  rintro ⟨source, target⟩
  cases source with
  | app fn arg => cases fn <;> rfl
  | _ => rfl

private theorem primrec_descend : Primrec₂ descend := by
  let appStep (side : Bool) (p : (LTerm × LTerm) × (LTerm × LTerm)) :
      Option (LTerm × LTerm) :=
    let left := (p.1.1, p.2.1)
    let right := (p.1.2, p.2.2)
    let sibling := bif side then left else right
    let selected := bif side then right else left
    bif decide (sibling.1 = sibling.2) && sibling.1.LcAt 0 then some selected else none
  have ha : Primrec₂ appStep := by
    have l : Primrec fun q : Bool × (LTerm × LTerm) × (LTerm × LTerm) => (q.2.1.1, q.2.2.1) :=
      (fst.comp (fst.comp snd)).pair (fst.comp (snd.comp snd))
    have r : Primrec fun q : Bool × (LTerm × LTerm) × (LTerm × LTerm) => (q.2.1.2, q.2.2.2) :=
      (snd.comp (fst.comp snd)).pair (snd.comp (snd.comp snd))
    have sibling := fst.cond l r
    have selected := fst.cond r l
    exact ((Primrec.and.comp (Primrec.eq.decide.comp (fst.comp sibling) (snd.comp sibling))
      (primrec_lcAt.comp (const 0) (fst.comp sibling))).cond
      (option_some.comp selected) (const none)).to₂
  let absStep (x : Nat) (p : LTerm × LTerm) : Option (LTerm × LTerm) :=
    if x ∈ freeNames p.1 ++ freeNames p.2 then none
    else some (p.1.open' (.fvar x), p.2.open' (.fvar x))
  have hab : Primrec₂ absStep := by
    have names : Primrec (fun p : Nat × (LTerm × LTerm) =>
        freeNames p.2.1 ++ freeNames p.2.2) :=
      list_append.comp (primrec_freeNames.comp (fst.comp snd)) (primrec_freeNames.comp (snd.comp snd))
    have mem : PrimrecRel (fun (xs : List Nat) (x : Nat) => x ∈ xs) :=
      (PrimrecRel.exists_mem_list Primrec.eq).of_eq (by simp)
    have sub := (const 0).pair (primrec_fvar.comp (fst : Primrec (@Prod.fst Nat (LTerm × LTerm))))
    exact (ite (mem.comp names fst) (const none) <|
      option_some.comp ((primrec_open.comp sub (fst.comp snd)).pair
        (primrec_open.comp sub (snd.comp snd)))).to₂
  have pairedApp := primrec_pairedView primrec_appView
  have pairedAbs := primrec_pairedView primrec_absView
  have h := sumCasesOn (f := @Prod.snd (LTerm × LTerm) Direction) snd
    (option_bind (pairedApp.comp (fst.comp fst)) (ha.comp (snd.comp fst) snd).to₂).to₂
    (option_bind (pairedAbs.comp (fst.comp fst)) (hab.comp (snd.comp fst) snd).to₂).to₂
  refine h.to₂.of_eq ?_
  rintro ⟨l, r⟩ (side | x)
  · cases side <;> cases l <;> cases r <;>
      simp [appView, appStep, descend, Bool.cond_eq_ite, Bool.and_eq_true]
  · cases l <;> cases r <;> rfl

private theorem primrec_checkStep :
    Primrec (fun p : (LTerm × LTerm) × Path => checkStep p.1.1 p.1.2 p.2) := by
  have step : Primrec₂ (fun (_ : (LTerm × LTerm) × Path) (p : Option (LTerm × LTerm) × Direction) =>
      p.1.bind (descend · p.2)) :=
    (option_bind (fst.comp snd) (primrec_descend.comp snd (snd.comp (snd.comp fst))).to₂).to₂
  exact primrec_optionAny (list_foldl snd (option_some.comp fst) step)
    (primrec_root.comp snd).to₂

private theorem primrec_traceEnd : Primrec₂ traceEnd := by
  change Primrec (Function.uncurry traceEnd)
  have step : Primrec (fun p : (Option LTerm × (Path × LTerm)) =>
      p.1.bind fun source => if checkStep source p.2.2 p.2.1 then some p.2.2 else none) :=
    option_bind fst <| (((primrec_checkStep.comp
      ((snd.pair (snd.comp (snd.comp fst))).pair (fst.comp (snd.comp fst)))).cond
      (option_some.comp (snd.comp (snd.comp fst))) (const none)).to₂).of_eq
        (fun _ _ => by simp only [Bool.cond_eq_ite])
  exact list_foldl (f := fun p : LTerm × Trace => p.2) snd (option_some.comp fst) (step.comp snd).to₂

private theorem primrec_verify : Primrec₂ verify := by
  change Primrec (Function.uncurry verify)
  have start : Primrec fun p : List Bool × Certificate => p.2.1 := fst.comp snd
  exact Primrec.and.comp
    (Primrec.and.comp (Primrec.eq.decide.comp (primrec_serialize.comp start) (option_some.comp fst))
      (primrec_lcAt.comp (const 0) start))
    (primrec_optionAny (primrec_traceEnd.comp start (snd.comp snd)) <|
      (Primrec.eq.decide.comp (primrec_countRedexes.comp snd) (const 0)).to₂)

public theorem primrec_checkCertificate : Primrec₂ checkCertificate :=
  (primrec_optionAny ((Primrec.decode (α := Certificate)).comp snd)
    (primrec_verify.comp (fst.comp fst) snd).to₂).to₂

end Proofs
end Silmaril.Calculi.BusyBeaver.BinaryLambda
