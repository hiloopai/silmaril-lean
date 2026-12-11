module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Elaboration.Code.Check

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Proofs
open Core
open Elaboration (inputCtx inputNames validInputs)

variable {F : Fragment} {n : Nat}

theorem slot {ls : List String} (Γ : Ctx n ls.length) (extra : List (String × Ty n))
    (x : String) (a : Ty n) (distinct : (inputNames extra ls).Nodup) (member : (x, a) ∈ extra) :
    ∃ i, (inputNames extra ls).finIdxOf? x = some i ∧ inputCtx Γ extra i = a := by
  induction extra with
  | nil => simp at member
  | cons b rest ih =>
    obtain ⟨y, t⟩ := b
    change (y :: inputNames rest ls).Nodup at distinct
    rcases List.mem_cons.mp member with same | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      refine ⟨⟨0, by simp [inputNames]⟩, ?_, rfl⟩
      simp [inputNames]
    · obtain ⟨i, hi, ht⟩ := ih (List.nodup_cons.mp distinct).2 later
      have ne : y ≠ x := by
        rintro rfl
        exact (List.nodup_cons.mp distinct).1
          (List.mem_append_left ls (List.mem_map.mpr ⟨_, later, rfl⟩))
      refine ⟨i.succ, ?_, ht⟩
      change (y :: inputNames rest ls).finIdxOf? x = some i.succ
      simp [List.finIdxOf?_cons, ne, hi]

theorem realized {rs : List (Entry F)} {q : Qualified} {σ : Fin q.plain.arity → Ty n}
    {xs extra : List (String × Ty n)} (h : ClaimLeaves rs q σ xs)
    {ls : List String} (Γ : Ctx n ls.length) (valid : validInputs extra ls) (covers : xs ⊆ extra)
    (i : Fin q.needs.length) :
    ∃ e : Evidence F (q.goals σ i), ∃ t, Selected rs e ∧
      Builds (dictionaries (inputNames extra ls) (inputCtx Γ extra)).env e t := by
  obtain ⟨es, selected, rfl⟩ := h
  let b := dictionaries (inputNames extra ls) (inputCtx Γ extra)
  have ok : ((es i).build b.env).isSome := (Evidence.build_isSome _ _).mpr (by
    intro p hp
    have mem : p ∈ (List.ofFn (fun j => (es j).requirements)).flatten :=
      List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hp⟩
    have dist := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
    obtain ⟨j, hj, he⟩ := slot Γ extra (dictionaryName p) p.goal.dict dist
      (covers (List.mem_map.mpr ⟨p, mem, rfl⟩))
    simp [Bindings.env, b, dictionaries, hj, he])
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨_, t, (selected i).2, Evidence.build_iff.mp ht⟩

theorem checked_inputs (fuel : Nat) (w : Elaboration.World) (hook : Elaboration.GroupExpressionHook w)
    (ns : Elaboration.Namespace) (k : Surface.ClaimKind) (e : Surface.Expr)
    {t : Elaboration.ClaimBody w ns e.val} (h : Elaboration.checkClaimKeys fuel w hook ns k e = .ok t) :
    t.usesInputs := by
  unfold Elaboration.checkClaimKeys at h
  cases he : Elaboration.closeClaimKeys fuel w hook ns k e with
  | error err => rw [he] at h; cases h
  | ok t' =>
    rw [he] at h
    change (if t'.usesInputs then Except.ok t' else Elaboration.reject _ _) = .ok t at h
    by_cases valid : t'.usesInputs
    · simp [valid] at h
      subst t
      exact valid
    · simp [valid, Elaboration.reject] at h

open Elaboration (claimSymbols Comparison)
theorem comparisons_iff {d} {m : Linked claimSymbols n d} {b} (t : Elaboration.ComparisonTree m b)
    (Γ : Ctx n d) (c : Ty n) :
    HasType claimSymbols Γ m c ↔ c = b ∧ t.Operands Γ := by
  induction t generalizing c with
  | test a _ ty _ =>
    constructor
    · intro h
      cases h with
      | app hf hy =>
        cases hf with
        | app hr hx =>
          obtain ⟨ex, rest⟩ := Ty.arr.inj ((hr.unique (.global _)).trans ty)
          obtain ⟨ey, ret⟩ := Ty.arr.inj rest
          exact ⟨ret, ex ▸ hx, ey ▸ hy⟩
    · rintro ⟨rfl, hx, hy⟩
      exact .app (.app (ty ▸ .global _) hx) hy
  | op _ ty =>
    constructor
    · exact fun h => ⟨(h.unique (.global _)).trans ty, trivial⟩
    · rintro ⟨rfl, _⟩
      exact ty ▸ .global _
  | apply f x hf hx =>
    constructor
    · intro h
      cases h with
      | app fn arg =>
        obtain ⟨eq, ht⟩ := (hf _).mp fn
        exact ⟨(Ty.arr.inj eq).2, ht, ((hx _).mp arg).2⟩
    · rintro ⟨rfl, left, right⟩
      exact .app ((hf _).mpr ⟨rfl, left⟩) ((hx _).mpr ⟨rfl, right⟩)

theorem sameCarriers {k} (as : List (Ty k)) (σ τ : Fin k → Ty n)
    (same : ∀ a ∈ as, a.subst σ = a.subst τ) :
    (as.foldr Ty.arr .bool).subst σ = (as.foldr Ty.arr .bool).subst τ := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp same
    simpa only [List.foldr_cons, Ty.subst] using congr (congrArg Ty.arr head) (ih tail)

theorem operands {w ns ls e} (c : Comparison w ns ls e) :
    ∃ r x y, c.matrix = .app (.app (.global r) x) y ∧ r.sym.2.isSome ∧
      r.type = c.carrier.arr (c.carrier.arr .bool) ∧
      HasType claimSymbols c.domains.ctx x c.carrier ∧ HasType claimSymbols c.domains.ctx y c.carrier := by
  obtain ⟨r, x, y, eq, op, ty⟩ := c.operator
  let t := Elaboration.ComparisonTree.test (x := x) (y := y) c.carrier op ty c.clear
  exact ⟨r, x, y, eq, op, ty, ((comparisons_iff t _ _).mp (eq ▸ c.typed)).2⟩

theorem offered {f info k s} {p : Σ a, Elaboration.ClaimInputs a} (h : claimOffer f info k s = some p)
    {σ : Fin p.1.arity → Ty n} {xs} (ok : p.2 σ = some xs) :
    AdmissibleInputs f info k s p.1 σ xs := by
  unfold claimOffer at h
  split at h
  · rename_i u hu
    cases Option.some.inj h
    exact ⟨u.present, u.sig.needs, u.table, u.frozen, u.installed, u.admissible ok⟩
  · split at h
    · cases Option.some.inj h
      cases ok
    · cases h

theorem uniqueLeaves {rs : List (Entry F)} {q : Qualified} {σ : Fin q.plain.arity → Ty n}
    {xs ys} (hx : ClaimLeaves rs q σ xs) (hy : ClaimLeaves rs q σ ys) : xs = ys := by
  obtain ⟨es, he, rfl⟩ := hx
  obtain ⟨fs, hf, rfl⟩ := hy
  rw [show es = fs from funext fun i => (he i).2.unique (hf i).2]

open Elaboration (setHint inputProposals)
variable {d : Nat}

open Elaboration (ComparisonSource Resolved)

private theorem noSet {w ns ls xs u} (h : Resolved w ns ls (.set xs) u) : False := by cases h

theorem comparisonSet_iff {w ns ls} (xs : List Surface.Expr) (u : Inference.Expr claimSymbols ls.length) :
    ComparisonSource w ns ls (.set xs) u ↔ ns.typeAt ["set"] = some Sugar.Sets.head ∧
      ∃ ts : List (Surface.Expr × Inference.Expr claimSymbols ls.length), ts.map Prod.fst = xs ∧
        (∀ p ∈ ts, ComparisonSource w ns ls p.1.val p.2) ∧ setHint (ts.map Prod.snd) = u := by
  induction xs generalizing u with
  | nil =>
    constructor
    · intro h
      cases h with
      | ordinary h => exact (noSet h).elim
      | empty h => exact ⟨h, [], rfl, by simp, rfl⟩
    · rintro ⟨h, ts, he, _, rfl⟩
      cases ts with
      | nil => exact .empty h
      | cons => cases he
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | ordinary h => exact (noSet h).elim
      | @insert _ _ a as ha has =>
        obtain ⟨head, ts, he, ht, hu⟩ := (ih _).mp has
        exact ⟨head, (x,a) :: ts, by simp [he], List.forall_mem_cons.mpr ⟨ha, ht⟩,
          by simp only [List.map_cons, setHint, hu]⟩
    · rintro ⟨h, ts, he, ht, rfl⟩
      cases ts with
      | nil => cases he
      | cons p ts =>
        obtain ⟨hx, hes⟩ := List.cons.inj he
        subst x
        obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp ht
        exact .insert hx ((ih _).mpr ⟨h, ts, hes, ht, rfl⟩)

private theorem set_inj {a b : Ty n} (e : Sugar.Sets.ty a = Sugar.Sets.ty b) : a = b :=
  congrFun (eq_of_heq (Ty.named.inj e).2.2) 0

theorem setHint_iff (Γ : Ctx n d) (xs : List (Inference.Expr claimSymbols d))
    (a : Ty n) (extra : List (String × Ty n)) :
    (∃ u, Inference.forget u = setHint xs ∧ HasType claimSymbols Γ u (Sugar.Sets.ty a) ∧
      inputProposals u = some extra) ↔
    ∃ ts : List (Linked claimSymbols n d × List (String × Ty n)),
      ts.map (fun p => Inference.forget p.1) = xs ∧
      (∀ p ∈ ts, HasType claimSymbols Γ p.1 a ∧ inputProposals p.1 = some p.2) ∧
      ts.flatMap Prod.snd = extra := by
  induction xs generalizing extra with
  | nil =>
    constructor
    · rintro ⟨u, h, ht, hp⟩
      clear ht
      cases u <;> simp only [Inference.forget, setHint, reduceCtorEq] at h
      rename_i r
      obtain ⟨s, c, σ⟩ := r
      cases h
      simp [inputProposals] at hp
      exact ⟨[], rfl, by simp, hp.symm⟩
    · rintro ⟨ts, he, _, rfl⟩
      cases ts <;> simp at he
      let r : Ref claimSymbols n := ⟨⟨1, Sugar.Sets.ty (.param 0)⟩, ([], none), fun _ => a⟩
      exact ⟨.global r, rfl, .global r, rfl⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨u, h, ht, hp⟩
      cases u <;> simp only [Inference.forget, setHint, reduceCtorEq] at h
      rename_i f rest
      obtain ⟨hf, hr⟩ := Inference.Expr.app.inj h
      clear h
      cases f <;> simp only [Inference.forget, reduceCtorEq] at hf
      rename_i op item
      obtain ⟨ho, hi⟩ := Inference.Expr.app.inj hf
      clear hf
      cases op <;> simp only [Inference.forget, reduceCtorEq] at ho
      rename_i r
      obtain ⟨s, c, σ⟩ := r
      cases ho
      cases ht with
      | app first tail =>
        cases first with
        | app head arg =>
          obtain ⟨e, t⟩ := Ty.arr.inj (head.unique (.global _))
          obtain ⟨v, ret⟩ := Ty.arr.inj t
          have hσ : a = σ 0 := set_inj ret
          rw [e] at arg
          rw [v] at tail
          change HasType _ _ _ (σ 0) at arg
          change HasType _ _ _ (Sugar.Sets.ty (σ 0)) at tail
          rw [← hσ] at arg tail
          cases ha : inputProposals item <;> cases hb : inputProposals rest <;>
            simp [inputProposals, ha, hb] at hp
          obtain ⟨ts, hs, hall, hflat⟩ := (ih _).mp ⟨rest, hr, tail, hb⟩
          exact ⟨(item, _) :: ts, by simp [hi, hs],
            List.forall_mem_cons.mpr ⟨⟨arg, ha⟩, hall⟩, by simpa [hflat] using hp⟩
    · rintro ⟨ts, hs, hall, rfl⟩
      cases ts with
      | nil => cases hs
      | cons p ts =>
        obtain ⟨he, hes⟩ := List.cons.inj hs
        obtain ⟨⟨hu, hp⟩, hts⟩ := List.forall_mem_cons.mp hall
        obtain ⟨rest, hr, ht, hb⟩ := (ih _).mpr ⟨ts, hes, hts, rfl⟩
        let set := Sugar.Sets.ty (.param (0 : Fin 1))
        let r : Ref claimSymbols n := ⟨⟨1, .arr (.param 0) (.arr set set)⟩, ([], none), fun _ => a⟩
        refine ⟨.app (.app (.global r) p.1) rest, ?_, .app (.app (.global r) hu) ht, ?_⟩
        · simp only [Inference.forget, setHint, r, set, he, hr]
        · simp [inputProposals, r, hp, hb]

open Elaboration (pairLetType pairLetHint pairLetInputs inputProposals Inspects)

theorem pairLetHint_iff (Γ : Ctx n d) (rhs : Inference.Expr claimSymbols d)
    (body : Inference.Expr claimSymbols (d + 2)) (c : Ty n) (xs : List (String × Ty n)) :
    (∃ l, Inference.forget l = pairLetHint rhs body ∧
      HasType claimSymbols Γ l c ∧ inputProposals l = some xs) ↔
    (∃ a b x t us vs, TupleShape.clear (.prod a b) ∧
      Inference.forget x = rhs ∧ HasType claimSymbols Γ x (.prod a b) ∧
      Inference.forget t = body ∧ HasType claimSymbols ((Γ.push a).push b) t c ∧
      inputProposals x = some us ∧ inputProposals t = some vs ∧ xs = us ++ vs) := by
  constructor
  · rintro ⟨l, hf, ht, hp⟩
    cases l <;> simp only [Inference.forget, pairLetHint, reduceCtorEq] at hf
    rename_i f z
    obtain ⟨hp1, hz⟩ := Inference.Expr.app.inj hf
    clear hf
    cases f <;> simp only [Inference.forget, reduceCtorEq] at hp1
    rename_i p x
    obtain ⟨hf, hx⟩ := Inference.Expr.app.inj hp1
    clear hp1
    cases p <;> simp only [Inference.forget, reduceCtorEq] at hf
    rename_i r
    cases z <;> simp only [Inference.forget, reduceCtorEq] at hz
    rename_i a t
    have he := Inference.Expr.lam.inj hz
    cases t <;> simp only [Inference.forget, reduceCtorEq] at he
    rename_i b t
    obtain ⟨s, sym, σ⟩ := r
    cases hf
    cases ht with
    | app first body =>
      cases first with
      | app op val =>
        have shape := op.unique (.global _)
        obtain ⟨v, h⟩ := Ty.arr.inj shape
        obtain ⟨f, ret⟩ := Ty.arr.inj h
        rw [v] at val
        rw [f] at body
        cases body with
        | lam body =>
          cases body with
          | lam body =>
            obtain ⟨us, hu, vs, hv, eq⟩ :
                ∃ us, inputProposals x = some us ∧ ∃ vs, inputProposals t = some vs ∧
                  TupleShape.clear (.prod (σ 0) (σ 1)) ∧ xs = us ++ vs := by
              cases hu : inputProposals x <;> cases hv : inputProposals t <;>
                by_cases ok : TupleShape.clear (.prod (σ 0) (σ 1)) <;>
                simp [inputProposals, pairLetInputs, hu, hv, ok] at hp
              exact ⟨_, rfl, _, rfl, ok, hp.symm⟩
            exact ⟨_, _, x, t, us, vs, eq.1, hx, val, Inference.Expr.lam.inj he,
              ret.symm ▸ body, hu, hv, eq.2⟩
  · rintro ⟨a, b, x, t, us, vs, clear, hx, tx, ht, tt, hu, hv, rfl⟩
    let r : Ref claimSymbols n :=
      ⟨pairLetType, ([], some @pairLetInputs), fun i => if i.val = 0 then a else if i.val = 1 then b else c⟩
    refine ⟨.app (.app (.global r) x) (.lam a (.lam b t)), ?_, .app (.app (.global r) tx) (.lam (.lam tt)), ?_⟩
    · simp only [Inference.forget, pairLetHint, hx, ht, r]
    · simp [inputProposals, pairLetInputs, r, clear, hu, hv]

open Elaboration in
theorem ascriptionInputs_iff {w : World} {ns : Namespace} {ls : List String} {n}
    (Γ : Ctx n ls.length) (s : Surface.Span) (e : Surface.Expr) (ty : Surface.Ty)
    (fuel : Nat) (b : Ty n) (xs : List (String × Ty n)) :
    (∃ l, matrixHint w ns ls (fuel+1) ⟨s, .typed e ty⟩ = some (Inference.forget l) ∧
      HasType claimSymbols Γ l b ∧ inputProposals l = some xs) ↔
    ∃ a t, (lowerTypeIn ns [] (fuel+1) ty).toOption = some a ∧ b = a.val.subst Fin.elim0 ∧
      matrixHint w ns ls fuel e = some (Inference.forget t) ∧ HasType claimSymbols Γ t b ∧
      inputProposals t = some xs := by
  constructor
  · rintro ⟨l, hl, ht, hp⟩
    rw [matrixHint] at hl
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨u, hu, he⟩ := Option.bind_eq_some_iff.mp h
    have eq : Inference.forget l = .app (.global (s := ⟨0, .arr a.val a.val⟩) ([], none)) u :=
      (Option.some.inj he).symm
    cases l <;> simp only [Inference.forget, reduceCtorEq] at eq
    rename_i f t
    obtain ⟨hf, hx⟩ := Inference.Expr.app.inj eq
    cases f <;> simp only [Inference.forget, reduceCtorEq] at hf
    rename_i r
    obtain ⟨sig, sym, σ⟩ := r
    cases hf
    have hz : σ = Fin.elim0 := funext fun i => Fin.elim0 i
    cases hz
    cases ht with
    | app fn arg =>
      obtain ⟨hd, hc⟩ := Ty.arr.inj (fn.unique (.global _))
      exact ⟨a, t, ha, hc, hx.symm ▸ hu, (hd.trans hc.symm) ▸ arg, by simpa [inputProposals] using hp⟩
  · rintro ⟨a, t, ha, rfl, hu, ht, hp⟩
    let r : Ref claimSymbols n := ⟨⟨0, .arr a.val a.val⟩, ([], none), Fin.elim0⟩
    refine ⟨.app (.global r) t, ?_, .app (.global r) ht, ?_⟩
    · rw [matrixHint]
      simp only [ha, hu]
      rfl
    · simp [inputProposals, r, hp]

open Elaboration in
theorem quantifierInputs_iff {w : World} {ns : Namespace} {ls : List String} {n}
    (Γ : Ctx n ls.length) (s : Surface.Span) (all : Bool) (x : Surface.Name)
    (bs : List (Surface.Binder Surface.Expr)) (body : Surface.Expr) (fuel : Nat) (xs : List (String × Ty n)) :
    (∃ l, matrixHint w ns ls (fuel+1) ⟨s, .quant all (.name x :: bs) body⟩ = some (Inference.forget l) ∧
      HasType claimSymbols Γ l .bool ∧ inputProposals l = some xs) ↔
    ns.constructorAt [x.val] = none ∧ ∃ a t,
      matrixHint w ns (x.val :: ls) fuel (if bs.isEmpty then body else ⟨s, .quant all bs body⟩) =
        some (Inference.forget t) ∧ HasType claimSymbols (Γ.push a) t .bool ∧ inputProposals t = some xs := by
  let q : Scheme := ⟨1, .arr (.arr (.param 0) .bool) .bool⟩
  constructor
  · rintro ⟨l, hl, ht, hp⟩
    rw [matrixHint] at hl
    obtain ⟨z0, hg, hb⟩ := Option.bind_eq_some_iff.mp hl
    have ok : ns.constructorAt [x.val] = none := by simpa [guard] using hg
    obtain ⟨u, hu, he⟩ := Option.bind_eq_some_iff.mp hb
    have h : Inference.forget l = .app (.global (s := q) ([], none)) (.lam u) := (Option.some.inj he).symm
    clear he hg hl hb z0
    cases l <;> simp only [Inference.forget, reduceCtorEq] at h
    rename_i f z
    obtain ⟨hf, hz⟩ := Inference.Expr.app.inj h
    cases f <;> simp only [Inference.forget, reduceCtorEq] at hf
    rename_i r
    cases z <;> simp only [Inference.forget, reduceCtorEq] at hz
    rename_i a t
    obtain ⟨sig, sym, σ⟩ := r
    dsimp only [q] at hf
    cases hf
    cases ht with
    | app head lam =>
      rw [(Ty.arr.inj (head.unique (.global _))).1] at lam
      cases lam with
      | lam hbody =>
        refine ⟨ok, _, t, ?_, hbody, ?_⟩
        · rwa [Inference.Expr.lam.inj hz]
        · simpa [inputProposals] using hp
  · rintro ⟨ok, a, t, hu, ht, hp⟩
    let r : Ref claimSymbols n := ⟨q, ([], none), fun _ => a⟩
    refine ⟨.app (.global r) (.lam a t), ?_, .app (.global r) (.lam ht), ?_⟩
    · rw [matrixHint]
      simp only [hu, ok]
      rfl
    · simp [inputProposals, r, hp]

theorem inspected_argument (Γ : Ctx n d) {m k a} (h : @Inspects n d m k a)
    (ht : HasType claimSymbols Γ m .bool) :
    ∃ (ops : List (Ref claimSymbols n)) (f : Linked claimSymbols n d) (r : Ref claimSymbols n),
      m = ops.foldr (fun op t => .app (.global op) t) (.app f (.global r)) ∧
      (∀ op ∈ ops, op.type = .arr .bool .bool) ∧ HasType claimSymbols Γ f (.arr a .bool) ∧
      r.sym.1 = k ∧ k ≠ [] ∧ r.sym.2.isSome ∧ r.type = a := by
  induction h with
  | arg f r hn hp =>
    cases ht with
    | app hf hr =>
      have ha := hr.unique (.global r)
      rw [ha] at hf
      exact ⟨[], f, r, rfl, by simp, hf, rfl, hn, hp, rfl⟩
  | outer op ho _ ih =>
    cases ht with
    | app hf hx =>
      have hb := (Ty.arr.inj ((hf.unique (.global op)).trans ho)).1
      obtain ⟨ops, f, r, he, hs, hr⟩ := ih (hb ▸ hx)
      exact ⟨op :: ops, f, r, by rw [List.foldr_cons, he], by simpa using And.intro ho hs, hr⟩

end Silmaril.Logic.Lem.Classes.Adapter.Proofs
