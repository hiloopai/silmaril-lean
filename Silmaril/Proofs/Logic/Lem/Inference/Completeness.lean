module

public import Silmaril.Proofs.Logic.Lem.Inference.Generation

/-! # Recovering all Core elaborations by assigning fresh variables -/

public section

namespace Silmaril.Logic.Lem.Inference.Proofs

open Pattern

variable {F : Core.Fragment} {n m d : Nat} {Δ : Core.Ctx m d}
  {l : Core.Linked F m d} {a : Core.Ty m}

private def Realizes (params : Fin m → Pattern n) (g : Generated F n d)
    (ρ : Nat → Core.Ty m) (l : Core.Linked F m d) (a : Core.Ty m) : Prop :=
  g.link ρ = l ∧ g.type.subst (encode params ∘ ρ) = encode params a ∧
    Solves (encode params ∘ ρ) g.constraints

/-- A derivation specifies the values in just its own allocation interval.
The enclosing context may depend on choices outside that interval. -/
private theorem allocate (ht : Core.HasType F Δ l a) (params : Fin m → Pattern n)
    (Γ : Fin d → Pattern n) (start : Nat) :
    let g := generate Γ start (forget l)
    ∃ choices : Nat → Core.Ty m, ∀ ρ : Nat → Core.Ty m,
      (∀ x, start ≤ x → x < g.next → ρ x = choices x) →
      (∀ i, (Γ i).subst (encode params ∘ ρ) = encode params (Δ i)) →
      Realizes params g ρ l a := by
  induction ht generalizing start with
  | var i =>
    exact ⟨fun _ => .bool, fun _ _ h => ⟨rfl, h i, by simp [Solves, generate, forget]⟩⟩
  | bool b =>
    refine ⟨fun _ => .bool, fun ρ _ _ => ⟨rfl, ?_, by simp [Solves, generate, forget]⟩⟩
    exact subst_encode (encode params ∘ ρ) params .bool
  | global r =>
    let choices x := if h : x - start < r.scheme.arity then r.args ⟨x - start, h⟩ else .bool
    refine ⟨choices, fun ρ h _ => ?_⟩
    have hargs : (fun i : Fin r.scheme.arity => ρ (start + i.val)) = r.args := by
      funext i
      rw [h _ (by omega) (by simp [generate, forget])]
      simp [choices]
    simp only [Realizes, generate, Core.nominalArgs_eq, forget, instantiate, hargs, subst_encode,
      Mono.subst, Core.Ref.type, encode_subst, Function.comp_apply]
    simp [congrFun hargs, Solves]
  | @lam d Δ a b t ht ih =>
    let Γ' : Fin (d + 1) → Pattern n := Fin.cases (.var start) Γ
    let body := generate Γ' (start + 1) (forget t)
    have hb : start + 1 ≤ body.next := next_ge _ _ _
    obtain ⟨c, hc⟩ := ih Γ' (start + 1)
    refine ⟨fun x => if x = start then a else c x, fun ρ h hΓ => ?_⟩
    change ∀ x, start ≤ x → x < body.next → _ at h
    have ha : ρ start = a := by simpa using h start (by omega) (by omega)
    have hv : Realizes params body ρ t b := hc ρ (by
      intro x hl hu
      simpa [show x ≠ start by omega] using h x (by omega) hu) (by
      intro i
      cases i using Fin.cases with
      | zero => exact congrArg (encode params) ha
      | succ j => exact hΓ j)
    refine ⟨?_, ?_, hv.2.2⟩
    · exact congr (congrArg Core.Linked.lam ha) hv.1
    · change (arrow (.var start) body.type).subst _ = _
      rw [subst_arrow, hv.2.1]
      simp [Mono.subst, ha, encode]
  | @app d Δ a b t u ht hu iht ihu =>
    let fn := generate Γ (start + 1) (forget t)
    let arg := generate Γ fn.next (forget u)
    have hf : start + 1 ≤ fn.next := next_ge _ _ _
    have hu' : fn.next ≤ arg.next := next_ge _ _ _
    obtain ⟨cf, hcf⟩ := iht Γ (start + 1)
    obtain ⟨cu, hcu⟩ := ihu Γ fn.next
    refine ⟨fun x => if x = start then b else if x < fn.next then cf x else cu x,
      fun ρ h hΓ => ?_⟩
    change ∀ x, start ≤ x → x < arg.next → _ at h
    have hb : ρ start = b := by simpa using h start (by omega) (by omega)
    have ht' : Realizes params fn ρ t (.arr a b) := hcf ρ (by
      intro x hl hm
      change x < fn.next at hm
      simpa [show x ≠ start by omega, hm] using h x (by omega) (by omega)) hΓ
    have hu'' : Realizes params arg ρ u a := hcu ρ (by
      intro x hm hh
      simpa [show x ≠ start by omega, Nat.not_lt.mpr hm] using h x (by omega) hh) hΓ
    refine ⟨?_, congrArg (encode params) hb, ?_⟩
    · exact congr (congrArg Core.Linked.app ht'.1) hu''.1
    · change Solves _ ((fn.type, arrow arg.type (.var start)) :: (fn.constraints ++ arg.constraints))
      rw [Solves, List.forall_mem_cons, List.forall_mem_append]
      refine ⟨?_, ht'.2.2, hu''.2.2⟩
      simp only [subst_arrow, ht'.2.1, hu''.2.1, Mono.subst, Function.comp_apply, hb, encode]

/-- The same argument handles rigid parameters and generalization into a
larger parameter scope. In either case the parameter encoding has a left inverse. -/
private theorem factor (ht : Core.HasType F Δ l a) (Γ : Core.Ctx n d)
    (expected : Option (Core.Ty n)) (params : Fin m → Pattern n)
    (δ : Fin n → Core.Ty m) (base : Nat → Core.Ty m)
    (hinv : ∀ i, decode δ base (params i) = .param i)
    (hΓ : ∀ i, encode rigid (Γ i) = encode params (Δ i))
    (ha : ∀ b ∈ expected, encode params a = encode rigid b) :
    ∃ p ρ, infer Γ (forget l) expected = some p ∧
      p.link δ ρ = l ∧ decode δ ρ p.type = a := by
  let ctx := fun i => encode rigid (Γ i)
  let g := generate ctx 0 (forget l)
  obtain ⟨ρ, hρ⟩ := allocate ht params ctx 0
  obtain ⟨hl, he, hs⟩ := hρ ρ (fun _ _ _ => rfl) (fun i => (subst_rigid _ _).trans (hΓ i))
  let σ := encode params ∘ ρ
  have sol : Solves σ (g.problem expected) :=
    (problem_iff _ _ _).mpr ⟨hs, fun b hb => he.trans (ha b hb)⟩
  obtain ⟨μ, hm⟩ := solve_complete sol
  have factors := (solve_principal hm).2 σ sol
  have inv (b : Core.Ty m) : decode δ base (encode params b) = b := by
    rw [decode_encode, funext hinv, Core.Ty.subst_id]
  have hv : (fun x => decode δ base (σ x)) = ρ := funext fun x => inv (ρ x)
  have hμ : (fun x => decode δ ρ (μ x)) = ρ := by
    funext x
    have eq := congrArg (decode δ base) (congrFun factors x)
    simpa only [Subst.seq, decode_subst, hv, congrFun hv] using eq
  refine ⟨⟨g, μ⟩, ρ, ?_, ?_, ?_⟩
  · change (solve (g.problem expected)).map _ = _
    rw [hm]
    rfl
  · simpa only [Result.link, hμ] using hl
  · change decode δ ρ (g.type.subst μ) = a
    rw [decode_subst, hμ, ← hv, ← decode_subst, he, inv]

theorem infer_complete (ht : Core.HasType F Δ l a) {expected : Option (Core.Ty m)}
    (ha : ∀ b ∈ expected, a = b) :
    ∃ p ρ, infer Δ (forget l) expected = some p ∧
      p.link Core.Ty.param ρ = l ∧ decode Core.Ty.param ρ p.type = a :=
  factor ht Δ expected rigid Core.Ty.param (fun _ => .bool) (fun _ => rfl)
    (fun _ => rfl) (fun b hb => congrArg _ (ha b hb))

theorem infer_closed_complete {l : Core.Linked F m 0} (ht : Core.HasType F Fin.elim0 l a) :
    ∃ p ρ, infer (n := 0) Fin.elim0 (forget l) = some p ∧
      p.link Fin.elim0 ρ = l ∧ decode Fin.elim0 ρ p.type = a := by
  refine factor ht Fin.elim0 none (fun i => .var i.val) Fin.elim0
    (fun x => if h : x < m then .param ⟨x, h⟩ else .bool) ?_ (fun i => Fin.elim0 i) (by simp)
  intro i
  simp [decode]

theorem infer_principal {Γ : Core.Ctx n d} {e : Expr F d} {expected : Option (Core.Ty n)}
    {p : Result F n d} (h : infer Γ e expected = some p) (l : Core.Linked F n d) (a : Core.Ty n) :
    (forget l = e ∧ Core.HasType F Γ l a ∧ ∀ b ∈ expected, a = b) ↔
      ∃ ρ, p.link Core.Ty.param ρ = l ∧ decode Core.Ty.param ρ p.type = a := by
  constructor
  · rintro ⟨rfl, ht, ha⟩
    obtain ⟨q, ρ, hq, hl, he⟩ := infer_complete ht ha
    cases Option.some.inj (hq.symm.trans h)
    exact ⟨ρ, hl, he⟩
  · rintro ⟨ρ, rfl, rfl⟩
    obtain ⟨he, ht, ha⟩ := infer_sound h Core.Ty.param ρ
    refine ⟨he, by simpa only [Core.Ty.subst_id] using ht, fun b hb => ?_⟩
    rw [ha b hb, decode_rigid, Core.Ty.subst_id]

theorem infer_isSome_iff (Γ : Core.Ctx n d) (e : Expr F d) (expected : Option (Core.Ty n)) :
    (infer Γ e expected).isSome ↔
      ∃ l a, forget l = e ∧ Core.HasType F Γ l a ∧ ∀ b ∈ expected, a = b := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨p, h⟩
    let ρ : Nat → Core.Ty n := fun _ => .bool
    exact ⟨_, _, (infer_principal h _ _).mpr ⟨ρ, rfl, rfl⟩⟩
  · rintro ⟨l, a, rfl, ht, ha⟩
    obtain ⟨p, _, hp, _⟩ := infer_complete ht ha
    exact ⟨p, hp⟩

end Silmaril.Logic.Lem.Inference.Proofs
