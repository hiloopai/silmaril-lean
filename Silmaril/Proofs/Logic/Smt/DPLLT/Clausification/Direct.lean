module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Direct.Defs
import Silmaril.Logic.SAT.CNF.Thms

/-! Soundness of the direct encoder. Each node is read through one canonical assignment of the
final tables: atom `i` is the model's value of table entry `i`, gate `j` the value of gate
formula `j`. A gate's definition holds there because its formula is the source subterm itself.
Statements quantify over every extension of the current tables, so they survive later
appends. -/

public section

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Direct.Proofs

variable {U : Type} {A : Uflia.Signature U} {M : Uflia.Model A}

/-- Atom variables read the atom table; the variables above it read the gate table. -/
noncomputable def value (M : Uflia.Model A) (atoms gates : List (Uflia.Formula A)) : Assignment
  | 0 => false
  | v + 1 =>
    if h : v < atoms.length then M.eval atoms[v]
    else M.eval (gates.getD (v - atoms.length) (Uflia.Term.boolean false))

/-- The value of a signed node under the canonical assignment. -/
noncomputable def ev (M : Uflia.Model A) (atoms gates : List (Uflia.Formula A)) (l : Lit) : Bool :=
  value M atoms gates (l.1.var atoms.length) == l.2

theorem ev_neg (atoms gates : List (Uflia.Formula A)) (l : Lit) :
    ev M atoms gates l.neg = !ev M atoms gates l := by
  simp only [ev, Lit.neg]
  cases value M atoms gates (l.1.var atoms.length) <;> cases l.2 <;> rfl

theorem lit_eval (atoms gates : List (Uflia.Formula A)) (l : Lit) :
    (l.dimacs atoms.length).eval (value M atoms gates) = ev M atoms gates l := by
  obtain ⟨n, s⟩ := l
  have hn : 0 < n.var atoms.length := by cases n <;> simp [Node.var]
  have hv' : ¬ ((n.var atoms.length : Int) < 0) := by omega
  cases s <;> simp [Lit.dimacs, SAT.Lit.eval, SAT.Lit.var, SAT.Lit.pos, ev, hv', hn]

/-- The tables of `st` are prefixes of `atoms` and `gates`. -/
def Ext (st : State A) (atoms gates : List (Uflia.Formula A)) : Prop :=
  st.atoms <+: atoms ∧ st.gates <+: gates

/-- `st'` appends to the tables and clauses of `st`. -/
def Grow (st st' : State A) (new : List (List Lit)) : Prop :=
  st.atoms <+: st'.atoms ∧ st.gates <+: st'.gates ∧ st'.clauses = st.clauses ++ new

/-- Under every extension of `st`, each clause has a true literal. -/
def Sat (M : Uflia.Model A) (st : State A) (new : List (List Lit)) : Prop :=
  ∀ atoms gates, Ext st atoms gates → ∀ C ∈ new, C.any (ev M atoms gates) = true

/-- Under every extension of `st`, the literal has value `b`. -/
def Names (M : Uflia.Model A) (st : State A) (l : Lit) (b : Bool) : Prop :=
  ∀ atoms gates, Ext st atoms gates → ev M atoms gates l = b

/-- The encoding of a subterm with value `b`. -/
def Spec (M : Uflia.Model A) (st : State A) (r : State A × Lit) (b : Bool) : Prop :=
  ∃ new, Grow st r.1 new ∧ Sat M r.1 new ∧ Names M r.1 r.2 b

theorem Ext.of_grow {st st' : State A} {new} {atoms gates} (g : Grow st st' new)
    (h : Ext st' atoms gates) : Ext st atoms gates :=
  ⟨g.1.trans h.1, g.2.1.trans h.2⟩

theorem Sat.mono {st st' : State A} {new new'} (h : Sat M st new) (g : Grow st st' new') :
    Sat M st' new := fun _ _ e => h _ _ (e.of_grow g)

theorem Names.mono {st st' : State A} {new} {l b} (h : Names M st l b) (g : Grow st st' new) :
    Names M st' l b := fun _ _ e => h _ _ (e.of_grow g)

theorem Grow.trans {s₁ s₂ s₃ : State A} {n₁ n₂} (g : Grow s₁ s₂ n₁) (k : Grow s₂ s₃ n₂) :
    Grow s₁ s₃ (n₁ ++ n₂) :=
  ⟨g.1.trans k.1, g.2.1.trans k.2.1, by rw [k.2.2, g.2.2, List.append_assoc]⟩

theorem Sat.append {st : State A} {n₁ n₂} (h₁ : Sat M st n₁) (h₂ : Sat M st n₂) :
    Sat M st (n₁ ++ n₂) := fun _ _ e C hC => by
  rcases List.mem_append.mp hC with hC | hC
  exacts [h₁ _ _ e C hC, h₂ _ _ e C hC]

theorem getElem_of_prefix {xs ys : List (Uflia.Formula A)} (h : xs <+: ys) {i : Nat}
    (hi : i < xs.length) : ys[i]'(Nat.lt_of_lt_of_le hi h.length_le) = xs[i] := by
  obtain ⟨zs, rfl⟩ := h
  simp [List.getElem_append_left hi]

theorem getElem_snoc_of_prefix {xs ys : List (Uflia.Formula A)} {p : Uflia.Formula A}
    (h : xs ++ [p] <+: ys) : ∃ hl : xs.length < ys.length, ys[xs.length] = p := by
  obtain ⟨zs, rfl⟩ := h
  exact ⟨by simp, by simp⟩

theorem nil_sat {st : State A} : Sat M st [] := fun _ _ _ _ h => nomatch h

theorem grow_gate (st : State A) (f : Uflia.Formula A) (definition : Lit → List (List Lit)) :
    Grow st (gate f definition st).1 (definition (.gate st.gates.length, true)) :=
  ⟨List.prefix_refl _, List.prefix_append _ _, rfl⟩

theorem spec_atom (test : Option (AtomTest A)) (p : Uflia.Formula A) (st : State A) :
    Spec M st (atom test p st) (M.eval p) := by
  unfold atom
  split
  next i hi =>
    refine ⟨[], ⟨List.prefix_refl _, List.prefix_refl _, by simp⟩, nil_sat, ?_⟩
    obtain ⟨t, -, ht⟩ := Option.bind_eq_some_iff.mp hi
    have hfind : ∀ (xs : List (Uflia.Formula A)) i, lookup t p xs = some i →
        ∃ h : i < xs.length, xs[i] = p := by
      intro xs
      induction xs with
      | nil => intro i h; cases h
      | cons q qs ih =>
        intro i h
        simp only [lookup] at h
        split at h
        next hc => cases h; exact ⟨by simp, (t.sound hc).symm⟩
        next =>
          obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨hl, he⟩ := ih j hj
          exact ⟨by simpa using hl, by simpa using he⟩
    obtain ⟨hl, he⟩ := hfind _ _ ht
    intro atoms gates e
    simp [ev, Node.var, value, Nat.lt_of_lt_of_le hl e.1.length_le, getElem_of_prefix e.1 hl, he]
  next =>
    refine ⟨[], ⟨List.prefix_append _ _, List.prefix_refl _, by simp⟩, nil_sat, ?_⟩
    intro atoms gates e
    obtain ⟨hl, this⟩ := getElem_snoc_of_prefix e.1
    simp [ev, Node.var, value, hl, this]

theorem spec_neg {st : State A} {r : State A × Lit} {b : Bool} (h : Spec M st r b) :
    Spec M st (r.1, r.2.neg) (!b) := by
  obtain ⟨new, g, s, n⟩ := h
  exact ⟨new, g, s, fun _ _ e => by rw [ev_neg, n _ _ e]⟩

/-- A fresh gate whose definition holds whenever the gate has the value of its formula. -/
theorem spec_gate {st : State A} (f : Uflia.Formula A) (definition : Lit → List (List Lit))
    (b : Bool) (hf : M.eval f = b)
    (hdef : ∀ atoms gates, Ext (gate f definition st).1 atoms gates →
      ev M atoms gates (.gate st.gates.length, true) = b →
      ∀ C ∈ definition (.gate st.gates.length, true), C.any (ev M atoms gates) = true) :
    Spec M st (gate f definition st) b := by
  have hname : Names M (gate f definition st).1 (gate f definition st).2 b := by
    intro atoms gates e
    obtain ⟨hl, this⟩ := getElem_snoc_of_prefix e.2
    have hn : ¬ atoms.length + st.gates.length < atoms.length := by omega
    simp [gate, ev, Node.var, value, hn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hl, this, hf]
  exact ⟨_, grow_gate st f definition,
    fun atoms gates e => hdef atoms gates e (hname atoms gates e), hname⟩

/-! Each definition holds whenever the gate literal has the value of its operation. -/

theorem const_ok {ev : Lit → Bool} (hneg : ∀ l, ev l.neg = !ev l) (b : Bool) (g : Lit)
    (hg : ev g = b) : ∀ C ∈ constDef b g, C.any ev = true := by
  intro C hC
  simp only [constDef, List.mem_singleton] at hC
  subst hC
  cases b <;> simp [hneg, hg]

theorem and_ok {ev : Lit → Bool} (hneg : ∀ l, ev l.neg = !ev l) (a b g : Lit)
    (hg : ev g = (ev a && ev b)) : ∀ C ∈ andDef a b g, C.any ev = true := by
  intro C hC
  simp only [andDef, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl <;>
    simp only [List.any_cons, List.any_nil, hneg, hg] <;> cases ev a <;> cases ev b <;> rfl

theorem or_ok {ev : Lit → Bool} (hneg : ∀ l, ev l.neg = !ev l) (a b g : Lit)
    (hg : ev g = (ev a || ev b)) : ∀ C ∈ orDef a b g, C.any ev = true := by
  intro C hC
  simp only [orDef, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl <;>
    simp only [List.any_cons, List.any_nil, hneg, hg] <;> cases ev a <;> cases ev b <;> rfl

theorem iff_ok {ev : Lit → Bool} (hneg : ∀ l, ev l.neg = !ev l) (a b g : Lit)
    (hg : ev g = (ev a == ev b)) : ∀ C ∈ iffDef a b g, C.any ev = true := by
  intro C hC
  simp only [iffDef, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl <;>
    simp only [List.any_cons, List.any_nil, hneg, hg] <;> cases ev a <;> cases ev b <;> rfl

theorem ite_ok {ev : Lit → Bool} (hneg : ∀ l, ev l.neg = !ev l) (c a b g : Lit)
    (hg : ev g = (if ev c = true then ev a else ev b)) : ∀ C ∈ iteDef c a b g, C.any ev = true := by
  intro C hC
  simp only [iteDef, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl <;>
    simp only [List.any_cons, List.any_nil, hneg, hg] <;>
    cases ev c <;> cases ev a <;> cases ev b <;> rfl

private theorem bool_eq (M : Uflia.Model A) (args : Fin 2 → Uflia.Formula A) :
    M.eval (.app (.eq .bool) args) = (M.eval (args 0) == M.eval (args 1)) := by
  change @decide (M.eval (args 0) = M.eval (args 1)) (Classical.propDecidable _) = _
  cases M.eval (args 0) <;> cases M.eval (args 1) <;> simp

private theorem bool_ite (M : Uflia.Model A)
    (args : (i : Fin 3) → Uflia.Term A (Fin.cases .bool (fun _ => .bool) i)) :
    M.eval (.app (.ite .bool) args) =
      (if (M.eval (args 0) : Bool) = true then (M.eval (args 1) : Bool)
        else (M.eval (args 2) : Bool)) := by
  change @ite Bool ((M.eval (args 0) : Bool) = true) (Classical.propDecidable _)
    (M.eval (args 1)) (M.eval (args 2)) = _
  exact congrArg (fun d : Decidable ((M.eval (args 0) : Bool) = true) =>
    @ite Bool _ d (M.eval (args 1)) (M.eval (args 2))) (Subsingleton.elim _ _)

/-- A binary gate after two encoded children. -/
theorem spec_binary {st : State A} {l r : State A × Lit} {b₁ b₂ : Bool}
    (op : Bool → Bool → Bool) (f : Uflia.Formula A) (hf : M.eval f = op b₁ b₂)
    (definition : Lit → Lit → Lit → List (List Lit))
    (ok : ∀ ev : Lit → Bool, (∀ l, ev l.neg = !ev l) → ∀ a b g,
      ev g = op (ev a) (ev b) → ∀ C ∈ definition a b g, C.any ev = true)
    (hl : Spec M st l b₁) (hr : Spec M l.1 r b₂) :
    Spec M st (gate f (definition l.2 r.2) r.1) (op b₁ b₂) := by
  obtain ⟨n₁, g₁, s₁, k₁⟩ := hl
  obtain ⟨n₂, g₂, s₂, k₂⟩ := hr
  obtain ⟨n₃, g₃, s₃, k₃⟩ := spec_gate (M := M) (st := r.1) f (definition l.2 r.2) _ hf
    (fun atoms gates e hg => ok _ (ev_neg atoms gates) _ _ _ (by
      have e' := e.of_grow (grow_gate _ _ _)
      rw [hg, k₂ _ _ e', (k₁.mono g₂) _ _ e']))
  exact ⟨_, (g₁.trans g₂).trans g₃, ((s₁.mono g₂).mono g₃).append (s₂.mono g₃) |>.append s₃, k₃⟩

/-- A Boolean `ite` gate after three encoded children. -/
theorem spec_ternary {st : State A} {c l r : State A × Lit} {b₀ b₁ b₂ : Bool}
    (f : Uflia.Formula A) (hf : M.eval f = if b₀ = true then b₁ else b₂)
    (hc : Spec M st c b₀) (hl : Spec M c.1 l b₁) (hr : Spec M l.1 r b₂) :
    Spec M st (gate f (iteDef c.2 l.2 r.2) r.1) (if b₀ = true then b₁ else b₂) := by
  obtain ⟨n₀, g₀, s₀, k₀⟩ := hc
  obtain ⟨n₁, g₁, s₁, k₁⟩ := hl
  obtain ⟨n₂, g₂, s₂, k₂⟩ := hr
  obtain ⟨n₃, g₃, s₃, k₃⟩ := spec_gate (M := M) (st := r.1) f (iteDef c.2 l.2 r.2) _ hf
    (fun atoms gates e hg => ite_ok (ev_neg atoms gates) _ _ _ _ (by
      have e' := e.of_grow (grow_gate _ _ _)
      rw [hg, k₂ _ _ e', (k₁.mono g₂) _ _ e', ((k₀.mono g₁).mono g₂) _ _ e']))
  exact ⟨_, ((g₀.trans g₁).trans g₂).trans g₃,
    ((((s₀.mono g₁).mono g₂).mono g₃).append ((s₁.mono g₂).mono g₃)).append (s₂.mono g₃)
      |>.append s₃, k₃⟩

theorem spec_formula (test : Option (AtomTest A)) {sort : Uflia.SortCode U}
    (p : Uflia.Term A sort) (st : State A) (hs : sort = .bool) :
    Spec M st (formula test p st hs) (M.eval (cast (congrArg (Uflia.Term A) hs) p)) := by
  induction p generalizing st with
  | var i => exact i.elim0
  | app op args ih =>
    change Uflia.Operation A _ _ _ at op
    cases op with
    | boolean b =>
      exact spec_gate _ _ b rfl fun atoms gates _ hg => const_ok (ev_neg atoms gates) b _ hg
    | not => exact spec_neg (ih 0 st rfl)
    | and => exact spec_binary (· && ·) _ rfl andDef (fun _ hneg => and_ok hneg) (ih 0 st rfl) (ih 1 _ rfl)
    | or => exact spec_binary (· || ·) _ rfl orDef (fun _ hneg => or_ok hneg) (ih 0 st rfl) (ih 1 _ rfl)
    | eq s =>
      cases s with
      | bool =>
        change Spec M st _ (M.eval (.app (.eq .bool) args))
        rw [bool_eq]
        exact spec_binary (· == ·) _ (bool_eq M args) iffDef (fun _ hneg => iff_ok hneg)
          (ih 0 st rfl) (ih 1 _ rfl)
      | int => exact spec_atom _ _ _
      | user => exact spec_atom _ _ _
    | ite s =>
      cases hs
      change Spec M st _ (M.eval (.app (.ite .bool) args))
      rw [bool_ite]
      exact spec_ternary _ (bool_ite M args) (ih 0 st rfl) (ih 1 _ rfl) (ih 2 _ rfl)
    | uf => exact spec_atom _ _ _
    | le => exact spec_atom _ _ _
    | lt => exact spec_atom _ _ _
    | integer | add | sub | scale => cases hs

theorem spec_problem (test : Option (AtomTest A)) (Γ : Uflia.Problem A) (hΓ : Γ.Holds M) :
    ∀ st : State A, ∃ new, Grow st (problem test Γ st) new ∧ Sat M (problem test Γ st) new := by
  induction Γ with
  | nil => exact fun st => ⟨[], ⟨List.prefix_refl _, List.prefix_refl _, by simp [problem]⟩,
      fun _ _ _ _ h => by cases h⟩
  | cons p ps ih =>
    intro st
    have hp : M.eval p = true := hΓ p List.mem_cons_self
    obtain ⟨n₁, g₁, s₁, k₁⟩ := spec_formula (M := M) test p st rfl
    let st₁ : State A := { (formula test p st rfl).1 with
      clauses := (formula test p st rfl).1.clauses ++ [[(formula test p st rfl).2]] }
    have g₂ : Grow (formula test p st rfl).1 st₁ [[(formula test p st rfl).2]] :=
      ⟨List.prefix_refl _, List.prefix_refl _, rfl⟩
    obtain ⟨n₃, g₃, s₃⟩ := ih (fun q hq => hΓ q (List.mem_cons_of_mem _ hq)) st₁
    refine ⟨_, (g₁.trans g₂).trans g₃, ((s₁.mono g₂).mono g₃).append ?_ |>.append s₃⟩
    intro atoms gates e C hC
    simp only [List.mem_singleton] at hC
    subst hC
    have := (k₁.mono g₂).mono g₃ atoms gates e
    simp [this, hp]

theorem encode_faithful (test : Option (AtomTest A)) (Γ : Uflia.Problem A) :
    Faithful (encode test Γ).atoms Γ (encode test Γ).cnf := by
  intro M hΓ
  obtain ⟨new, g, s⟩ := spec_problem (M := M) test Γ hΓ .empty
  change ∃ τ, Realizes (problem test Γ .empty).encoding.atoms M τ ∧
    SAT.CNF.eval τ (problem test Γ .empty).encoding.cnf = true
  generalize problem test Γ .empty = st at g s
  refine ⟨value M st.atoms st.gates, fun i => ?_, ?_⟩
  · have hi : i.val < st.atoms.length := i.isLt
    simp only [value, hi, dite_true]
    rfl
  · rw [SAT.CNF.eval_eq_true_iff]
    intro C hC
    simp only [State.encoding, List.mem_map] at hC
    obtain ⟨D, hD, rfl⟩ := hC
    rw [g.2.2] at hD
    simp only [State.empty, List.nil_append] at hD
    have := s st.atoms st.gates ⟨List.prefix_refl _, List.prefix_refl _⟩ D hD
    simpa [SAT.Clause.eval, List.any_map, Function.comp_def, lit_eval] using this

theorem eq_of_sameAtoms {t : AtomTest A} :
    ∀ {xs ys : List (Uflia.Formula A)}, sameAtoms t xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => Bool.noConfusion h
  | _ :: _, _ :: _, h => by
    simp only [sameAtoms, Bool.and_eq_true] at h
    rw [t.sound h.1, eq_of_sameAtoms h.2]

theorem check_sound {test : AtomTest A} {Γ : Uflia.Problem A} {c : Candidate A}
    (h : c.check test Γ = true) :
    c.atoms = (encode (some test) Γ).atoms ∧ c.cnf = (encode (some test) Γ).cnf := by
  simp only [Candidate.check, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨?_, h.1⟩
  obtain ⟨⟨⟨xs⟩⟩, _⟩ := c
  cases eq_of_sameAtoms h.2
  rfl

theorem cnf_no_zero (e : Encoding A) (st : State A) (he : e = st.encoding) :
    ∀ C ∈ e.cnf, (0 : SAT.Lit) ∉ C := by
  subst he
  intro C hC h
  simp only [State.encoding, List.mem_map] at hC
  obtain ⟨D, _, rfl⟩ := hC
  obtain ⟨⟨n, s⟩, _, hl⟩ := List.mem_map.mp h
  have hn : 0 < n.var st.atoms.length := by cases n <;> simp [Node.var]
  cases s <;> simp [Lit.dimacs] at hl <;> omega

end Silmaril.Logic.Smt.DPLLT.Clausification.Direct.Proofs
