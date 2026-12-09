module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Instr.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Decl
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.DeclBot
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Complete
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Link
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms

public section

/-! # Completeness for the judgement with bottom types, on `fragF2T`

* On `fragF2`, from a reachable stack, `SeqB`/`SeqOkB` derivations are `SeqT`/`SeqOk`
  derivations (`seqB_val`, `seqOkB_val`): no rule can introduce a bottom operand there.
* A terminator is accepted from a matching reachable stack, and leaves a polymorphic stack
  that `finish` accepts against any results (`finish_kill`).
* Together with principal completeness (`seq_principal2`), a `SeqOkB`-typed `fragF2T`
  sequence is accepted, and so is a `BodyB`-typed `fragF2T` body.

All recursion is structural on the syntax; there is no fuel. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

/-! ## From the bottom-typed judgement to `SeqT` on value stacks -/

theorem stackPoly_of_fragF2 : ∀ {i : BInstr}, fragF2 i = true → stackPoly i = false := by
  intro i h
  cases i <;> simp_all [fragF2, fragF1, fragF0, stackPoly, inScope, plainScope]

theorem val_ne_bot {a : List BValType} {o : Opd} (h : o ∈ a.map .val)
    (hb : o = .bot ∨ o = .botRef) : False := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp h
  rcases hb with hb | hb <;> cases hb

mutual

theorem instrB_val (i : BInstr) (hf : fragF2 i = true) {C : Ctx} {ι ι' : Init}
    {a : List BValType} {a' b' : List Opd} (ha : a' = a.map .val) (h : InstrB C ι i a' b' ι') :
    ∃ a₀ b, InstrT C ι i a₀ b ι' ∧ C.MatchesL a a₀ ∧ b' = b.map .val := by
  generalize hI : i = I at h hf
  cases h with
  | lift hT hm _ => exact ⟨_, _, hT, omatchesL_val (ha ▸ hm), rfl⟩
  | poly _ hp _ _ => rw [stackPoly_of_fragF2 hf] at hp; cases hp
  | selectBot o₁ o₂ c _ _ _ hb =>
    rcases hb with hb | hb
    · exact (val_ne_bot (o := o₁) (by rw [← ha]; simp) (.inl hb)).elim
    · exact (val_ne_bot (o := o₂) (by rw [← ha]; simp) (.inl hb)).elim
  | refAsNonNullBot o ho => exact (val_ne_bot (o := o) (by rw [← ha]; simp) ho).elim
  | brTable => simp [fragF2, fragF1, fragF0, inScope, plainScope] at hf
  | tryTable hb hc hm hS =>
    have := seqOkB_val _ (by simpa [fragF2] using hf) rfl hS
    exact ⟨_, _, .tryTable hb hc this, omatchesL_val (ha ▸ hm), rfl⟩
  | «try» => simp [fragF2, fragF1, fragF0, inScope, plainScope] at hf
  | brOnNonNullBot _ _ _ o ho => exact (val_ne_bot (o := o) (by rw [← ha]; simp) ho).elim
  | externConvertAnyBot o ho => exact (val_ne_bot (o := o) (by rw [← ha]; simp) ho).elim
  | anyConvertExternBot o ho => exact (val_ne_bot (o := o) (by rw [← ha]; simp) ho).elim
  | brOnNullBot _ _ o ho => exact (val_ne_bot (o := o) (by rw [← ha]; simp) ho).elim
  | block hb hm hS =>
    have := seqOkB_val _ (by simpa [fragF2] using hf) rfl hS
    exact ⟨_, _, .block hb this, omatchesL_val (ha ▸ hm), rfl⟩
  | loop hb hm hS =>
    have := seqOkB_val _ (by simpa [fragF2] using hf) rfl hS
    exact ⟨_, _, .loop hb this, omatchesL_val (ha ▸ hm), rfl⟩
  | «if» hb hm ht he =>
    simp only [fragF2, Bool.and_eq_true] at hf
    have h₁ := seqOkB_val _ hf.1 rfl ht
    have h₂ := seqOkB_val _ hf.2 rfl he
    exact ⟨_, _, .if hb h₁ h₂, omatchesL_val (ha ▸ hm), rfl⟩
termination_by 2 * sizeOf i + 1
decreasing_by all_goals (simp_wf; subst_vars; simp; omega)

theorem seqB_val (is : List BInstr) (hf : fragF2L is = true) {C : Ctx} {ι ι' : Init}
    {xs : List BValType} {a : List Opd} {c : List Opd} (ha : a = xs.map .val)
    (h : SeqB C ι is a c ι') : ∃ ys, c = ys.map .val ∧ SeqT C ι is xs ys ι' := by
  generalize hI : is = I at h hf
  cases h with
  | nil => subst hI; exact ⟨xs, ha, .nil⟩
  | @cons _ _ _ _ i is' pre a₁ b c' hi hr =>
    simp only [fragF2L, Bool.and_eq_true] at hf
    obtain ⟨p, a₂, rfl, hp, ha₂⟩ := List.map_eq_append_iff.mp ha.symm
    obtain ⟨a₀, b₀, hT, hm, rfl⟩ := instrB_val i hf.1 ha₂.symm hi
    obtain ⟨ys, rfl, hS⟩ := seqB_val is' hf.2 (xs := p ++ b₀) (by simp [hp]) hr
    subst hI
    exact ⟨ys, rfl, .cons hT hm hS⟩
termination_by 2 * sizeOf is + 1
decreasing_by all_goals (simp_wf; subst_vars; simp; omega)

theorem seqOkB_val (is : List BInstr) (hf : fragF2L is = true) {C : Ctx} {ι ι' : Init}
    {xs : List BValType} {a : List Opd} {rs : List BValType} (ha : a = xs.map .val)
    (h : SeqOkB C ι is a rs ι') : SeqOk C ι is xs rs ι' := by
  cases h with
  | intro hS hm =>
    obtain ⟨ys, rfl, hT⟩ := seqB_val is hf ha hS
    exact .intro hT (omatchesL_val hm)
termination_by 2 * sizeOf is + 2
decreasing_by all_goals (simp_wf; try omega)

end

/-! ## Terminators -/

theorem popTs_kill (C : Ctx) : ∀ (ts : List BValType) (s : St), C.popTs ts s.kill = .ok s.kill
  | [], s => rfl
  | t :: ts, s => by
    rw [popTs_cons, popTs_kill C ts s]
    simp [Ctx.popT, St.pop, St.kill, bind, Except.bind, pure, Except.pure]

/-- A polymorphic stack is accepted against any results. -/
theorem finish_kill (C : Ctx) (rs : List BValType) (s : St) : C.finish rs s.kill = .ok () := by
  simp only [Ctx.finish, popTs_kill, bind, Except.bind]
  simp [St.kill, pure, Except.pure]

/-- The bottom-typed rule of a terminator is one of its `InstrT` rules. -/
theorem instrB_term {p : BInstr} (hp : termPoly p = true) {C : Ctx} {ι ι' : Init}
    {a b : List Opd} (h : InstrB C ι p a b ι') :
    ∃ a₀ b₀, InstrT C ι p a₀ b₀ ι' ∧ C.OMatchesL a a₀ := by
  cases p <;> simp [termPoly] at hp <;> cases h <;> exact ⟨_, _, by assumption, by assumption⟩

/-- **A terminator's step**: its operand types end in `T`, and from a reachable stack whose
top matches `T` the checker accepts it and leaves a polymorphic stack. -/
theorem term_step {C : Ctx} (hrefl : ∀ t, C.sub t t = true) {p : BInstr}
    (hp : termPoly p = true) {ι ι' : Init} {a₀ b₀ : List BValType}
    (h : InstrT C ι p a₀ b₀ ι') : ∃ pre T, a₀ = pre ++ T ∧
      ∀ q r : List BValType, C.MatchesL r T →
        ∃ s : St, checkInstr C (stOf (q ++ r) ι) p = .ok s.kill := by
  cases p <;> simp [termPoly] at hp
  · cases h with
    | ext h => exact absurd (hasType_inScope h) (by simp [InScope])
    | plain hs => simp [plainScope] at hs
    | unreachable a b =>
      refine ⟨a₀, [], by simp, fun q r hr => ?_⟩
      exact ⟨stOf (q ++ r) ι, by simp [checkInstr, checkFlat, pure, Except.pure]⟩
  · rename_i t
    cases h with
    | ext h => exact absurd (hasType_inScope h) (by simp [InScope])
    | plain hs => simp [plainScope] at hs
    | throw ht a b =>
      refine ⟨a, _, rfl, fun q r hr => ⟨stOf q ι, ?_⟩⟩
      simp [checkInstr, checkFlat, Ctx.exnTag, ht, popTs_complete hrefl hr, bind, Except.bind,
        pure, Except.pure]
  · cases h with
    | ext h => exact absurd (hasType_inScope h) (by simp [InScope])
    | plain hs => simp [plainScope] at hs
    | throwRef a b =>
      refine ⟨a, _, rfl, fun q r hr => ⟨stOf q ι, ?_⟩⟩
      obtain ⟨u, rfl, hu⟩ := matchesL_single_inv hr
      simp [checkInstr, checkFlat, popT_complete hrefl hu, bind, Except.bind, pure, Except.pure]

  · rename_i l
    cases h with
    | ext h => exact absurd (hasType_inScope h) (by simp [InScope])
    | plain hs => simp [plainScope] at hs
    | br hl a b =>
      refine ⟨a, _, rfl, fun q r hr => ⟨stOf q ι, ?_⟩⟩
      simp [checkInstr, checkFlat, Ctx.label, hl, popTs_complete hrefl hr, bind, Except.bind,
        pure, Except.pure]
  · cases h with
    | ext h => exact absurd (hasType_inScope h) (by simp [InScope])
    | plain hs => simp [plainScope] at hs
    | «return» a b =>
      refine ⟨a, _, rfl, fun q r hr => ⟨stOf q ι, ?_⟩⟩
      simp [checkInstr, checkFlat, popTs_complete hrefl hr, bind, Except.bind, pure,
        Except.pure]
/-! ## Sequences -/

theorem seqB_append_inv {C : Ctx} :
    ∀ {is js : List BInstr} {ι ι'' : Init} {a c : List Opd}, SeqB C ι (is ++ js) a c ι'' →
      ∃ m ι', SeqB C ι is a m ι' ∧ SeqB C ι' js m c ι''
  | [], _, _, _, _, _, h => ⟨_, _, .nil, h⟩
  | i :: is, js, ι, ι'', _, c, h => by
    cases h with
    | cons hi hr =>
      obtain ⟨m, ι', h₁, h₂⟩ := seqB_append_inv hr
      exact ⟨_, _, .cons hi h₁, h₂⟩

theorem checkSeq_append (C : Ctx) :
    ∀ (s : St) (xs ys : List BInstr),
      checkSeq C s (xs ++ ys) = (checkSeq C s xs >>= fun s' => checkSeq C s' ys)
  | s, [], ys => by simp [checkSeq]
  | s, i :: xs, ys => by
    simp only [List.cons_append, checkSeq, bind_assoc]
    cases checkInstr C s i with
    | error e => rfl
    | ok s' => exact checkSeq_append C s' xs ys

theorem fragF2T_cases : ∀ {l : List BInstr}, fragF2T l = true →
    fragF2L l = true ∨ ∃ is p, l = is ++ [p] ∧ fragF2L is = true ∧ termPoly p = true
  | [], _ => .inl rfl
  | [i], h => by
    simp only [fragF2T, Bool.or_eq_true] at h
    rcases h with h | h
    · exact .inl (by simp [fragF2L, h])
    · exact .inr ⟨[], i, rfl, rfl, h⟩
  | i :: j :: is, h => by
    simp only [fragF2T, Bool.and_eq_true] at h
    rcases fragF2T_cases h.2 with h' | ⟨is', p, he, h₁, h₂⟩
    · exact .inl (by simp only [fragF2L, h.1, Bool.true_and]; exact h')
    · exact .inr ⟨i :: is', p, by rw [he]; rfl, by simp [fragF2L, h.1, h₁], h₂⟩

/-- **Completeness on `fragF2T`** for a block body: a `SeqOkB`-typed sequence is accepted
from any reachable stack matching its input, and its end state passes `finish`. -/
theorem seqOkB_complete {C : Ctx} (L : C.SubLaws) {l : List BInstr} (hf : fragF2T l = true)
    {ι ι' : Init} {xs xs₀ rs : List BValType} (h : SeqOkB C ι l (xs.map .val) rs ι')
    (h₀ : C.MatchesL xs₀ xs) :
    ∃ s, checkSeq C (stOf xs₀ ι) l = .ok s ∧ C.finish rs s = .ok () := by
  rcases fragF2T_cases hf with hf | ⟨is, p, rfl, hf, hp⟩
  · cases seqOkB_val l hf rfl h with
    | intro hT hm =>
      obtain ⟨ys₀, hc, hy⟩ := seq_principal2 L hf hT h₀
      exact ⟨_, hc, finish_complete L (matchesL_trans L hy hm)⟩
  · cases h with
    | intro hS _ =>
      obtain ⟨m, ι₁, h₁, h₂⟩ := seqB_append_inv hS
      obtain ⟨ys, rfl, hT⟩ := seqB_val is hf rfl h₁
      obtain ⟨ys₀, hc, hy⟩ := seq_principal2 L hf hT h₀
      generalize hM : ys.map Opd.val = M at h₂
      cases h₂ with
      | @cons _ _ _ _ _ _ pre a b _ hi hr =>
        obtain ⟨a₀, b₀, hT', hm'⟩ := instrB_term hp hi
        obtain ⟨P, A, hPA, rfl, rfl⟩ := List.map_eq_append_iff.mp hM
        obtain ⟨pre', T, rfl, hstep⟩ := term_step L.refl hp hT'
        obtain ⟨q, r, rfl, -, hr'⟩ := matchesL_append_inv (hPA ▸ hy)
        obtain ⟨r₁, r₂, rfl, -, hr₂⟩ :=
          matchesL_append_inv (matchesL_trans L hr' (omatchesL_val hm'))
        obtain ⟨s', hs'⟩ := hstep (q ++ r₁) r₂ hr₂
        refine ⟨s'.kill, ?_, finish_kill C rs s'⟩
        rw [checkSeq_append, hc]
        simp only [bind, Except.bind, checkSeq, ← List.append_assoc, hs', pure, Except.pure]

/-! ## Bodies and modules -/

/-- **Body completeness for `BodyB`** on `fragF2T`. -/
theorem checkBody_completeB {C : Ctx} (L : C.SubLaws) {n : Nat} {body : List BInstr}
    (hf : fragF2T body = true) (h : BodyB C n body) : checkBody C n body = .ok () := by
  obtain ⟨ι', hs⟩ := h
  have L' : ({ C with labels := [C.returns] } : Ctx).SubLaws := ⟨L.1, L.2, L.3, L.4, L.5⟩
  obtain ⟨s, hc, hfin⟩ := seqOkB_complete L' hf (xs := []) hs (matchesL_refl _ [])
  simp only [checkBody, uncovered?_eq_none]
  have hc' : checkSeq { C with labels := [C.returns] }
      { init := Array.ofFn (n := C.locals.size) (·.1 < n) } body = .ok s := hc
  simp only [bind, Except.bind, hc', hfin]

mutual

theorem fragF3_of_fragF2 (i : BInstr) (h : fragF2 i = true) : fragF3 i = true := by
  generalize hI : i = I at h ⊢
  cases I
  all_goals first
    | (simp_all [fragF2, fragF3, fragF3Flat, fragF1, fragF0, inScope, plainScope]; done)
    | skip
  case block _ _ b =>
    simp only [fragF2, fragF3] at h ⊢; exact fragF3L_of_fragF2L b h
  case loop _ _ b =>
    simp only [fragF2, fragF3] at h ⊢; exact fragF3L_of_fragF2L b h
  case «if» _ _ t e =>
    simp only [fragF2, fragF3, Bool.and_eq_true] at h ⊢
    exact ⟨fragF3L_of_fragF2L t h.1, fragF3L_of_fragF2L e h.2⟩
  case tryTable _ _ _ b =>
    simp only [fragF2, fragF3] at h ⊢; exact fragF3L_of_fragF2L b h
termination_by 2 * sizeOf i + 1
decreasing_by all_goals (simp_wf; subst_vars; simp; omega)

theorem fragF3L_of_fragF2L (is : List BInstr) (h : fragF2L is = true) : fragF3L is = true := by
  generalize hI : is = I at h ⊢
  cases I with
  | nil => rfl
  | cons i is =>
    simp only [fragF2L, fragF3L, Bool.and_eq_true] at h ⊢
    exact ⟨fragF3_of_fragF2 i h.1, fragF3L_of_fragF2L is h.2⟩
termination_by 2 * sizeOf is
decreasing_by all_goals (simp_wf; subst_vars; simp; omega)

end

theorem fragF3L_of_fragF2T {l : List BInstr} (h : fragF2T l = true) : fragF3L l = true := by
  rcases fragF2T_cases h with h | ⟨is, p, rfl, h₁, h₂⟩
  · exact fragF3L_of_fragF2L l h
  · have hp : fragF3 p = true := by
      cases p <;> simp_all [termPoly, fragF3, fragF3Flat]
    have : ∀ a b : List BInstr, fragF3L (a ++ b) = (fragF3L a && fragF3L b) := by
      intro a b; induction a with
      | nil => simp [fragF3L]
      | cons i a ih => simp [fragF3L, ih, Bool.and_assoc]
    rw [this, fragF3L_of_fragF2L is h₁]
    simp [fragF3L, hp]

theorem subLaws_body {C : Ctx} (L : C.SubLaws) (ls : Array BValType) (rs : List BValType) :
    ({ C with locals := ls, returns := rs } : Ctx).SubLaws := ⟨L.1, L.2, L.3, L.4, L.5⟩

theorem checkCode_of_body {m : Module} {C : Ctx} {c : Code} {k : Nat}
    {ps rs : List BValType} (hft : C.funcType? m.functions[k]! = some (ps, rs))
    (hl : c.locals.all C.valOk = true)
    (hb : checkBody { C with locals := (ps ++ c.locals).toArray, returns := rs } ps.length c.body
      = .ok ()) :
    checkCode m C c k = .ok () := by
  simp only [checkCode, hft, hl, hb]
  rfl

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragF2T`. -/
theorem checkModule_ok_iff_bodyB {m : Module} {cd : Bool}
    (hF : ∀ c ∈ m.code, fragF2T c.body = true) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p := by
  constructor
  · intro h
    obtain ⟨hp, hcov⟩ := checkModule_ok_iff.mp h
    obtain ⟨u, ht, h'⟩ := bind_ok hcov
    obtain ⟨v, hd, hc⟩ := bind_ok h'
    refine ⟨hp, by cases u; exact ht, by cases v; exact hd, fun p hp' => ?_⟩
    have hcode := checkCodes_mem hc p hp'
    obtain ⟨ps, rs, hft, hb⟩ := checkCode_body hcode
    exact ⟨ps, rs, hft, checkCode_locals hcode,
      checkBody_sound (fragF3L_of_fragF2T (hF p.1 (mem_of_zipIdx hp'))) hb⟩
  · rintro ⟨hp, ht, hd, hb⟩
    have L := moduleCtx_subLaws (cd := cd) (checkTypes_wf ht)
    have hc : checkCodes m (moduleCtx m cd) m.code.zipIdx = .ok () :=
      checkCodes_of_mem fun p hp' => by
        obtain ⟨ps, rs, hft, hl, hB⟩ := hb p hp'
        exact checkCode_of_body hft hl
          (checkBody_completeB (subLaws_body L _ _) (hF p.1 (mem_of_zipIdx hp')) hB)
    rw [checkModule_ok_iff]
    refine ⟨hp, ?_⟩
    simp only [checkCovered, ht, hd, hc, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
