module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Complete.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Decl
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Link
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.DeclBot

public section

/-! # Completeness of the module verdict for declaratively typed bodies

The converse direction of `Link`: on the reachable structured fragment `fragF2`, a body
typed by the declarative judgement `BodyT` is accepted by `checkBody`, and a module whose
types and declarations pass and whose bodies are all so typed is accepted by
`checkModule`. The proofs are structural (principal completeness `seq_principal2`, then
`finish_complete`); there is no fuel. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

/-- **Body completeness** on `fragF2`, under `C.SubLaws`. -/
theorem checkBody_complete {C : Ctx} (L : C.SubLaws) {n : Nat} {body : List BInstr}
    (hf : fragF2L body = true) (h : BodyT C n body) : checkBody C n body = .ok () := by
  obtain ⟨ι', hs⟩ := h
  cases hs with
  | intro hseq hm =>
    have L' : ({ C with labels := [C.returns] } : Ctx).SubLaws := ⟨L.1, L.2, L.3, L.4, L.5⟩
    obtain ⟨ys₀, hc, hy⟩ := seq_principal2 L' hf hseq (matchesL_refl _ [])
    have hfin := finish_complete L' (ι := ι') (matchesL_trans L' hy hm)
    simp only [checkBody, uncovered?_eq_none]
    have hc' : checkSeq { C with labels := [C.returns] }
        { init := Array.ofFn (n := C.locals.size) (·.1 < n) } body = .ok (stOf ys₀ ι') := hc
    simp only [bind, Except.bind, hc', hfin]

theorem checkCodes_of_mem {m : Module} {C : Ctx} :
    ∀ {cs : List (Code × Nat)}, (∀ p ∈ cs, checkCode m C p.1 p.2 = .ok ()) →
      checkCodes m C cs = .ok ()
  | [], _ => rfl
  | (c, k) :: rest, h => by
    simp only [checkCodes, h (c, k) (List.mem_cons_self ..), bind, Except.bind]
    exact checkCodes_of_mem fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem checkCode_of_bodyT {m : Module} {C : Ctx} (L : C.SubLaws) {c : Code} {k : Nat}
    {ps rs : List BValType} (hft : C.funcType? m.functions[k]! = some (ps, rs))
    (hl : c.locals.all C.valOk = true) (hf : fragF2L c.body = true)
    (hb : BodyT { C with locals := (ps ++ c.locals).toArray, returns := rs } ps.length c.body) :
    checkCode m C c k = .ok () := by
  have L' : ({ C with locals := (ps ++ c.locals).toArray, returns := rs } : Ctx).SubLaws :=
    ⟨L.1, L.2, L.3, L.4, L.5⟩
  simp only [checkCode, hft, hl, checkBody_complete L' hf hb]
  rfl

/-- **Module completeness** on `fragF2`. -/
theorem checkModule_of_bodyT {m : Module} {cd : Bool}
    (hp : cd = true ∨ Proposal.customDescriptors ∉ m.proposals)
    (ht : checkTypes m.types = .ok ()) (hd : checkDecls m (moduleCtx m cd) = .ok ())
    (hb : ∀ p ∈ m.code.zipIdx, ∃ ps rs,
      (moduleCtx m cd).funcType? m.functions[p.2]! = some (ps, rs) ∧
      p.1.locals.all (moduleCtx m cd).valOk = true ∧ fragF2L p.1.body = true ∧
      BodyT { moduleCtx m cd with locals := (ps ++ p.1.locals).toArray, returns := rs }
        ps.length p.1.body) :
    checkModule m cd = .ok := by
  have L := moduleCtx_subLaws (cd := cd) (checkTypes_wf ht)
  have hc : checkCodes m (moduleCtx m cd) m.code.zipIdx = .ok () := checkCodes_of_mem fun p hp => by
    obtain ⟨ps, rs, hft, hl, hf, hB⟩ := hb p hp
    exact checkCode_of_bodyT L hft hl hf hB
  rw [checkModule_ok_iff]
  refine ⟨hp, ?_⟩
  simp only [checkCovered, ht, hd, hc, bind, Except.bind]

/-! ## Soundness into `BodyT` on `fragF2` -/

theorem omatchesL_val {C : Ctx} :
    ∀ {ys rs : List BValType}, C.OMatchesL (ys.map .val) rs → C.MatchesL ys rs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h₁, h₂⟩ => ⟨h₁, omatchesL_val h₂⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- **Body soundness into `BodyT`** on `fragF2`: an accepted reachable structured body is typed
by the declarative judgement without bottom types. -/
theorem checkBody_bodyT {C : Ctx} {n : Nat} {body : List BInstr} (hf : fragF2L body = true)
    (h : checkBody C n body = .ok ()) : BodyT C n body := by
  simp only [checkBody, uncovered?_eq_none] at h
  cases hc : checkSeq { C with labels := [C.returns] }
      { init := Array.ofFn (n := C.locals.size) (·.1 < n) } body with
  | error e => simp [hc, bind, Except.bind] at h
  | ok s =>
    simp only [hc, bind, Except.bind] at h
    have hfin : ({ C with labels := [C.returns] } : Ctx).finish C.returns s = .ok () := by
      revert h; cases ({ C with labels := [C.returns] } : Ctx).finish C.returns s <;> simp
    obtain ⟨ys, ι', rfl, hseq⟩ := seq_sound2 body hf (xs := []) hc
    obtain ⟨ys', hi, hm⟩ := finish_back hfin
    rw [inst_stOf hi] at hm
    exact ⟨ι', .intro hseq (omatchesL_val hm)⟩

theorem checkCode_locals {m : Module} {C : Ctx} {c : Code} {k : Nat}
    (h : checkCode m C c k = .ok ()) : c.locals.all C.valOk = true := by
  simp only [checkCode] at h
  split at h
  · by_cases hl : c.locals.all C.valOk = true
    · exact hl
    · simp [hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · cases h

theorem mem_of_zipIdx {α : Type} {l : List α} {p : α × Nat} (h : p ∈ l.zipIdx) :
    p.1 ∈ l := by
  obtain ⟨h₁, h₂⟩ := List.mem_zipIdx' h
  exact h₂ ▸ List.getElem_mem h₁

/-- **The module verdict, characterized** on `fragF2` bodies. -/
theorem checkModule_ok_iff_bodyT {m : Module} {cd : Bool}
    (hF : ∀ c ∈ m.code, fragF2L c.body = true) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTyped m cd p := by
  constructor
  · intro h
    obtain ⟨hp, hcov⟩ := checkModule_ok_iff.mp h
    obtain ⟨u, ht, h'⟩ := bind_ok hcov
    obtain ⟨v, hd, hc⟩ := bind_ok h'
    refine ⟨hp, by cases u; exact ht, by cases v; exact hd, fun p hp' => ?_⟩
    have hcode := checkCodes_mem hc p hp'
    obtain ⟨ps, rs, hft, hb⟩ := checkCode_body hcode
    have hfp : fragF2L p.1.body = true := hF p.1 (mem_of_zipIdx hp')
    exact ⟨ps, rs, hft, checkCode_locals hcode, checkBody_bodyT hfp hb⟩
  · rintro ⟨hp, ht, hd, hb⟩
    refine checkModule_of_bodyT hp ht hd fun p hp' => ?_
    obtain ⟨ps, rs, hft, hl, hB⟩ := hb p hp'
    have hfp : fragF2L p.1.body = true := hF p.1 (mem_of_zipIdx hp')
    exact ⟨ps, rs, hft, hl, hfp, hB⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
