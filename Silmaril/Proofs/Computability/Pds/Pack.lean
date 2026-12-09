module

public import Silmaril.Computability.Pds.Pack.Defs
public import Silmaril.Computability.Pds.Wire.Thms
public import Silmaril.Computability.Pds.Grammar.Thms
public import Silmaril.Computability.Pds.Store.Thms
public import Silmaril.Computability.Pds.Raw.Thms
public import Silmaril.Computability.Pds.Encode.Thms
public import Silmaril.Computability.Pds.Machine.Thms
public import Silmaril.Computability.Pds.Normalize.Thms
import Mathlib.Tactic.Ring

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Pack

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Checker
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Pack
open Silmaril.Computability.Pds.Raw
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.Wire
open Turing

/-! ## Runs, with their counts rewritten -/

theorem RunsTo.cast {k k' : Nat} {c c' : TM2.Cfg palph PLbl St}
    (h : RunsTo packProgram k c c') (e : k = k') : RunsTo packProgram k' c c' := e ▸ h

/-! ## The wiring: the grammar's side embeds -/

/-- The labels at which the packer runs the grammar. -/
def IsQ (l : PLbl) : Prop := ∃ q, l = PLbl.q q

theorem embeds_gHalt : Embeds IsQ gHalt packProgram := by
  rintro _ ⟨q, rfl⟩
  rfl

theorem embeds_gStay : Embeds IsQ gStay packProgram := by
  rintro _ ⟨q, rfl⟩
  rfl

theorem gHalt_off : ∀ l, ¬ IsQ l → gHalt l = .halt := by
  intro l hl
  cases l with
  | q q => exact absurd ⟨q, rfl⟩ hl
  | cv d => rfl
  | sp d => rfl
  | tk => rfl
  | ez => rfl
  | ew => rfl
  | ex => rfl
  | ef => rfl
  | cr => rfl
  | tw => rfl
  | ok => rfl
  | a1 d => rfl
  | a2 d => rfl
  | hand => rfl
  | n l => rfl

theorem gStay_off : ∀ l, ¬ IsQ l → gStay l = .goto fun _ => l := by
  intro l hl
  cases l with
  | q q => exact absurd ⟨q, rfl⟩ hl
  | cv d => rfl
  | sp d => rfl
  | tk => rfl
  | ez => rfl
  | ew => rfl
  | ex => rfl
  | ef => rfl
  | cr => rfl
  | tw => rfl
  | ok => rfl
  | a1 d => rfl
  | a2 d => rfl
  | hand => rfl
  | n l => rfl

/-! ## #7500's fields, valid at the packer's labels -/

section Fields

variable (M : PLbl → TM2.Stmt alph PLbl St) (hM : ∀ l, M (.q l) = qStmt l)
include hM

theorem fPState_valid : Valid M fPState :=
  tagF_valid _ (unaryF_valid _ (PLbl.q (.num .sn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (unaryF_valid _ (PLbl.q (.num .sn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    (PLbl.q (.tag .st .p1)) (PLbl.q (.tag .st .p2)) rfl (by rw [hM]; rfl) (by rw [hM]; rfl)

theorem fPStates_valid : Valid M fPStates :=
  listF_valid fPState (fPState_valid M hM) .c0 (.q (.lst .states .l1)) (.q (.lst .states .l2))
    (.q (.lst .states .loop)) (.cv .decl) (by rw [hM]; rfl) (by rw [hM]; rfl)
    (by rw [hM]; rfl) rfl rfl

theorem fPLetter_valid : Valid M fPLetter :=
  unaryF_valid _ (.q (.num .le .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl)

theorem fPLetters_valid : Valid M fPLetters :=
  listF_valid fPLetter (fPLetter_valid M hM) .c0 (.q (.lst .letters .l1))
    (.q (.lst .letters .l2)) (.q (.lst .letters .loop)) (.cv .letr) (by rw [hM]; rfl)
    (by rw [hM]; rfl) (by rw [hM]; rfl) rfl rfl

theorem fPPush_valid : Valid M fPPush :=
  unaryF_valid _ (PLbl.q (.num .pu .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl)

theorem fPTarget_valid : Valid M fPTarget :=
  prodF_valid _ (unaryF_valid _ (PLbl.q (.num .lc .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (listF_valid fPPush (fPPush_valid M hM) .c2 (PLbl.q (.lst .push .l1))
      (PLbl.q (.lst .push .l2)) (PLbl.q (.lst .push .loop)) (PLbl.q (.lst .targets .loop))
      (by rw [hM]; rfl) (by rw [hM]; rfl) (by rw [hM]; rfl) rfl rfl) rfl

theorem fPRule_valid : Valid M fPRule :=
  prodF_valid _ (unaryF_valid _ (PLbl.q (.num .rs .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (prodF_valid _
      (unaryF_valid _ (PLbl.q (.num .rp .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
      _ (listF_valid fPTarget (fPTarget_valid M hM) .c1 (PLbl.q (.lst .targets .l1))
        (PLbl.q (.lst .targets .l2)) (PLbl.q (.lst .targets .loop))
        (PLbl.q (.lst .rules .loop)) (by rw [hM]; rfl) (by rw [hM]; rfl) (by rw [hM]; rfl)
        rfl rfl) rfl) rfl

theorem fPRules_valid : Valid M fPRules :=
  listF_valid fPRule (fPRule_valid M hM) .c0 (PLbl.q (.lst .rules .l1))
    (PLbl.q (.lst .rules .l2)) (PLbl.q (.lst .rules .loop)) .tk (by rw [hM]; rfl)
    (by rw [hM]; rfl) (by rw [hM]; rfl) rfl rfl

end Fields

/-! ## Tokens, bits and records -/

theorem tokensBits_append (a b : List Tok) :
    tokensBits (a ++ b) = tokensBits a ++ tokensBits b := by
  simp [tokensBits]

theorem tokensBits_cons (t : Tok) (ts : List Tok) :
    tokensBits (t :: ts) = tokenBits t ++ tokensBits ts := by
  simp [tokensBits]

theorem encListB_tokens {α : Type} (eb : α → List Bool) (et : α → List Tok)
    (h : ∀ a, eb a = tokensBits (et a)) (xs : List α) :
    encListB eb xs = tokensBits (encListWith et xs) := by
  unfold encListB encListWith
  rw [tokensBits_append]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.flatMap_cons, tokensBits_append, h, ih]

theorem encStateB_tokens (x : Nat ⊕ Nat) : encStateB x = tokensBits (encState x) := by
  cases x <;> rfl

theorem encListB_states (xs : List (Nat ⊕ Nat)) :
    encListB encStateB xs = tokensBits (encListWith encState xs) :=
  encListB_tokens _ _ encStateB_tokens xs

theorem encListB_letters (cs : List Nat) :
    encListB encNum cs = tokensBits (encListWith encNat cs) :=
  encListB_tokens _ _ (fun _ => rfl) cs

theorem splitToks_append (a b : List Tok) : splitToks (a ++ b) = splitToks a ++ splitToks b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [splitToks, ih]

theorem splitToks_cons (t : Tok) (ts : List Tok) :
    splitToks (t :: ts) = splitToks [t] ++ splitToks ts := by
  rw [← splitToks_append]
  rfl

theorem splitToks_encNat (n : Nat) (ts : List Tok) :
    splitToks (encNat n ++ ts) = (encNat n).map WSym.tok ++ WSym.sep :: splitToks ts := by
  induction n with
  | zero => simp [encNat, splitToks]
  | succ n ih =>
    have hu : encNat (n + 1) = Tok.u :: encNat n := by
      simp [encNat, List.replicate_succ]
    rw [hu, List.cons_append, splitToks, ih]
    simp

theorem splitToks_letters (cs : List Nat) : splitToks (cs.flatMap encNat) = letterStore cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, splitToks_encNat, ih]
    simp [letterStore, storeSyms, recSyms]

/-! ## The record writer, the stripper, and the list writer -/

theorem upd_out (bs : List Bool) (o o' : List Bool) (cs : Ctr → List Unit) :
    Function.update (stks bs o cs) Stk.out o' = stks bs o' cs := by
  funext k
  cases k with
  | inp => rw [Function.update_of_ne (by simp)]; rfl
  | out => rw [Function.update_self]; rfl
  | ctr d => rw [Function.update_of_ne (by simp)]; rfl

theorem step_cv (d : Dst) (self exit : PLbl) (hM : packProgram self = cvGen d self exit)
    (t : Tok) (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start self bs ((tokenBits t).reverse ++ o) cs E)
      = some (pcfg .start self bs o cs (Function.update E d (splitToks [t] ++ E d))) := by
  cases t <;>
  · show some (TM2.stepAux (packProgram self) _ _) = _
    rw [hM]
    simp [cvGen, popEcho, pushRec, TM2.stepAux, tokenBits, extStk_update_inl,
      extStk_update_inr, extStk_inl, extStk_inr, stks, upd_out, pcfg, extCfg, cfg, splitToks]

theorem step_cv_nil (d : Dst) (self exit : PLbl) (hM : packProgram self = cvGen d self exit)
    (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start self bs [] cs E)
      = some (pcfg .start exit bs [] cs E) := by
  show some (TM2.stepAux (packProgram self) _ _) = _
  rw [hM]
  simp [cvGen, popEcho, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out, pcfg,
    extCfg, cfg]

theorem step_sp_u (d : Dst) (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym)
    (R : List WSym) :
    TM2.step packProgram (pcfg .start (.sp d) bs o cs (Function.update E d (.tok .u :: R)))
      = some (pcfg .start (.sp d) bs o cs (Function.update E d R)) := by
  show some (TM2.stepAux (spStmt d) _ _) = _
  simp [spStmt, TM2.stepAux, extStk_update_inr, extStk_inr, pcfg, extCfg, cfg]

theorem step_sp_s (d : Dst) (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym)
    (R : List WSym) :
    TM2.step packProgram
        (pcfg .start (.sp d) bs o cs (Function.update E d (.tok .s :: .sep :: R)))
      = some (pcfg .start (spCont d) bs o cs (Function.update E d R)) := by
  show some (TM2.stepAux (spStmt d) _ _) = _
  simp [spStmt, TM2.stepAux, extStk_update_inr, extStk_inr, pcfg, extCfg, cfg]

/-- **The record writer, token by token.** -/
theorem cv_run (d : Dst) (self exit : PLbl) (hM : packProgram self = cvGen d self exit)
    (bs : List Bool) (cs : Ctr → List Unit) :
    ∀ (ts : List Tok) (o : List Bool) (E : Dst → List WSym),
      RunsTo packProgram ts.length (pcfg .start self bs ((tokensBits ts).reverse ++ o) cs E)
        (pcfg .start self bs o cs (Function.update E d (splitToks ts ++ E d))) := by
  intro ts
  induction ts with
  | nil =>
    intro o E
    simp only [tokensBits, List.flatMap_nil, List.reverse_nil, List.nil_append]
    rw [show splitToks [] = [] from rfl, List.nil_append, Function.update_eq_self]
    exact RunsTo.refl _ _
  | cons t ts ih =>
    intro o E
    have hb : (tokensBits (t :: ts)).reverse ++ o
        = (tokensBits ts).reverse ++ ((tokenBits t).reverse ++ o) := by
      rw [tokensBits_cons, List.reverse_append, List.append_assoc]
    rw [hb]
    have h2 := RunsTo.one (step_cv d self exit hM t bs o cs
      (Function.update E d (splitToks ts ++ E d)))
    rw [Function.update_idem, Function.update_self, ← List.append_assoc,
      ← splitToks_cons] at h2
    exact RunsTo.trans (ih _ E) h2

/-- **The stripper**: a unary prefix, its terminator and its separator. -/
theorem sp_run (d : Dst) (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym)
    (R : List WSym) :
    ∀ n : Nat, RunsTo packProgram (n + 1)
      (pcfg .start (.sp d) bs o cs
        (Function.update E d ((encNat n).map WSym.tok ++ WSym.sep :: R)))
      (pcfg .start (spCont d) bs o cs (Function.update E d R)) := by
  intro n
  induction n with
  | zero => exact RunsTo.one (step_sp_s d bs o cs E R)
  | succ n ih =>
    have hu : (encNat (n + 1)).map WSym.tok ++ WSym.sep :: R
        = WSym.tok .u :: ((encNat n).map WSym.tok ++ WSym.sep :: R) := by
      simp [encNat, List.replicate_succ]
    rw [hu]
    exact RunsTo.cast (RunsTo.trans (RunsTo.one (step_sp_u d bs o cs E _)) ih) (by omega)

/-- **The length-prefixed list writer.** From a list's echo — its encoding reversed — to its
records on `d`, in order, the prefix stripped, at the next field's entry. Any element encoding
`body` whose split is `store` will do. -/
theorem write_run (d : Dst) (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym)
    (n : Nat) (body : List Tok) (store : List WSym) (hbody : splitToks body = store) :
    RunsTo packProgram (writeCost (encNat n ++ body).length n)
      (pcfg .start (.cv d) bs (tokensBits (encNat n ++ body)).reverse cs E)
      (pcfg .start (spCont d) bs [] cs (Function.update E d (store ++ E d))) := by
  have h1 := cv_run d (.cv d) (.sp d) rfl bs cs (encNat n ++ body) [] E
  rw [List.append_nil] at h1
  have h2 := RunsTo.one (step_cv_nil d (.cv d) (.sp d) rfl bs cs
    (Function.update E d (splitToks (encNat n ++ body) ++ E d)))
  have h3 := sp_run d bs [] cs E (store ++ E d) n
  rw [splitToks_encNat, hbody, List.append_assoc, List.cons_append] at h1 h2
  exact RunsTo.trans (RunsTo.trans h1 h2) h3

/-! ## The two phases -/

theorem states_phase {bs bs₁ : List Bool} {xs : List (Nat ⊕ Nat)}
    (h : decListB specState bs = some (xs, bs₁)) (E : Dst → List WSym) :
    RunsTo packProgram
      (costListB costStateB xs + writeCost (encListWith encState xs).length xs.length)
      (pcfg .start packEntry bs [] noCtr E)
      (pcfg .start (.q (.lst .letters .l1)) bs₁ [] noCtr
        (Function.update E .decl (stateStore xs ++ E .decl))) := by
  have r := (fPStates_valid gHalt (fun _ => rfl)).run xs bs bs₁ [] noCtr h (fun _ _ => rfl)
  have p := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at p
  change RunsTo packProgram (costListB costStateB xs) (pcfg .start packEntry bs [] noCtr E)
    (pcfg .start (.cv .decl) bs₁ (encListB encStateB xs).reverse noCtr E) at p
  rw [encListB_states] at p
  exact RunsTo.trans p
    (write_run .decl bs₁ noCtr E xs.length _ _ (splitToks_states xs))

theorem letters_phase {bs bs₁ : List Bool} {cs : List Nat}
    (h : decListB specNum bs = some (cs, bs₁)) (E : Dst → List WSym) :
    RunsTo packProgram
      (costListB costNum cs + writeCost (encListWith encNat cs).length cs.length)
      (pcfg .start (.q (.lst .letters .l1)) bs [] noCtr E)
      (pcfg .start (.q (.lst .rules .l1)) bs₁ [] noCtr
        (Function.update E .letr (letterStore cs ++ E .letr))) := by
  have r := (fPLetters_valid gHalt (fun _ => rfl)).run cs bs bs₁ [] noCtr h (fun _ _ => rfl)
  have p := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at p
  change RunsTo packProgram (costListB costNum cs)
    (pcfg .start (.q (.lst .letters .l1)) bs [] noCtr E)
    (pcfg .start (.cv .letr) bs₁ (encListB encNum cs).reverse noCtr E) at p
  rw [encListB_letters] at p
  exact RunsTo.trans p
    (write_run .letr bs₁ noCtr E cs.length _ _ (splitToks_letters cs))

theorem recs_eq (xs : List (Nat ⊕ Nat)) (cs : List Nat) :
    Function.update (Function.update noRec .decl (stateStore xs ++ noRec .decl)) .letr
        (letterStore cs ++ Function.update noRec .decl (stateStore xs ++ noRec .decl) .letr)
      = recs xs cs := by
  funext d
  cases d <;> simp [recs, noRec, Function.update]

theorem specHead_some {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    (h : specHead bs = some ((xs, cs), rest)) :
    ∃ bs₁, decListB specState bs = some (xs, bs₁) ∧
      decListB specNum bs₁ = some (cs, rest) := by
  unfold specHead prodSpec at h
  cases h₁ : decListB specState bs with
  | none => rw [h₁] at h; cases h
  | some p =>
    obtain ⟨xs', bs₁⟩ := p
    rw [h₁] at h
    cases h₂ : decListB specNum bs₁ with
    | none => simp only [h₂] at h; cases h
    | some p' =>
      obtain ⟨cs', rest'⟩ := p'
      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨bs₁, rfl, h₂⟩

theorem pack_run {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    (h : specHead bs = some ((xs, cs), rest)) :
    RunsTo packProgram (packCost xs cs) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) rest [] noCtr (recs xs cs)) := by
  obtain ⟨bs₁, h₁, h₂⟩ := specHead_some h
  have r := RunsTo.trans (states_phase h₁ noRec) (letters_phase h₂ _)
  rw [recs_eq] at r
  exact r

/-! ## On canonical tokens -/

theorem decNat_encNat (n : Nat) (ts : List Tok) : decNat (encNat n ++ ts) = some (n, ts) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hu : encNat (n + 1) = Tok.u :: encNat n := by simp [encNat, List.replicate_succ]
    rw [hu, List.cons_append, decNat, ih]
    rfl

theorem decState_encState (x : Nat ⊕ Nat) (ts : List Tok) :
    decState (encState x ++ ts) = some (x, ts) := by
  cases x with
  | inl i => rw [encState, List.cons_append, decState, decNat_encNat]; rfl
  | inr j => rw [encState, List.cons_append, decState, decNat_encNat]; rfl

theorem decListWith_encListWith {α : Type} (d : List Tok → Option (α × List Tok))
    (e : α → List Tok) (hd : ∀ a ts, d (e a ++ ts) = some (a, ts)) (xs : List α)
    (ts : List Tok) : decListWith d (encListWith e xs ++ ts) = some (xs, ts) := by
  unfold decListWith encListWith
  rw [List.append_assoc, decNat_encNat]
  show decCount d xs.length (xs.flatMap e ++ ts) = some (xs, ts)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, decCount, hd]
    simp only [ih]

theorem specHead_tokens (xs : List (Nat ⊕ Nat)) (cs : List Nat) (ts : List Tok) :
    specHead (tokensBits (encListWith encState xs ++ (encListWith encNat cs ++ ts)))
      = some ((xs, cs), tokensBits ts) := by
  unfold specHead prodSpec
  rw [agree_list agree_state, decListWith_encListWith _ _ decState_encState]
  simp only [Option.map_some]
  rw [agree_list agree_num, decListWith_encListWith _ _ decNat_encNat]
  rfl

theorem pack_tokens (xs : List (Nat ⊕ Nat)) (cs : List Nat) (ts : List Tok) :
    RunsTo packProgram (packCost xs cs)
      (pcfg .start packEntry (tokensBits (encListWith encState xs ++ (encListWith encNat cs ++ ts)))
        [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) (tokensBits ts) [] noCtr (recs xs cs)) :=
  pack_run (specHead_tokens xs cs ts)

theorem pack_encQuery (q : Query) :
    RunsTo packProgram (packCost q.states q.letters)
      (pcfg .start packEntry (tokensBits (encQuery q)) [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) (tokensBits (tailToks q)) [] noCtr
        (recs q.states q.letters)) := by
  have he : encQuery q
      = encListWith encState q.states ++ (encListWith encNat q.letters ++ tailToks q) := by
    simp [encQuery, tailToks, List.append_assoc]
  rw [he]
  exact pack_tokens q.states q.letters (tailToks q)

theorem bitsToken_sound : ∀ (bs : List Bool) (ts : List Tok), bitsToken bs = some ts →
    bs = tokensBits ts := by
  intro bs
  induction bs using bitsToken.induct with
  | case1 => intro ts h; cases h; rfl
  | case2 bs ih | case3 bs ih | case4 bs ih | case5 bs ih =>
    intro ts h
    simp only [bitsToken, Option.map_eq_some_iff] at h
    obtain ⟨ts', h', rfl⟩ := h
    rw [ih ts' h']
    rfl
  | case6 b => intro ts h; simp [bitsToken] at h

theorem rawQuery_bits {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    bs = tokensBits (encQuery q) := by
  unfold rawQuery at h
  cases hb : bitsToken bs with
  | none => rw [hb] at h; cases h
  | some ts =>
    rw [hb] at h
    rw [bitsToken_sound bs ts hb, decQuery_sound ts q h]

theorem pack_rawQuery {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (packCost q.states q.letters) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) (tokensBits (tailToks q)) [] noCtr
        (recs q.states q.letters)) := by
  rw [rawQuery_bits h]
  exact pack_encQuery q

theorem pack_rawFrame {bs : List Bool} {trailer frame : List WSym}
    (h : rawFrame bs trailer = some frame) :
    ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧
      RunsTo packProgram (packCost q.states q.letters) (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start (.q (.lst .rules .l1)) (tokensBits (tailToks q)) [] noCtr
          (recs q.states q.letters)) ∧
      frame = recs q.states q.letters .decl ++ WSym.ssep :: (edgeStore q.automaton.edges
        ++ WSym.ssep :: ((encListWith encRule q.system.rules).map WSym.tok ++ WSym.ssep
          :: (recs q.states q.letters .letr ++ WSym.ssep :: (WSym.vmark
            :: (wordSyms q.stack ++ WSym.ssep :: WSym.zmark
              :: (stateStore [q.queryState] ++ WSym.ssep
                :: (stateStore q.automaton.final ++ WSym.ssep :: trailer))))))) := by
  obtain ⟨q, hq, hv, rfl⟩ := rawFrame_eq_some_iff.mp h
  exact ⟨q, hq, hv, pack_rawQuery hq, rfl⟩

/-! ## Bounds and rejection -/

theorem writeCost_le {α : Type} (e : α → List Tok) (xs : List α) :
    writeCost (encListWith e xs).length xs.length ≤ 2 * (encListWith e xs).length + 1 := by
  have := length_encListWith e xs
  unfold writeCost
  omega

theorem states_cost_le (xs : List (Nat ⊕ Nat)) :
    costListB costStateB xs + writeCost (encListWith encState xs).length xs.length
      ≤ 3 * (tokensBits (encListWith encState xs)).length + 1 := by
  have h1 := (fPStates_valid gHalt (fun _ => rfl)).cost_le xs
  change costListB costStateB xs ≤ 2 * (encListB encStateB xs).length at h1
  rw [encListB_states, length_tokensBits] at h1
  have h2 := writeCost_le encState xs
  rw [length_tokensBits]
  omega

theorem letters_cost_le (cs : List Nat) :
    costListB costNum cs + writeCost (encListWith encNat cs).length cs.length
      ≤ 3 * (tokensBits (encListWith encNat cs)).length + 1 := by
  have h1 := (fPLetters_valid gHalt (fun _ => rfl)).cost_le cs
  change costListB costNum cs ≤ 2 * (encListB encNum cs).length at h1
  rw [encListB_letters, length_tokensBits] at h1
  have h2 := writeCost_le encNat cs
  rw [length_tokensBits]
  omega

theorem packCost_le (xs : List (Nat ⊕ Nat)) (cs : List Nat) :
    packCost xs cs
      ≤ 3 * (tokensBits (encListWith encState xs ++ encListWith encNat cs)).length + 2 := by
  have h1 := states_cost_le xs
  have h2 := letters_cost_le cs
  rw [tokensBits_append, List.length_append]
  unfold packCost
  omega

theorem pack_reject {bs : List Bool} (h : specHead bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 3 * bs.length + 3 ∧
        RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
          (phlt .reject bs' o' cs' E') := by
  cases h₁ : decListB specState bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hr⟩ :=
      (fPStates_valid gStay (fun _ => rfl)).rej bs [] noCtr h₁ (fun _ _ => rfl)
    exact ⟨j, bs', o', cs', noRec, by omega, runs_halted embeds_gStay gStay_off noRec hr rfl⟩
  | some p =>
    obtain ⟨xs, bs₁⟩ := p
    have h₂ : decListB specNum bs₁ = none := by
      unfold specHead prodSpec at h
      rw [h₁] at h
      cases h₂ : decListB specNum bs₁ with
      | none => rfl
      | some p' => simp [h₂] at h
    have hs := (fPStates_valid gHalt (fun _ => rfl)).sound xs bs bs₁ h₁
    change bs = encListB encStateB xs ++ bs₁ at hs
    rw [encListB_states] at hs
    obtain ⟨j, bs', o', cs', hj, hr⟩ :=
      (fPLetters_valid gStay (fun _ => rfl)).rej bs₁ [] noCtr h₂ (fun _ _ => rfl)
    have p2 := runs_halted embeds_gStay gStay_off
      (Function.update noRec .decl (stateStore xs ++ noRec .decl)) hr rfl
    have hc := states_cost_le xs
    refine ⟨_, bs', o', cs', _, ?_, RunsTo.trans (states_phase h₁ noRec) p2⟩
    rw [hs, List.length_append]
    omega

theorem packer_initList (bs : List Bool) :
    Turing.initList packer bs = pcfg .start packEntry bs [] noCtr noRec := by
  show TM2.Cfg.mk (some packEntry) St.start ((Turing.initList packer bs).stk) = _
  refine congrArg (TM2.Cfg.mk (some packEntry) St.start) ?_
  funext k
  rcases k with (k | d)
  · cases k with
    | inp => rfl
    | out =>
      simp [Turing.initList, packer, extStk]
      rfl
    | ctr d =>
      simp [Turing.initList, packer, extStk]
      rfl
  · simp [Turing.initList, packer, extStk, noRec]

/-! ## The rule region -/

theorem step_tok (d : Dst) (self cont : PLbl) (hM : packProgram self = tokStmt d self cont)
    (t : Tok) (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start self bs ((tokenBits t).reverse ++ o) cs E)
      = some (pcfg .start self bs o cs (Function.update E d (WSym.tok t :: E d))) := by
  cases t <;>
  · show some (TM2.stepAux (packProgram self) _ _) = _
    rw [hM]
    simp [tokStmt, popEcho, pushRec, TM2.stepAux, tokenBits, extStk_update_inl,
      extStk_update_inr, extStk_inl, extStk_inr, stks, upd_out, pcfg, extCfg, cfg]

theorem step_tok_nil (d : Dst) (self cont : PLbl) (hM : packProgram self = tokStmt d self cont)
    (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start self bs [] cs E) = some (pcfg .start cont bs [] cs E) := by
  show some (TM2.stepAux (packProgram self) _ _) = _
  rw [hM]
  simp [tokStmt, popEcho, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out, pcfg,
    extCfg, cfg]

theorem tok_loop (d : Dst) (self cont : PLbl) (hM : packProgram self = tokStmt d self cont)
    (bs : List Bool) (cs : Ctr → List Unit) :
    ∀ (ts : List Tok) (o : List Bool) (E : Dst → List WSym),
      RunsTo packProgram ts.length (pcfg .start self bs ((tokensBits ts).reverse ++ o) cs E)
        (pcfg .start self bs o cs (Function.update E d (ts.map WSym.tok ++ E d))) := by
  intro ts
  induction ts with
  | nil =>
    intro o E
    simp only [tokensBits, List.flatMap_nil, List.reverse_nil, List.nil_append, List.map_nil]
    rw [Function.update_eq_self]
    exact RunsTo.refl _ _
  | cons t ts ih =>
    intro o E
    have hb : (tokensBits (t :: ts)).reverse ++ o
        = (tokensBits ts).reverse ++ ((tokenBits t).reverse ++ o) := by
      rw [tokensBits_cons, List.reverse_append, List.append_assoc]
    rw [hb]
    have h2 := RunsTo.one (step_tok d self cont hM t bs o cs
      (Function.update E d (ts.map WSym.tok ++ E d)))
    rw [Function.update_idem, Function.update_self, ← List.cons_append,
      ← List.map_cons] at h2
    exact RunsTo.trans (ih _ E) h2

/-- **The plain token writer**: a token string's echo, back on `d` in order. -/
theorem tok_run (d : Dst) (self cont : PLbl) (hM : packProgram self = tokStmt d self cont)
    (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) (ts : List Tok) :
    RunsTo packProgram (ts.length + 1) (pcfg .start self bs (tokensBits ts).reverse cs E)
      (pcfg .start cont bs [] cs (Function.update E d (ts.map WSym.tok ++ E d))) := by
  have h1 := tok_loop d self cont hM bs cs ts [] E
  rw [List.append_nil] at h1
  exact RunsTo.trans h1 (RunsTo.one (step_tok_nil d self cont hM bs cs _))

theorem encListWith_map {α β : Type} (e : β → List Tok) (f : α → β) (xs : List α) :
    encListWith e (xs.map f) = encListWith (fun a => e (f a)) xs := by
  simp [encListWith, List.flatMap_map]

theorem fPTarget_enc (t : TargetTuple) : fPTarget.enc t = tokensBits (encTarget (toTarget t)) := by
  show encNum t.1 ++ encListB encNum t.2 = _
  rw [encListB_letters]
  simp [encTarget, toTarget, tokensBits_append, encNum, ListStage.numBits]

theorem fPRule_enc (r : RuleTuple) : fPRule.enc r = tokensBits (encRule (toRule r)) := by
  show encNum r.1 ++ (encNum r.2.1 ++ encListB fPTarget.enc r.2.2) = _
  rw [encListB_tokens _ _ fPTarget_enc]
  simp [encRule, toRule, tokensBits_append, encNum, ListStage.numBits, encListWith_map]

theorem fPRules_enc (rs : List RuleTuple) :
    fPRules.enc rs = tokensBits (encListWith encRule (rs.map toRule)) := by
  show encListB fPRule.enc rs = _
  rw [encListB_tokens _ _ fPRule_enc, encListWith_map]

/-- **The rule region, from the rule list's entry.** -/
theorem rules_phase {bs rest : List Bool} {rs : List RuleTuple}
    (h : specRules bs = some (rs, rest)) (E : Dst → List WSym) :
    RunsTo packProgram (ruleCost rs) (pcfg .start (.q (.lst .rules .l1)) bs [] noCtr E)
      (pcfg .start (.q (.lst .edges .l1)) rest [] noCtr
        (Function.update E .rule (ruleRegion (rs.map toRule) ++ E .rule))) := by
  have r := (fPRules_valid gHalt (fun _ => rfl)).run rs bs rest [] noCtr h (fun _ _ => rfl)
  have p := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at p
  change RunsTo packProgram (fPRules.cost rs)
    (pcfg .start (.q (.lst .rules .l1)) bs [] noCtr E)
    (pcfg .start .tk rest (fPRules.enc rs).reverse noCtr E) at p
  rw [fPRules_enc] at p
  exact RunsTo.trans p (tok_run .rule .tk _ rfl rest noCtr E _)

/-- Malformed, odd or truncated rule lists reject inside the list. -/
theorem rules_reject {bs : List Bool} (h : specRules bs = none) (E : Dst → List WSym) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit),
      j ≤ 2 * bs.length + 2 ∧
        RunsTo packProgram j (pcfg .start (.q (.lst .rules .l1)) bs [] noCtr E)
          (phlt .reject bs' o' cs' E) := by
  obtain ⟨j, bs', o', cs', hj, hr⟩ :=
    (fPRules_valid gStay (fun _ => rfl)).rej bs [] noCtr h (fun _ _ => rfl)
  exact ⟨j, bs', o', cs', hj, runs_halted embeds_gStay gStay_off E hr rfl⟩

theorem ruleCost_le (rs : List RuleTuple) :
    ruleCost rs ≤ 3 * (tokensBits (encListWith encRule (rs.map toRule))).length + 1 := by
  have h1 := (fPRules_valid gHalt (fun _ => rfl)).cost_le rs
  rw [fPRules_enc, length_tokensBits] at h1
  unfold ruleCost
  rw [length_tokensBits]
  omega

theorem recs3_eq (xs : List (Nat ⊕ Nat)) (cs : List Nat) (rules : List (Rule Nat Nat)) :
    Function.update (recs xs cs) .rule (ruleRegion rules ++ recs xs cs .rule)
      = recs3 xs cs rules := by
  funext d
  cases d <;> simp [recs, recs3, Function.update]

theorem specHead3_some {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} (h : specHead3 bs = some (((xs, cs), rs), rest)) :
    ∃ bs₁, specHead bs = some ((xs, cs), bs₁) ∧ specRules bs₁ = some (rs, rest) := by
  unfold specHead3 prodSpec at h
  cases h₁ : specHead bs with
  | none => rw [h₁] at h; cases h
  | some p =>
    obtain ⟨xc, bs₁⟩ := p
    rw [h₁] at h
    cases h₂ : specRules bs₁ with
    | none => simp only [h₂] at h; cases h
    | some p' =>
      obtain ⟨rs', rest'⟩ := p'
      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨bs₁, rfl, h₂⟩

/-- **Declarations, letters and rules, from raw bits**: one exact run to the edge list's entry,
the declarations and letters preserved, the rule region written, the edges' bits unread. -/
theorem pack3_run {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} (h : specHead3 bs = some (((xs, cs), rs), rest)) :
    RunsTo packProgram (packCost xs cs + ruleCost rs) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .edges .l1)) rest [] noCtr (recs3 xs cs (rs.map toRule))) := by
  obtain ⟨bs₁, h₁, h₂⟩ := specHead3_some h
  have r := RunsTo.trans (pack_run h₁) (rules_phase h₂ _)
  rw [recs3_eq] at r
  exact r

theorem decListWith_encListWith_map {α β : Type} (d : List Tok → Option (β × List Tok))
    (e : α → List Tok) (f : α → β) (hd : ∀ a ts, d (e a ++ ts) = some (f a, ts))
    (xs : List α) (ts : List Tok) :
    decListWith d (encListWith e xs ++ ts) = some (xs.map f, ts) := by
  unfold decListWith encListWith
  rw [List.append_assoc, decNat_encNat]
  show decCount d xs.length (xs.flatMap e ++ ts) = some (xs.map f, ts)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, decCount, hd]
    simp only [ih, List.map_cons]

theorem decTargetD_encTarget (t : Target Nat Nat) (ts : List Tok) :
    decTargetD (encTarget t ++ ts) = some ((t.location, t.push), ts) := by
  unfold decTargetD prodD encTarget
  rw [List.append_assoc, decNat_encNat]
  simp only
  rw [decListWith_encListWith_map _ _ id decNat_encNat, List.map_id]

theorem decRuleD_encRule (r : Rule Nat Nat) (ts : List Tok) :
    decRuleD (encRule r ++ ts) = some (ruleTuple r, ts) := by
  unfold decRuleD prodD encRule
  rw [List.append_assoc, List.append_assoc, decNat_encNat]
  simp only
  rw [decNat_encNat]
  simp only
  rw [decListWith_encListWith_map _ _ _ decTargetD_encTarget]
  rfl

theorem specRules_tokens (rules : List (Rule Nat Nat)) (ts : List Tok) :
    specRules (tokensBits (encListWith encRule rules ++ ts))
      = some (rules.map ruleTuple, tokensBits ts) := by
  have h := agree_list agree_rule (encListWith encRule rules ++ ts)
  change specRules _ = _ at h
  rw [h, decListWith_encListWith_map _ _ _ decRuleD_encRule]
  rfl

theorem toRule_ruleTuple (rules : List (Rule Nat Nat)) :
    (rules.map ruleTuple).map toRule = rules := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id rules]
  apply List.map_congr_left
  intro r _
  obtain ⟨src, pop, tgts⟩ := r
  simp only [Function.comp, ruleTuple, toRule, List.map_map, id]
  congr 1
  conv_rhs => rw [← List.map_id tgts]
  apply List.map_congr_left
  intro t _
  rfl

theorem specHead3_tokens (xs : List (Nat ⊕ Nat)) (cs : List Nat) (rules : List (Rule Nat Nat))
    (ts : List Tok) :
    specHead3 (tokensBits (encListWith encState xs ++ (encListWith encNat cs ++
        (encListWith encRule rules ++ ts))))
      = some (((xs, cs), rules.map ruleTuple), tokensBits ts) := by
  unfold specHead3 prodSpec
  rw [specHead_tokens]
  simp only
  rw [specRules_tokens]

theorem encQuery_split3 (q : Query) :
    encQuery q = encListWith encState q.states ++ (encListWith encNat q.letters ++
      (encListWith encRule q.rules ++ edgeTailToks q)) := by
  simp [encQuery, edgeTailToks, List.append_assoc]

theorem pack3_encQuery (q : Query) :
    RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple))
      (pcfg .start packEntry (tokensBits (encQuery q)) [] noCtr noRec)
      (pcfg .start (.q (.lst .edges .l1)) (tokensBits (edgeTailToks q)) [] noCtr
        (recs3 q.states q.letters q.rules)) := by
  have r := pack3_run (specHead3_tokens q.states q.letters q.rules (edgeTailToks q))
  rw [toRule_ruleTuple, ← encQuery_split3] at r
  exact r

theorem pack3_rawQuery {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple))
      (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .edges .l1)) (tokensBits (edgeTailToks q)) [] noCtr
        (recs3 q.states q.letters q.rules)) := by
  rw [rawQuery_bits h]
  exact pack3_encQuery q

theorem pack3_rawFrame {bs : List Bool} {trailer frame : List WSym}
    (h : rawFrame bs trailer = some frame) :
    ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧
      RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple))
        (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start (.q (.lst .edges .l1)) (tokensBits (edgeTailToks q)) [] noCtr
          (recs3 q.states q.letters q.rules)) ∧
      frame = recs3 q.states q.letters q.rules .decl ++ WSym.ssep :: (edgeStore q.automaton.edges
        ++ WSym.ssep :: (recs3 q.states q.letters q.rules .rule ++ WSym.ssep
          :: (recs3 q.states q.letters q.rules .letr ++ WSym.ssep :: (WSym.vmark
            :: (wordSyms q.stack ++ WSym.ssep :: WSym.zmark
              :: (stateStore [q.queryState] ++ WSym.ssep
                :: (stateStore q.automaton.final ++ WSym.ssep :: trailer))))))) := by
  obtain ⟨q, hq, hv, rfl⟩ := rawFrame_eq_some_iff.mp h
  exact ⟨q, hq, hv, pack3_rawQuery hq, rfl⟩

/-- **Malformed declarations, letters or rules reject.** -/
theorem pack3_reject {bs : List Bool} (h : specHead3 bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 3 * bs.length + 4 ∧
        RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
          (phlt .reject bs' o' cs' E') := by
  cases h₁ : specHead bs with
  | none =>
    obtain ⟨j, bs', o', cs', E', hj, hr⟩ := pack_reject h₁
    exact ⟨j, bs', o', cs', E', by omega, hr⟩
  | some p =>
    obtain ⟨⟨xs, cs⟩, bs₁⟩ := p
    have h₂ : specRules bs₁ = none := by
      unfold specHead3 prodSpec at h
      rw [h₁] at h
      cases h₂ : specRules bs₁ with
      | none => rfl
      | some p' => simp [h₂] at h
    obtain ⟨b₁, hs, hl⟩ := specHead_some h₁
    have e1 := (fPStates_valid gHalt (fun _ => rfl)).sound xs bs b₁ hs
    have e2 := (fPLetters_valid gHalt (fun _ => rfl)).sound cs b₁ bs₁ hl
    change bs = encListB encStateB xs ++ b₁ at e1
    change b₁ = encListB encNum cs ++ bs₁ at e2
    rw [encListB_states] at e1
    rw [encListB_letters] at e2
    obtain ⟨j, bs', o', cs', hj, hr⟩ := rules_reject h₂ (recs xs cs)
    have hc := packCost_le xs cs
    refine ⟨_, bs', o', cs', _, ?_, RunsTo.trans (pack_run (bs := bs) (rest := bs₁) ?_) hr⟩
    · rw [e1, e2, List.length_append, List.length_append]
      rw [tokensBits_append, List.length_append] at hc
      omega
    · exact h₁

/-! ## The edge list

The edge list's count, its loop, and its exit are re-routed, so it is not one `listF` field:
the loop below is proved by induction, and each edge's own run is #7500's. -/

abbrev Δw : Dst → Type := fun _ => WSym

theorem upd_ctr (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) (d : Ctr)
    (v : List Unit) :
    Function.update (stks bs o cs) (Stk.ctr d) v = stks bs o (Function.update cs d v) := by
  funext k
  cases k with
  | inp => rw [Function.update_of_ne (by simp)]; rfl
  | out => rw [Function.update_of_ne (by simp)]; rfl
  | ctr d' =>
    by_cases h : d' = d
    · subst h
      rw [Function.update_self]
      show v = Function.update cs d' v d'
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show cs d' = Function.update cs d v d'
      rw [Function.update_of_ne h]

theorem upd_inp (bs bs' : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    Function.update (stks bs o cs) Stk.inp bs' = stks bs' o cs := by
  funext k
  cases k with
  | inp => rw [Function.update_self]; rfl
  | out => rw [Function.update_of_ne (by simp)]; rfl
  | ctr d => rw [Function.update_of_ne (by simp)]; rfl

section Kernels

variable {L next again cont el : PLbl} {d : Ctr}

theorem step_pf_cons (h : packProgram L = extStmt Δw (pairFirst next)) (s : St) (b : Bool)
    (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg s L (b :: bs) o cs E)
      = some (pcfg (.got b) next bs (b :: o) cs E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  simp [pairFirst, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out,
    upd_inp, pcfg, extCfg, cfg]

theorem step_pf_nil (h : packProgram L = extStmt Δw (pairFirst next)) (s : St)
    (o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg s L [] o cs E) = some (phlt .reject [] o cs E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  simp [pairFirst, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_inp,
    phlt, extCfg, hlt, cfg]

theorem step_nsc_ff (h : packProgram L = extStmt Δw (numSecondCtr d again cont))
    (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg (.got false) L (false :: bs) o cs E)
      = some (pcfg .start again bs (false :: o) (Function.update cs d (() :: cs d)) E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  simp [numSecondCtr, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out,
    upd_inp, upd_ctr, pcfg, extCfg, cfg]

theorem step_nsc_ft (h : packProgram L = extStmt Δw (numSecondCtr d again cont))
    (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg (.got false) L (true :: bs) o cs E)
      = some (pcfg .start cont bs (true :: o) cs E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  simp [numSecondCtr, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out,
    upd_inp, pcfg, extCfg, cfg]

theorem step_nsc_true (h : packProgram L = extStmt Δw (numSecondCtr d again cont)) (b : Bool)
    (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg (.got true) L (b :: bs) o cs E)
      = some (phlt .reject bs o cs E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  cases b <;> simp [numSecondCtr, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks,
    upd_inp, phlt, extCfg, hlt, cfg]

theorem step_nsc_nil (h : packProgram L = extStmt Δw (numSecondCtr d again cont)) (b : Bool)
    (o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg (.got b) L [] o cs E) = some (phlt .reject [] o cs E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  cases b <;> simp [numSecondCtr, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks,
    upd_inp, phlt, extCfg, hlt, cfg]

theorem step_loop_cons (h : packProgram L = extStmt Δw (loopCtr d el cont)) (t : List Unit)
    (bs o : List Bool) (cs : Ctr → List Unit) (hc : cs d = () :: t) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start L bs o cs E)
      = some (pcfg .start el bs o (Function.update cs d t) E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  simp [loopCtr, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_ctr, hc,
    pcfg, extCfg, cfg]

theorem step_loop_nil (h : packProgram L = extStmt Δw (loopCtr d el cont))
    (bs o : List Bool) (cs : Ctr → List Unit) (hc : cs d = []) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start L bs o cs E) = some (pcfg .start cont bs o cs E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  have hu : Function.update cs d [] = cs := by rw [← hc, Function.update_eq_self]
  simp [loopCtr, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_ctr, hc, hu,
    pcfg, extCfg, cfg]

end Kernels

def eL1 : PLbl := .q (.lst .edges .l1)
def eL2 : PLbl := .q (.lst .edges .l2)
def eLoop : PLbl := .q (.lst .edges .loop)
def fL1 : PLbl := .q (.lst .final .l1)

theorem h_eL1 : packProgram eL1 = extStmt Δw (pairFirst eL2) := rfl
theorem h_eL2 : packProgram eL2 = extStmt Δw (numSecondCtr .c0 eL1 .ez) := rfl
theorem h_eLoop : packProgram eLoop = extStmt Δw (loopCtr .c0 (.q (.tag .es .p1)) .ef) := rfl

theorem encNum_succ (n : Nat) : encNum (n + 1) = false :: false :: encNum n := by
  simp [encNum, ListStage.numBits, encNat, List.replicate_succ, tokensBits, tokenBits]

/-- **The edge list's count**, read by #7500's kernels on `c0`, exiting to the echo drop. -/
theorem prefix_run (bs : List Bool) (E : Dst → List WSym) :
    ∀ (n : Nat) (o : List Bool) (cs : Ctr → List Unit),
      RunsTo packProgram (2 * n + 2) (pcfg .start eL1 (encNum n ++ bs) o cs E)
        (pcfg .start .ez bs ((encNum n).reverse ++ o)
          (Function.update cs .c0 (List.replicate n () ++ cs .c0)) E) := by
  intro n
  induction n with
  | zero =>
    intro o cs
    have h1 := step_pf_cons h_eL1 .start false (true :: bs) o cs E
    have h2 := step_nsc_ft h_eL2 bs (false :: o) cs E
    have hu : Function.update cs .c0 (List.replicate 0 () ++ cs .c0) = cs := by
      simp [Function.update_eq_self]
    rw [hu, show encNum 0 ++ bs = false :: true :: bs from rfl]
    exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)) rfl
  | succ n ih =>
    intro o cs
    have h1 := step_pf_cons h_eL1 .start false (false :: (encNum n ++ bs)) o cs E
    have h2 := step_nsc_ff h_eL2 (encNum n ++ bs) (false :: o) cs E
    have h3 := ih (false :: false :: o) (Function.update cs .c0 (() :: cs .c0))
    rw [Function.update_idem, Function.update_self] at h3
    have he : (encNum n).reverse ++ false :: false :: o = (encNum (n + 1)).reverse ++ o := by
      simp [encNum_succ]
    have hr : List.replicate n () ++ () :: cs .c0 = List.replicate (n + 1) () ++ cs .c0 := by
      simp [List.replicate_succ']
    rw [he, hr] at h3
    rw [encNum_succ, List.cons_append, List.cons_append]
    exact RunsTo.cast (RunsTo.trans (RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)) h3)
      (by omega)

/-- A count that does not parse — odd, truncated, or a leading `1` — rejects at once. -/
theorem prefix_reject (E : Dst → List WSym) :
    ∀ (bs o : List Bool) (cs : Ctr → List Unit), Stage.decNatBits bs = none →
      ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit),
        j ≤ bs.length + 1 ∧
          RunsTo packProgram j (pcfg .start eL1 bs o cs E) (phlt .reject bs' o' cs' E) := by
  intro bs
  induction bs using Stage.decNatBits.induct with
  | case1 bs ih =>
    intro o cs h
    simp only [Stage.decNatBits, Option.map_eq_none_iff] at h
    obtain ⟨j, bs', o', cs', hj, hr⟩ := ih (false :: false :: o)
      (Function.update cs .c0 (() :: cs .c0)) h
    have h1 := step_pf_cons h_eL1 .start false (false :: bs) o cs E
    have h2 := step_nsc_ff h_eL2 bs (false :: o) cs E
    refine ⟨2 + j, bs', o', cs', by simp; omega, ?_⟩
    exact RunsTo.trans (RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)) hr
  | case2 bs => intro o cs h; simp [Stage.decNatBits] at h
  | case3 b bs =>
    intro o cs _
    have h1 := step_pf_cons h_eL1 .start true (b :: bs) o cs E
    have h2 := step_nsc_true h_eL2 b bs (true :: o) cs E
    exact ⟨2, bs, true :: o, cs, by simp, RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)⟩
  | case4 =>
    intro o cs _
    exact ⟨1, [], o, cs, by simp, RunsTo.one (step_pf_nil h_eL1 .start o cs E)⟩
  | case5 b =>
    intro o cs _
    have h1 := step_pf_cons h_eL1 .start b [] o cs E
    have h2 := step_nsc_nil h_eL2 b (b :: o) cs E
    exact ⟨2, [], b :: o, cs, by simp, RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)⟩

theorem step_drop_cons (b : Bool) (bs o : List Bool) (cs : Ctr → List Unit)
    (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start .ez bs (b :: o) cs E)
      = some (pcfg .start .ez bs o cs E) := by
  show some (TM2.stepAux (dropStmt _ _) _ _) = _
  simp [dropStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out, pcfg, extCfg, cfg]

theorem step_drop_nil (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start .ez bs [] cs E) = some (pcfg .start eLoop bs [] cs E) := by
  show some (TM2.stepAux (dropStmt _ _) _ _) = _
  simp [dropStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out, pcfg, extCfg, cfg,
    eLoop]

/-- **The count's echo, dropped**: `edgeStore` carries no count. -/
theorem drop_run (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    ∀ o : List Bool, RunsTo packProgram (o.length + 1) (pcfg .start .ez bs o cs E)
      (pcfg .start eLoop bs [] cs E) := by
  intro o
  induction o with
  | nil => exact RunsTo.one (step_drop_nil bs cs E)
  | cons b o ih =>
    exact RunsTo.cast (RunsTo.trans (RunsTo.one (step_drop_cons b bs o cs E)) ih) (by simp; omega)

/-! ### Record transfer -/

theorem plain_tok (t : Tok) : Plain (.tok t) := ⟨t, Or.inl rfl⟩

theorem plain_sep : Plain .sep := ⟨.u, Or.inr rfl⟩

theorem stSym_symSt {x : WSym} (h : Plain x) : stSym (symSt (some x)) = x := by
  obtain ⟨t, rfl | rfl⟩ := h
  · cases t <;> rfl
  · rfl

theorem symSt_ne {x : WSym} (h : Plain x) : (symSt (some x) == St.reject) = false := by
  obtain ⟨t, rfl | rfl⟩ := h
  · cases t <;> rfl
  · rfl

theorem step_xfer (src dst : Dst) (self : PLbl) (fin : TM2.Stmt palph PLbl St)
    (hM : packProgram self = xferStmt src dst self fin) (hsd : src ≠ dst) (x : WSym)
    (hx : Plain x) (xs : List WSym) (bs o : List Bool) (cs : Ctr → List Unit)
    (E : Dst → List WSym) (hE : E src = x :: xs) :
    TM2.step packProgram (pcfg .start self bs o cs E)
      = some (pcfg .start self bs o cs
          (Function.update (Function.update E src xs) dst (x :: E dst))) := by
  show some (TM2.stepAux (packProgram self) _ _) = _
  rw [hM]
  show some (TM2.stepAux (xferStmt src dst self fin) .start (extStk (stks bs o cs) E)) = _
  simp only [xferStmt, TM2.stepAux, extStk_inr, hE, List.head?_cons, List.tail_cons,
    extStk_update_inr, symSt_ne hx, Bool.cond_false, stSym_symSt hx]
  rw [Function.update_of_ne hsd.symm]
  rfl

theorem update_two (E : Dst → List WSym) (src dst : Dst) (hsd : src ≠ dst)
    (xs ys : List WSym) (x : WSym) (D : List WSym) :
    Function.update (Function.update (Function.update (Function.update E src xs) dst (x :: D))
        src []) dst ys
      = Function.update (Function.update E src []) dst ys := by
  funext k
  by_cases h1 : k = dst
  · subst h1; simp
  · by_cases h2 : k = src
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- **The transfer**: a plain record stack moved onto another, reversed. -/
theorem xfer_run (src dst : Dst) (self : PLbl) (fin : TM2.Stmt palph PLbl St)
    (hM : packProgram self = xferStmt src dst self fin) (hsd : src ≠ dst) (bs o : List Bool)
    (cs : Ctr → List Unit) :
    ∀ (xs : List WSym) (E : Dst → List WSym), (∀ x ∈ xs, Plain x) → E src = xs →
      RunsTo packProgram xs.length (pcfg .start self bs o cs E)
        (pcfg .start self bs o cs
          (Function.update (Function.update E src []) dst (xs.reverse ++ E dst))) := by
  intro xs
  induction xs with
  | nil =>
    intro E _ hE
    simp only [List.reverse_nil, List.nil_append, List.length_nil]
    rw [← hE, Function.update_eq_self, Function.update_eq_self]
    exact RunsTo.refl _ _
  | cons x xs ih =>
    intro E hp hE
    have h1 := step_xfer src dst self fin hM hsd x (hp x (by simp)) xs bs o cs E hE
    have hE1 : (Function.update (Function.update E src xs) dst (x :: E dst)) src = xs := by
      rw [Function.update_of_ne hsd, Function.update_self]
    have h2 := ih _ (fun y hy => hp y (by simp [hy])) hE1
    rw [Function.update_self, update_two E src dst hsd] at h2
    have he : xs.reverse ++ x :: E dst = (x :: xs).reverse ++ E dst := by simp
    rw [he] at h2
    exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) h2) (by simp; omega)

theorem step_xfer_end (src dst : Dst) (self : PLbl) (fin : TM2.Stmt palph PLbl St)
    (hM : packProgram self = xferStmt src dst self fin) (bs o : List Bool)
    (cs : Ctr → List Unit) (E : Dst → List WSym) (hE : E src = []) :
    TM2.step packProgram (pcfg .start self bs o cs E)
      = some (TM2.stepAux fin .reject (extStk (stks bs o cs) E)) := by
  show some (TM2.stepAux (packProgram self) _ _) = _
  rw [hM]
  show some (TM2.stepAux (xferStmt src dst self fin) .start (extStk (stks bs o cs) E)) = _
  simp only [xferStmt, TM2.stepAux, extStk_inr, hE, List.head?_nil, List.tail_nil,
    extStk_update_inr]
  rw [← hE, Function.update_eq_self]
  rfl

theorem tokens_plain (ts : List Tok) : ∀ x ∈ ts.map WSym.tok, Plain x := by
  intro x hx
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
  exact plain_tok t

theorem storeSyms_plain (rs : List (List Tok)) : ∀ x ∈ storeSyms rs, Plain x := by
  intro x hx
  simp only [storeSyms, List.mem_flatMap, recSyms, List.mem_append, List.mem_map,
    List.mem_singleton] at hx
  obtain ⟨_, _, ⟨t, _, rfl⟩ | rfl⟩ := hx
  · exact plain_tok t
  · exact plain_sep

/-! ### One whole edge -/

section EdgeField

variable (M : PLbl → TM2.Stmt alph PLbl St) (hM : ∀ l, M (.q l) = qStmt l)
include hM

theorem fPESrc_valid : Valid M fPESrc :=
  tagF_valid _ (unaryF_valid _ (PLbl.q (.num .en .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (unaryF_valid _ (PLbl.q (.num .en .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    (PLbl.q (.tag .es .p1)) (PLbl.q (.tag .es .p2)) rfl (by rw [hM]; rfl) (by rw [hM]; rfl)

theorem fPETgt_valid : Valid M fPETgt :=
  tagF_valid _ (unaryF_valid _ (PLbl.q (.num .etn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (unaryF_valid _ (PLbl.q (.num .etn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    (PLbl.q (.tag .ets .p1)) (PLbl.q (.tag .ets .p2)) rfl (by rw [hM]; rfl) (by rw [hM]; rfl)

theorem fPEdge_valid : Valid M fPEdge :=
  prodF_valid _ (fPESrc_valid M hM) _ (prodF_valid _
    (unaryF_valid _ (PLbl.q (.num .ew .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (listF_valid fPETgt (fPETgt_valid M hM) .c1 (PLbl.q (.lst .etargets .l1))
      (PLbl.q (.lst .etargets .l2)) (PLbl.q (.lst .etargets .loop)) .ew (by rw [hM]; rfl)
      (by rw [hM]; rfl) (by rw [hM]; rfl) rfl rfl) rfl) rfl

end EdgeField

theorem fPEdge_enc (e : EdgeTuple) : fPEdge.enc e = tokensBits (encEdge (toEdge e)) := by
  show encStateB e.1 ++ (encNum e.2.1 ++ encListB encStateB e.2.2) = _
  rw [encListB_states, encStateB_tokens]
  simp [encEdge, toEdge, tokensBits_append, encNum, ListStage.numBits]

theorem length_encEdge (e : Saturation.Edge (Nat ⊕ Nat) Nat) : 2 ≤ (encEdge e).length := by
  obtain ⟨src, _, _⟩ := e
  cases src <;> simp [encEdge, encState, encNat] <;> omega

/-- **One edge, from the loop back to the loop**: the dispatch, #7500's run of the edge, its
echo onto scratch, scratch onto the accumulator, and the separator. -/
theorem edge_step {bs bs' : List Bool} {e : EdgeTuple} (h : fPEdge.spec bs = some (e, bs'))
    (t : List Unit) (cs : Ctr → List Unit) (hc0 : cs .c0 = () :: t) (hc1 : cs .c1 = [])
    (E : Dst → List WSym) (hE : E .tmp = []) :
    RunsTo packProgram (edgeStepCost e) (pcfg .start eLoop bs [] cs E)
      (pcfg .start eLoop bs' [] (Function.update cs .c0 t)
        (Function.update E .acc ((recSyms (encEdge (toEdge e))).reverse ++ E .acc))) := by
  have s1 := RunsTo.one (step_loop_cons h_eLoop t bs [] cs hc0 E)
  have hc1' : Function.update cs .c0 t .c1 = [] := by
    rw [Function.update_of_ne (by decide)]; exact hc1
  have r := (fPEdge_valid gHalt (fun _ => rfl)).run e bs bs' [] (Function.update cs .c0 t) h
    (by
      intro d hd
      cases d <;> first | exact hc1' | simp [fPEdge, fPETgt, fPESrc, prodF, listF, tagF,
        unaryF, usesOr, usesAdd, usesNone] at hd)
  have s2 := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at s2
  change RunsTo packProgram (fPEdge.cost e)
    (pcfg .start (.q (.tag .es .p1)) bs [] (Function.update cs .c0 t) E)
    (pcfg .start .ew bs' (fPEdge.enc e).reverse (Function.update cs .c0 t) E) at s2
  rw [fPEdge_enc] at s2
  have s3 := tok_run .tmp .ew .ex rfl bs' (Function.update cs .c0 t) E (encEdge (toEdge e))
  rw [hE, List.append_nil] at s3
  have s4 := xfer_run .tmp .acc .ex _ rfl (by decide) bs' [] (Function.update cs .c0 t)
    ((encEdge (toEdge e)).map WSym.tok)
    (Function.update E .tmp ((encEdge (toEdge e)).map WSym.tok)) (tokens_plain _)
    (Function.update_self _ _ _)
  have hE0 : Function.update E .tmp [] = E := by rw [← hE, Function.update_eq_self]
  rw [Function.update_idem, hE0, Function.update_of_ne (by decide : Dst.acc ≠ Dst.tmp)] at s4
  have s5 := RunsTo.one (step_xfer_end .tmp .acc .ex _ rfl bs' [] (Function.update cs .c0 t)
    (Function.update E .acc (((encEdge (toEdge e)).map WSym.tok).reverse ++ E .acc))
    (by rw [Function.update_of_ne (by decide)]; exact hE))
  have hfin : TM2.stepAux
      (pushRec .acc .sep (.load (fun _ => .start) (.goto fun _ => .q (.lst .edges .loop))))
      St.reject (extStk (stks bs' [] (Function.update cs .c0 t))
        (Function.update E .acc (((encEdge (toEdge e)).map WSym.tok).reverse ++ E .acc)))
      = pcfg .start eLoop bs' [] (Function.update cs .c0 t)
        (Function.update E .acc ((recSyms (encEdge (toEdge e))).reverse ++ E .acc)) := by
    simp [pushRec, TM2.stepAux, extStk_update_inr, extStk_inr, pcfg, extCfg, cfg, eLoop,
      recSyms]
  rw [hfin] at s5
  exact RunsTo.cast (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans s1 s2) s3) s4) s5)
    (by simp [edgeStepCost]; omega)

/-- **The loop over the edges**: the accumulator gathers the records, reversed. -/
theorem loop_run :
    ∀ (n : Nat) (bs rest : List Bool) (es : List EdgeTuple) (cs : Ctr → List Unit)
      (E : Dst → List WSym), decCountB fPEdge.spec n bs = some (es, rest) →
      cs .c0 = List.replicate n () → cs .c1 = [] → E .tmp = [] →
      RunsTo packProgram (edgeLoopCost es) (pcfg .start eLoop bs [] cs E)
        (pcfg .start eLoop rest [] (Function.update cs .c0 [])
          (Function.update E .acc
            ((storeSyms ((es.map toEdge).map encEdge)).reverse ++ E .acc))) := by
  intro n
  induction n with
  | zero =>
    intro bs rest es cs E h hc0 _ _
    simp only [decCountB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.replicate_zero] at hc0
    rw [← hc0, Function.update_eq_self]
    simp only [List.map_nil, storeSyms, List.flatMap_nil, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
    exact RunsTo.refl _ _
  | succ n ih =>
    intro bs rest es cs E h hc0 hc1 hE
    simp only [decCountB] at h
    cases hD : fPEdge.spec bs with
    | none => rw [hD] at h; cases h
    | some p =>
      obtain ⟨e, bs₁⟩ := p
      rw [hD] at h
      cases hC : decCountB fPEdge.spec n bs₁ with
      | none => simp only [hC] at h; cases h
      | some p' =>
        obtain ⟨es', rest'⟩ := p'
        simp only [hC, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have s1 := edge_step hD (List.replicate n ()) cs (by rw [hc0]; rfl) hc1 E hE
        have s2 := ih bs₁ rest' es' (Function.update cs .c0 (List.replicate n ()))
          (Function.update E .acc ((recSyms (encEdge (toEdge e))).reverse ++ E .acc)) hC
          (Function.update_self _ _ _)
          (by rw [Function.update_of_ne (by decide)]; exact hc1)
          (by rw [Function.update_of_ne (by decide)]; exact hE)
        rw [Function.update_idem, Function.update_idem, Function.update_self] at s2
        have he : (storeSyms ((es'.map toEdge).map encEdge)).reverse
            ++ ((recSyms (encEdge (toEdge e))).reverse ++ E .acc)
            = (storeSyms (((e :: es').map toEdge).map encEdge)).reverse ++ E .acc := by
          simp [storeSyms, List.flatMap_cons, List.reverse_append, List.append_assoc]
        rw [he] at s2
        exact RunsTo.trans s1 s2

theorem edgeStore_map (es : List EdgeTuple) :
    storeSyms ((es.map toEdge).map encEdge) = edgeStore (es.map toEdge) := rfl

/-- **The edge region, from the rule tranche's exit**: one exact run to the final-state
field's entry, the edge records on their stack in input order — obligation lists exactly as
read, duplicates kept — every other record stack untouched, the unread bits retained. -/
theorem edges_phase {bs rest : List Bool} {es : List EdgeTuple}
    (h : specEdges bs = some (es, rest)) (E : Dst → List WSym) (hT : E .tmp = [])
    (hA : E .acc = []) :
    RunsTo packProgram (edgesCost es) (pcfg .start eL1 bs [] noCtr E)
      (pcfg .start fL1 rest [] noCtr
        (Function.update E .edge (edgeStore (es.map toEdge) ++ E .edge))) := by
  unfold specEdges decListB at h
  cases hn : Stage.decNatBits bs with
  | none => rw [hn] at h; cases h
  | some p =>
    obtain ⟨n, bs₁⟩ := p
    rw [hn] at h
    have hbs := specNum_sound bs n bs₁ hn
    have hlen := decCountB_length _ _ _ _ _ h
    subst hbs
    have s1 := prefix_run bs₁ E n [] noCtr
    rw [List.append_nil] at s1
    have s2 := drop_run bs₁ (Function.update noCtr .c0 (List.replicate n () ++ noCtr .c0)) E
      (encNum n).reverse
    have s3 := loop_run n bs₁ rest es
      (Function.update noCtr .c0 (List.replicate n () ++ noCtr .c0)) E h (by simp [noCtr])
      (by simp [noCtr]) hT
    rw [Function.update_idem, show Function.update noCtr Ctr.c0 [] = noCtr from
      Function.update_eq_self _ _, hA, List.append_nil] at s3
    have s4 := RunsTo.one (step_loop_nil h_eLoop rest [] noCtr rfl
      (Function.update E .acc (storeSyms ((es.map toEdge).map encEdge)).reverse))
    have s5 := xfer_run .acc .edge .ef _ rfl (by decide) rest [] noCtr
      (storeSyms ((es.map toEdge).map encEdge)).reverse
      (Function.update E .acc (storeSyms ((es.map toEdge).map encEdge)).reverse)
      (fun x hx => storeSyms_plain _ x (List.mem_reverse.mp hx)) (Function.update_self _ _ _)
    have hA0 : Function.update E .acc [] = E := by rw [← hA, Function.update_eq_self]
    rw [Function.update_idem, hA0, List.reverse_reverse,
      Function.update_of_ne (by decide : Dst.edge ≠ Dst.acc), edgeStore_map] at s5
    have s6 := RunsTo.one (step_xfer_end .acc .edge .ef _ rfl rest [] noCtr
      (Function.update E .edge (edgeStore (es.map toEdge) ++ E .edge))
      (by rw [Function.update_of_ne (by decide)]; exact hA))
    have hfin : TM2.stepAux (.load (fun _ => .start) (.goto fun _ => .q (.lst .final .l1)))
        St.reject (extStk (stks rest [] noCtr)
          (Function.update E .edge (edgeStore (es.map toEdge) ++ E .edge)))
        = pcfg .start fL1 rest [] noCtr
          (Function.update E .edge (edgeStore (es.map toEdge) ++ E .edge)) := rfl
    rw [hfin] at s6
    rw [List.length_reverse, length_encNum] at s2
    refine RunsTo.cast (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
      (RunsTo.trans s1 s2) s3) s4) s5) s6) ?_
    simp [edgesCost, hlen]
    omega

/-! ### Rejection and bounds -/

theorem edgeStepCost_le (e : EdgeTuple) : edgeStepCost e ≤ 4 * (fPEdge.enc e).length := by
  have h1 := (fPEdge_valid gHalt (fun _ => rfl)).cost_le e
  have h2 := length_encEdge (toEdge e)
  rw [fPEdge_enc, length_tokensBits] at h1 ⊢
  unfold edgeStepCost
  omega

theorem loop_reject :
    ∀ (n : Nat) (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym),
      decCountB fPEdge.spec n bs = none → cs .c0 = List.replicate n () → cs .c1 = [] →
      E .tmp = [] →
      ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
        j ≤ 4 * bs.length + 3 ∧
          RunsTo packProgram j (pcfg .start eLoop bs [] cs E) (phlt .reject bs' o' cs' E') := by
  intro n
  induction n with
  | zero => intro bs cs E h; simp [decCountB] at h
  | succ n ih =>
    intro bs cs E h hc0 hc1 hE
    have hc0' : cs .c0 = () :: List.replicate n () := by rw [hc0]; rfl
    have hc1' : Function.update cs .c0 (List.replicate n ()) .c1 = [] := by
      rw [Function.update_of_ne (by decide)]; exact hc1
    have huses : ∀ d, fPEdge.uses d = true →
        Function.update cs .c0 (List.replicate n ()) d = [] := by
      intro d hd
      cases d <;> first | exact hc1' | simp [fPEdge, fPETgt, fPESrc, prodF, listF, tagF,
        unaryF, usesOr, usesAdd, usesNone] at hd
    simp only [decCountB] at h
    cases hD : fPEdge.spec bs with
    | none =>
      obtain ⟨j, bs', o', cs', hj, hr⟩ :=
        (fPEdge_valid gStay (fun _ => rfl)).rej bs [] _ hD huses
      have s1 := RunsTo.one (step_loop_cons h_eLoop (List.replicate n ()) bs [] cs hc0' E)
      exact ⟨1 + j, bs', o', cs', E, by omega,
        RunsTo.trans s1 (runs_halted embeds_gStay gStay_off E hr rfl)⟩
    | some p =>
      obtain ⟨e, bs₁⟩ := p
      rw [hD] at h
      cases hC : decCountB fPEdge.spec n bs₁ with
      | some p' => simp [hC] at h
      | none =>
        have hs := (fPEdge_valid gHalt (fun _ => rfl)).sound e bs bs₁ hD
        have s1 := edge_step hD (List.replicate n ()) cs hc0' hc1 E hE
        obtain ⟨j, bs', o', cs', E', hj, hr⟩ := ih bs₁ _
          (Function.update E .acc ((recSyms (encEdge (toEdge e))).reverse ++ E .acc)) hC
          (Function.update_self _ _ _) hc1'
          (by rw [Function.update_of_ne (by decide)]; exact hE)
        have hc := edgeStepCost_le e
        refine ⟨_, bs', o', cs', E', ?_, RunsTo.trans s1 hr⟩
        rw [hs, List.length_append]
        omega

/-- **Malformed, odd or truncated edge lists reject**: a count that does not parse at once,
an edge that does not parse inside #7500's run of it. -/
theorem edges_reject {bs : List Bool} (h : specEdges bs = none) (E : Dst → List WSym)
    (hT : E .tmp = []) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 4 * bs.length + 4 ∧
        RunsTo packProgram j (pcfg .start eL1 bs [] noCtr E) (phlt .reject bs' o' cs' E') := by
  unfold specEdges decListB at h
  cases hn : Stage.decNatBits bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hr⟩ := prefix_reject E bs [] noCtr hn
    exact ⟨j, bs', o', cs', E, by omega, hr⟩
  | some p =>
    obtain ⟨n, bs₁⟩ := p
    rw [hn] at h
    have hbs := specNum_sound bs n bs₁ hn
    subst hbs
    have s1 := prefix_run bs₁ E n [] noCtr
    rw [List.append_nil] at s1
    have s2 := drop_run bs₁ (Function.update noCtr .c0 (List.replicate n () ++ noCtr .c0)) E
      (encNum n).reverse
    rw [List.length_reverse, length_encNum] at s2
    obtain ⟨j, bs', o', cs', E', hj, hr⟩ := loop_reject n bs₁
      (Function.update noCtr .c0 (List.replicate n () ++ noCtr .c0)) E h (by simp [noCtr])
      (by simp [noCtr]) hT
    refine ⟨_, bs', o', cs', E', ?_, RunsTo.trans (RunsTo.trans s1 s2) hr⟩
    rw [List.length_append, length_encNum]
    omega

theorem length_edgeStore_cons (e : Saturation.Edge (Nat ⊕ Nat) Nat)
    (es : List (Saturation.Edge (Nat ⊕ Nat) Nat)) :
    (edgeStore (e :: es)).length = (encEdge e).length + 1 + (edgeStore es).length := by
  simp [edgeStore, storeSyms, recSyms]
  omega

theorem edgeLoop_le : ∀ es : List EdgeTuple,
    edgeLoopCost es + (edgeStore (es.map toEdge)).length
      ≤ 8 * ((es.map toEdge).flatMap encEdge).length + 4 * es.length := by
  intro es
  induction es with
  | nil => simp [edgeLoopCost, edgeStore, storeSyms]
  | cons e es ih =>
    have h1 := (fPEdge_valid gHalt (fun _ => rfl)).cost_le e
    rw [fPEdge_enc, length_tokensBits] at h1
    simp only [edgeLoopCost, List.map_cons, length_edgeStore_cons, List.flatMap_cons,
      List.length_append, List.length_cons]
    unfold edgeStepCost
    omega

/-- **Linear**: at most four transitions per bit of the edge list. -/
theorem edgesCost_le (es : List EdgeTuple) :
    edgesCost es ≤ 4 * (tokensBits (encListWith encEdge (es.map toEdge))).length := by
  have h := edgeLoop_le es
  rw [length_tokensBits]
  simp only [encListWith, List.length_append, length_encNat, List.length_map]
  unfold edgesCost
  omega

/-! ### Composed, and against the grammar -/

theorem recs4_eq (xs : List (Nat ⊕ Nat)) (cs : List Nat) (rules : List (Rule Nat Nat))
    (edges : List (Saturation.Edge (Nat ⊕ Nat) Nat)) :
    Function.update (recs3 xs cs rules) .edge (edgeStore edges ++ recs3 xs cs rules .edge)
      = recs4 xs cs rules edges := by
  funext d
  cases d <;> simp [recs3, recs4, Function.update]

theorem specHead4_some {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} {es : List EdgeTuple}
    (h : specHead4 bs = some ((((xs, cs), rs), es), rest)) :
    ∃ bs₁, specHead3 bs = some (((xs, cs), rs), bs₁) ∧
      specEdges bs₁ = some (es, rest) := by
  unfold specHead4 prodSpec at h
  cases h₁ : specHead3 bs with
  | none => rw [h₁] at h; cases h
  | some p =>
    obtain ⟨xr, bs₁⟩ := p
    rw [h₁] at h
    cases h₂ : specEdges bs₁ with
    | none => simp only [h₂] at h; cases h
    | some p' =>
      obtain ⟨es', rest'⟩ := p'
      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨bs₁, rfl, h₂⟩

/-- **Declarations, letters, rules and edges, from raw bits**: one exact run to the final-state
field's entry. -/
theorem pack4_run {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} {es : List EdgeTuple}
    (h : specHead4 bs = some ((((xs, cs), rs), es), rest)) :
    RunsTo packProgram (packCost xs cs + ruleCost rs + edgesCost es)
      (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start fL1 rest [] noCtr (recs4 xs cs (rs.map toRule) (es.map toEdge))) := by
  obtain ⟨bs₁, h₁, h₂⟩ := specHead4_some h
  have r := RunsTo.trans (pack3_run h₁) (edges_phase h₂ _ rfl rfl)
  rw [recs4_eq] at r
  exact r

theorem decEdgeD_encEdge (e : Saturation.Edge (Nat ⊕ Nat) Nat) (ts : List Tok) :
    decEdgeD (encEdge e ++ ts) = some (edgeTuple e, ts) := by
  unfold decEdgeD prodD encEdge
  rw [List.append_assoc, List.append_assoc, decState_encState]
  simp only
  rw [decNat_encNat]
  simp only
  rw [decListWith_encListWith_map _ _ id decState_encState, List.map_id]
  rfl

theorem specEdges_tokens (edges : List (Saturation.Edge (Nat ⊕ Nat) Nat)) (ts : List Tok) :
    specEdges (tokensBits (encListWith encEdge edges ++ ts))
      = some (edges.map edgeTuple, tokensBits ts) := by
  have h := agree_list agree_edge (encListWith encEdge edges ++ ts)
  change specEdges _ = _ at h
  rw [h, decListWith_encListWith_map _ _ _ decEdgeD_encEdge]
  rfl

theorem toEdge_edgeTuple (edges : List (Saturation.Edge (Nat ⊕ Nat) Nat)) :
    (edges.map edgeTuple).map toEdge = edges := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id edges]
  apply List.map_congr_left
  intro e _
  rfl

theorem specHead4_tokens (xs : List (Nat ⊕ Nat)) (cs : List Nat) (rules : List (Rule Nat Nat))
    (edges : List (Saturation.Edge (Nat ⊕ Nat) Nat)) (ts : List Tok) :
    specHead4 (tokensBits (encListWith encState xs ++ (encListWith encNat cs ++
        (encListWith encRule rules ++ (encListWith encEdge edges ++ ts)))))
      = some ((((xs, cs), rules.map ruleTuple), edges.map edgeTuple), tokensBits ts) := by
  unfold specHead4 prodSpec
  rw [specHead3_tokens]
  simp only
  rw [specEdges_tokens]

theorem encQuery_split4 (q : Query) :
    encQuery q = encListWith encState q.states ++ (encListWith encNat q.letters ++
      (encListWith encRule q.rules ++ (encListWith encEdge q.edges ++ finalTailToks q))) := by
  simp [encQuery, finalTailToks, List.append_assoc]

theorem pack4_encQuery (q : Query) :
    RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple)
        + edgesCost (q.edges.map edgeTuple))
      (pcfg .start packEntry (tokensBits (encQuery q)) [] noCtr noRec)
      (pcfg .start fL1 (tokensBits (finalTailToks q)) [] noCtr
        (recs4 q.states q.letters q.rules q.edges)) := by
  have r := pack4_run (specHead4_tokens q.states q.letters q.rules q.edges (finalTailToks q))
  rw [toRule_ruleTuple, toEdge_edgeTuple, ← encQuery_split4] at r
  exact r

theorem pack4_rawQuery {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple)
        + edgesCost (q.edges.map edgeTuple))
      (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start fL1 (tokensBits (finalTailToks q)) [] noCtr
        (recs4 q.states q.letters q.rules q.edges)) := by
  rw [rawQuery_bits h]
  exact pack4_encQuery q

theorem pack4_rawFrame {bs : List Bool} {trailer frame : List WSym}
    (h : rawFrame bs trailer = some frame) :
    ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧
      RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple)
          + edgesCost (q.edges.map edgeTuple))
        (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start fL1 (tokensBits (finalTailToks q)) [] noCtr
          (recs4 q.states q.letters q.rules q.edges)) ∧
      frame = recs4 q.states q.letters q.rules q.edges .decl ++ WSym.ssep
        :: (recs4 q.states q.letters q.rules q.edges .edge ++ WSym.ssep
          :: (recs4 q.states q.letters q.rules q.edges .rule ++ WSym.ssep
            :: (recs4 q.states q.letters q.rules q.edges .letr ++ WSym.ssep :: (WSym.vmark
              :: (wordSyms q.stack ++ WSym.ssep :: WSym.zmark
                :: (stateStore [q.queryState] ++ WSym.ssep
                  :: (stateStore q.automaton.final ++ WSym.ssep :: trailer))))))) := by
  obtain ⟨q, hq, hv, rfl⟩ := rawFrame_eq_some_iff.mp h
  exact ⟨q, hq, hv, pack4_rawQuery hq, rfl⟩

/-- **Malformed declarations, letters, rules or edges reject**, within `4 * |bits| + 7`. -/
theorem pack4_reject {bs : List Bool} (h : specHead4 bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 4 * bs.length + 7 ∧
        RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
          (phlt .reject bs' o' cs' E') := by
  cases h₁ : specHead3 bs with
  | none =>
    obtain ⟨j, bs', o', cs', E', hj, hr⟩ := pack3_reject h₁
    exact ⟨j, bs', o', cs', E', by omega, hr⟩
  | some p =>
    obtain ⟨⟨⟨xs, cs⟩, rs⟩, b₃⟩ := p
    have h₂ : specEdges b₃ = none := by
      unfold specHead4 prodSpec at h
      rw [h₁] at h
      cases h₂ : specEdges b₃ with
      | none => rfl
      | some p' => simp [h₂] at h
    obtain ⟨b₂, hh, hr3⟩ := specHead3_some h₁
    obtain ⟨b₁, hs, hl⟩ := specHead_some hh
    have e1 := (fPStates_valid gHalt (fun _ => rfl)).sound xs bs b₁ hs
    have e2 := (fPLetters_valid gHalt (fun _ => rfl)).sound cs b₁ b₂ hl
    have e3 := (fPRules_valid gHalt (fun _ => rfl)).sound rs b₂ b₃ hr3
    change bs = encListB encStateB xs ++ b₁ at e1
    change b₁ = encListB encNum cs ++ b₂ at e2
    rw [encListB_states] at e1
    rw [encListB_letters] at e2
    rw [fPRules_enc] at e3
    obtain ⟨j, bs', o', cs', E', hj, hr⟩ := edges_reject h₂ (recs3 xs cs (rs.map toRule)) rfl
    have hc1 := packCost_le xs cs
    have hc2 := ruleCost_le rs
    refine ⟨_, bs', o', cs', E', ?_, RunsTo.trans (pack3_run h₁) hr⟩
    rw [tokensBits_append, List.length_append] at hc1
    rw [e1, e2, e3]
    simp only [List.length_append]
    omega

/-! ## Finals, the queried state and the stack word -/

section TailFields

variable (M : PLbl → TM2.Stmt alph PLbl St) (hM : ∀ l, M (.q l) = qStmt l)
include hM

theorem fPFinals_valid : Valid M fPFinals :=
  listF_valid _ (tagF_valid _
      (unaryF_valid _ (PLbl.q (.num .fn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
      _ (unaryF_valid _ (PLbl.q (.num .fn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
      (PLbl.q (.tag .fs .p1)) (PLbl.q (.tag .fs .p2)) rfl (by rw [hM]; rfl) (by rw [hM]; rfl))
    .c0 (PLbl.q (.lst .final .l1)) (PLbl.q (.lst .final .l2)) (PLbl.q (.lst .final .loop))
    (.cv .fin) (by rw [hM]; rfl) (by rw [hM]; rfl) (by rw [hM]; rfl) rfl rfl

theorem fPRoot_valid : Valid M fPRoot :=
  tagF_valid _ (unaryF_valid _ (PLbl.q (.num .qn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (unaryF_valid _ (PLbl.q (.num .qn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    (PLbl.q (.tag .qs .p1)) (PLbl.q (.tag .qs .p2)) rfl (by rw [hM]; rfl) (by rw [hM]; rfl)

theorem fPWord_valid : Valid M fPWord :=
  listF_valid _ (unaryF_valid _ (PLbl.q (.num .ku .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    .c0 (PLbl.q (.lst .stack .l1)) (PLbl.q (.lst .stack .l2)) (PLbl.q (.lst .stack .loop)) .tw
    (by rw [hM]; rfl) (by rw [hM]; rfl) (by rw [hM]; rfl) rfl rfl

end TailFields

def qsL : PLbl := .q (.tag .qs .p1)
def wL1 : PLbl := .q (.lst .stack .l1)
def dnL : PLbl := .q .done

theorem fPRoot_enc (x : Nat ⊕ Nat) : fPRoot.enc x = tokensBits (encState x) :=
  encStateB_tokens x

theorem splitToks_root (x : Nat ⊕ Nat) : splitToks (encState x) = stateStore [x] := by
  have h := splitToks_states [x]
  simpa using h

/-- The final states, written as the declarations are. -/
theorem finals_phase {bs rest : List Bool} {fs : List (Nat ⊕ Nat)}
    (h : fPFinals.spec bs = some (fs, rest)) (E : Dst → List WSym) :
    RunsTo packProgram (fPFinals.cost fs + writeCost (encListWith encState fs).length fs.length)
      (pcfg .start fL1 bs [] noCtr E)
      (pcfg .start qsL rest [] noCtr (Function.update E .fin (stateStore fs ++ E .fin))) := by
  have r := (fPFinals_valid gHalt (fun _ => rfl)).run fs bs rest [] noCtr h (fun _ _ => rfl)
  have p := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at p
  change RunsTo packProgram (fPFinals.cost fs) (pcfg .start fL1 bs [] noCtr E)
    (pcfg .start (.cv .fin) rest (encListB encStateB fs).reverse noCtr E) at p
  rw [encListB_states] at p
  exact RunsTo.trans p (write_run .fin rest noCtr E fs.length _ _ (splitToks_states fs))

/-- The queried state: one record, no count, so no stripping. -/
theorem root_phase {bs rest : List Bool} {x : Nat ⊕ Nat}
    (h : fPRoot.spec bs = some (x, rest)) (E : Dst → List WSym) :
    RunsTo packProgram (fPRoot.cost x + ((encState x).length + 1))
      (pcfg .start qsL bs [] noCtr E)
      (pcfg .start wL1 rest [] noCtr (Function.update E .root (stateStore [x] ++ E .root))) := by
  have r := (fPRoot_valid gHalt (fun _ => rfl)).run x bs rest [] noCtr h (fun _ _ => rfl)
  have p := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at p
  change RunsTo packProgram (fPRoot.cost x) (pcfg .start qsL bs [] noCtr E)
    (pcfg .start .cr rest (fPRoot.enc x).reverse noCtr E) at p
  rw [fPRoot_enc] at p
  have h1 := cv_run .root .cr wL1 rfl rest noCtr (encState x) [] E
  rw [List.append_nil, splitToks_root] at h1
  have h2 := RunsTo.one (step_cv_nil .root .cr wL1 rfl rest noCtr
    (Function.update E .root (stateStore [x] ++ E .root)))
  exact RunsTo.trans p (RunsTo.trans h1 h2)

/-- The stack word, written token for token as `wordSyms`. -/
theorem word_phase {bs rest : List Bool} {w : List Nat}
    (h : fPWord.spec bs = some (w, rest)) (E : Dst → List WSym) :
    RunsTo packProgram (fPWord.cost w + ((encListWith encNat w).length + 1))
      (pcfg .start wL1 bs [] noCtr E)
      (pcfg .start dnL rest [] noCtr (Function.update E .word (wordSyms w ++ E .word))) := by
  have r := (fPWord_valid gHalt (fun _ => rfl)).run w bs rest [] noCtr h (fun _ _ => rfl)
  have p := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at p
  change RunsTo packProgram (fPWord.cost w) (pcfg .start wL1 bs [] noCtr E)
    (pcfg .start .tw rest (encListB encNum w).reverse noCtr E) at p
  rw [encListB_letters] at p
  exact RunsTo.trans p (tok_run .word .tw dnL rfl rest noCtr E (encListWith encNat w))

theorem step_done_nil (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start dnL [] [] noCtr E)
      = some (pcfg .start .ok [] [] noCtr E) := by
  show some (TM2.stepAux (extStmt Δw (finishTo .ok)) _ _) = _
  simp [finishTo, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_inp, pcfg,
    extCfg, cfg]

theorem step_done_cons (b : Bool) (bs o : List Bool) (cs : Ctr → List Unit)
    (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start dnL (b :: bs) o cs E) = some (phlt .reject bs o cs E) := by
  show some (TM2.stepAux (extStmt Δw (finishTo .ok)) _ _) = _
  simp [finishTo, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_inp, phlt,
    extCfg, hlt, cfg]

theorem specTail_some {bs rest : List Bool} {fs : List (Nat ⊕ Nat)} {x : Nat ⊕ Nat}
    {w : List Nat} (h : specTail bs = some ((fs, (x, w)), rest)) :
    ∃ b₁ b₂, fPFinals.spec bs = some (fs, b₁) ∧ fPRoot.spec b₁ = some (x, b₂) ∧
      fPWord.spec b₂ = some (w, rest) := by
  unfold specTail prodSpec at h
  cases h₁ : fPFinals.spec bs with
  | none => rw [h₁] at h; cases h
  | some p =>
    obtain ⟨fs', b₁⟩ := p
    rw [h₁] at h
    simp only at h
    cases h₂ : fPRoot.spec b₁ with
    | none => rw [h₂] at h; cases h
    | some p₂ =>
      obtain ⟨x', b₂⟩ := p₂
      rw [h₂] at h
      simp only at h
      cases h₃ : fPWord.spec b₂ with
      | none => rw [h₃] at h; cases h
      | some p₃ =>
        obtain ⟨w', r⟩ := p₃
        rw [h₃] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
        exact ⟨b₁, b₂, rfl, h₂, h₃⟩

/-- **The last tranche**: finals, queried state, stack word and the complete-input check, from
the final-state field's entry to syntax success. -/
theorem tail_run {bs : List Bool} {fs : List (Nat ⊕ Nat)} {x : Nat ⊕ Nat} {w : List Nat}
    (h : specTail bs = some ((fs, (x, w)), [])) (E : Dst → List WSym) :
    RunsTo packProgram (tailCost fs x w) (pcfg .start fL1 bs [] noCtr E)
      (pcfg .start .ok [] [] noCtr
        (Function.update (Function.update (Function.update E .fin (stateStore fs ++ E .fin))
          .root (stateStore [x] ++ E .root)) .word (wordSyms w ++ E .word))) := by
  obtain ⟨b₁, b₂, h₁, h₂, h₃⟩ := specTail_some h
  have s1 := finals_phase h₁ E
  have s2 := root_phase h₂ (Function.update E .fin (stateStore fs ++ E .fin))
  have s3 := word_phase h₃ (Function.update (Function.update E .fin (stateStore fs ++ E .fin))
    .root (stateStore [x] ++ (Function.update E .fin (stateStore fs ++ E .fin)) .root))
  rw [Function.update_of_ne (by decide : Dst.root ≠ Dst.fin)] at s2 s3
  rw [Function.update_of_ne (by decide : Dst.word ≠ Dst.root),
    Function.update_of_ne (by decide : Dst.word ≠ Dst.fin)] at s3
  have s4 := RunsTo.one (step_done_nil (Function.update (Function.update
    (Function.update E .fin (stateStore fs ++ E .fin)) .root (stateStore [x] ++ E .root))
    .word (wordSyms w ++ E .word)))
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans s1 s2) s3) s4

/-! ### Rejection in the last tranche -/

theorem finals_cost_le (fs : List (Nat ⊕ Nat)) :
    fPFinals.cost fs + writeCost (encListWith encState fs).length fs.length
      ≤ 3 * (fPFinals.enc fs).length + 1 := by
  have h := states_cost_le fs
  change _ ≤ 3 * (encListB encStateB fs).length + 1
  rw [encListB_states]
  exact h

theorem root_cost_le (x : Nat ⊕ Nat) :
    fPRoot.cost x + ((encState x).length + 1) ≤ 3 * (fPRoot.enc x).length + 1 := by
  have h := (fPRoot_valid gHalt (fun _ => rfl)).cost_le x
  rw [fPRoot_enc, length_tokensBits] at h ⊢
  omega

theorem word_cost_le (w : List Nat) :
    fPWord.cost w + ((encListWith encNat w).length + 1) ≤ 3 * (fPWord.enc w).length + 1 := by
  have h := (fPWord_valid gHalt (fun _ => rfl)).cost_le w
  change _ ≤ 2 * (encListB encNum w).length at h
  change _ ≤ 3 * (encListB encNum w).length + 1
  rw [encListB_letters, length_tokensBits] at h ⊢
  omega

/-- **The last tranche rejects** whatever it cannot read completely — a malformed or
truncated final-state list, queried state or stack word, or bits left over after the word. -/
theorem tail_reject {bs : List Bool} (h : ∀ t, specTail bs ≠ some (t, []))
    (E : Dst → List WSym) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 3 * bs.length + 4 ∧
        RunsTo packProgram j (pcfg .start fL1 bs [] noCtr E) (phlt .reject bs' o' cs' E') := by
  have V1 := fPFinals_valid gHalt (fun _ => rfl)
  have V2 := fPRoot_valid gHalt (fun _ => rfl)
  have V3 := fPWord_valid gHalt (fun _ => rfl)
  cases h₁ : fPFinals.spec bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hr⟩ :=
      (fPFinals_valid gStay (fun _ => rfl)).rej bs [] noCtr h₁ (fun _ _ => rfl)
    exact ⟨j, bs', o', cs', E, by omega, runs_halted embeds_gStay gStay_off E hr rfl⟩
  | some p₁ =>
    obtain ⟨fs, b₁⟩ := p₁
    have e1 := V1.sound fs bs b₁ h₁
    have c1 := finals_cost_le fs
    have s1 := finals_phase h₁ E
    cases h₂ : fPRoot.spec b₁ with
    | none =>
      obtain ⟨j, bs', o', cs', hj, hr⟩ :=
        (fPRoot_valid gStay (fun _ => rfl)).rej b₁ [] noCtr h₂ (fun _ _ => rfl)
      refine ⟨_, bs', o', cs', _, ?_,
        RunsTo.trans s1 (runs_halted embeds_gStay gStay_off _ hr rfl)⟩
      rw [e1, List.length_append]
      omega
    | some p₂ =>
      obtain ⟨x, b₂⟩ := p₂
      have e2 := V2.sound x b₁ b₂ h₂
      have c2 := root_cost_le x
      have s2 := root_phase h₂ (Function.update E .fin (stateStore fs ++ E .fin))
      cases h₃ : fPWord.spec b₂ with
      | none =>
        obtain ⟨j, bs', o', cs', hj, hr⟩ :=
          (fPWord_valid gStay (fun _ => rfl)).rej b₂ [] noCtr h₃ (fun _ _ => rfl)
        refine ⟨_, bs', o', cs', _, ?_,
          RunsTo.trans (RunsTo.trans s1 s2) (runs_halted embeds_gStay gStay_off _ hr rfl)⟩
        rw [e1, e2, List.length_append, List.length_append]
        omega
      | some p₃ =>
        obtain ⟨w, b₃⟩ := p₃
        have e3 := V3.sound w b₂ b₃ h₃
        have c3 := word_cost_le w
        have s3 := word_phase h₃ (Function.update (Function.update E .fin
          (stateStore fs ++ E .fin)) .root (stateStore [x] ++ (Function.update E .fin
            (stateStore fs ++ E .fin)) .root))
        cases b₃ with
        | nil =>
          exfalso
          apply h ((fs, (x, w)))
          unfold specTail prodSpec
          rw [h₁]
          simp only
          rw [h₂]
          simp only
          rw [h₃]
        | cons b b₃ =>
          have s4 := RunsTo.one (step_done_cons b b₃ [] noCtr (Function.update
            (Function.update (Function.update E .fin (stateStore fs ++ E .fin)) .root
              (stateStore [x] ++ (Function.update E .fin (stateStore fs ++ E .fin)) .root))
            .word (wordSyms w ++ (Function.update (Function.update E .fin
              (stateStore fs ++ E .fin)) .root (stateStore [x] ++ (Function.update E .fin
                (stateStore fs ++ E .fin)) .root)) .word)))
          refine ⟨_, b₃, [], noCtr, _, ?_,
            RunsTo.trans (RunsTo.trans (RunsTo.trans s1 s2) s3) s4⟩
          rw [e1, e2, e3]
          simp only [List.length_append, List.length_cons]
          omega

/-! ### Soundness: a complete read is a canonical encoding -/

theorem decCountB_sound {α : Type} (D : List Bool → Option (α × List Bool))
    (e : α → List Bool)
    (hD : ∀ a bs r, D bs = some (a, r) → bs = e a ++ r) :
    ∀ (n : Nat) (bs : List Bool) (as : List α) (r : List Bool),
      decCountB D n bs = some (as, r) → bs = as.flatMap e ++ r := by
  intro n
  induction n with
  | zero =>
    intro bs as r h
    simp only [decCountB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | succ n ih =>
    intro bs as r h
    simp only [decCountB] at h
    cases hd : D bs with
    | none => rw [hd] at h; cases h
    | some p =>
      obtain ⟨a, b₁⟩ := p
      rw [hd] at h
      cases hc : decCountB D n b₁ with
      | none => simp only [hc] at h; cases h
      | some p' =>
        obtain ⟨as', r'⟩ := p'
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hD a bs b₁ hd, ih b₁ as' r' hc, List.flatMap_cons, List.append_assoc]

theorem decListB_sound {α : Type} (D : List Bool → Option (α × List Bool))
    (e : α → List Bool)
    (hD : ∀ a bs r, D bs = some (a, r) → bs = e a ++ r) (bs : List Bool) (as : List α)
    (r : List Bool) (h : decListB D bs = some (as, r)) : bs = encListB e as ++ r := by
  unfold decListB at h
  cases hn : Stage.decNatBits bs with
  | none => rw [hn] at h; cases h
  | some p =>
    obtain ⟨n, b₁⟩ := p
    rw [hn] at h
    have hl := decCountB_length _ _ _ _ _ h
    rw [specNum_sound bs n b₁ hn, decCountB_sound D e hD n b₁ as r h, encListB, hl,
      List.append_assoc]

theorem specEdges_sound {bs : List Bool} {es : List EdgeTuple} {r : List Bool}
    (h : specEdges bs = some (es, r)) :
    bs = tokensBits (encListWith encEdge (es.map toEdge)) ++ r := by
  rw [decListB_sound _ _ (fPEdge_valid gHalt (fun _ => rfl)).sound bs es r h,
    encListB_tokens _ _ fPEdge_enc, encListWith_map]

theorem specHead4_sound {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} {es : List EdgeTuple}
    (h : specHead4 bs = some ((((xs, cs), rs), es), rest)) :
    bs = tokensBits (encListWith encState xs) ++ (tokensBits (encListWith encNat cs) ++
      (tokensBits (encListWith encRule (rs.map toRule)) ++
        (tokensBits (encListWith encEdge (es.map toEdge)) ++ rest))) := by
  obtain ⟨b₃, h₃, h₄⟩ := specHead4_some h
  obtain ⟨b₂, hh, hr⟩ := specHead3_some h₃
  obtain ⟨b₁, hs, hl⟩ := specHead_some hh
  have e1 := (fPStates_valid gHalt (fun _ => rfl)).sound xs bs b₁ hs
  have e2 := (fPLetters_valid gHalt (fun _ => rfl)).sound cs b₁ b₂ hl
  have e3 := (fPRules_valid gHalt (fun _ => rfl)).sound rs b₂ b₃ hr
  change bs = encListB encStateB xs ++ b₁ at e1
  change b₁ = encListB encNum cs ++ b₂ at e2
  rw [encListB_states] at e1
  rw [encListB_letters] at e2
  rw [fPRules_enc] at e3
  rw [e1, e2, e3, specEdges_sound h₄]

theorem specTail_sound {bs rest : List Bool} {fs : List (Nat ⊕ Nat)} {x : Nat ⊕ Nat}
    {w : List Nat} (h : specTail bs = some ((fs, (x, w)), rest)) :
    bs = tokensBits (encListWith encState fs) ++ (tokensBits (encState x) ++
      (tokensBits (encListWith encNat w) ++ rest)) := by
  obtain ⟨b₁, b₂, h₁, h₂, h₃⟩ := specTail_some h
  have e1 := (fPFinals_valid gHalt (fun _ => rfl)).sound fs bs b₁ h₁
  have e2 := (fPRoot_valid gHalt (fun _ => rfl)).sound x b₁ b₂ h₂
  have e3 := (fPWord_valid gHalt (fun _ => rfl)).sound w b₂ rest h₃
  change bs = encListB encStateB fs ++ b₁ at e1
  change b₂ = encListB encNum w ++ rest at e3
  rw [encListB_states] at e1
  rw [encListB_letters] at e3
  rw [fPRoot_enc] at e2
  rw [e1, e2, e3]

/-- **A complete read is the encoding of the query it denotes**, so it is a string
`rawQuery` accepts. -/
theorem specAll_rawQuery {bs : List Bool} {t} (h : specAll bs = some (t, [])) :
    rawQuery bs = some (queryOf t) := by
  obtain ⟨⟨⟨⟨xs, cs⟩, rs⟩, es⟩, fs, x, w⟩ := t
  unfold specAll prodSpec at h
  cases h₁ : specHead4 bs with
  | none => rw [h₁] at h; cases h
  | some p =>
    obtain ⟨hd, b₄⟩ := p
    rw [h₁] at h
    cases h₂ : specTail b₄ with
    | none => simp only [h₂] at h; cases h
    | some p' =>
      obtain ⟨tl, r⟩ := p'
      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      have e1 := specHead4_sound h₁
      have e2 := specTail_sound h₂
      have he : bs = tokensBits (encQuery (queryOf ((((xs, cs), rs), es), (fs, (x, w))))) := by
        rw [e1, e2]
        simp [encQuery, queryOf, tokensBits_append, List.append_assoc]
      rw [he]
      exact rawQuery_encQuery _

/-! ### The whole syntax -/

theorem specTail_tokens (fs : List (Nat ⊕ Nat)) (x : Nat ⊕ Nat) (w : List Nat) (ts : List Tok) :
    specTail (tokensBits (encListWith encState fs ++ (encState x ++ (encListWith encNat w ++ ts))))
      = some ((fs, (x, w)), tokensBits ts) := by
  have h1 : fPFinals.spec (tokensBits (encListWith encState fs ++
      (encState x ++ (encListWith encNat w ++ ts))))
      = some (fs, tokensBits (encState x ++ (encListWith encNat w ++ ts))) := by
    change decListB specState _ = _
    rw [agree_list agree_state, decListWith_encListWith _ _ decState_encState]
    rfl
  have h2 : fPRoot.spec (tokensBits (encState x ++ (encListWith encNat w ++ ts)))
      = some (x, tokensBits (encListWith encNat w ++ ts)) := by
    change specState _ = _
    rw [agree_state, decState_encState]
    rfl
  have h3 : fPWord.spec (tokensBits (encListWith encNat w ++ ts)) = some (w, tokensBits ts) := by
    change decListB specNum _ = _
    rw [agree_list agree_num, decListWith_encListWith _ _ decNat_encNat]
    rfl
  unfold specTail prodSpec
  rw [h1]
  simp only
  rw [h2]
  simp only
  rw [h3]

theorem recsAll_eq (q : Query) :
    Function.update (Function.update (Function.update
        (recs4 q.states q.letters q.rules q.edges) .fin
          (stateStore q.final ++ recs4 q.states q.letters q.rules q.edges .fin))
        .root (stateStore [q.queryState] ++ recs4 q.states q.letters q.rules q.edges .root))
        .word (wordSyms q.stack ++ recs4 q.states q.letters q.rules q.edges .word)
      = recsAll q := by
  funext d
  cases d <;> simp [recs4, recsAll, Function.update]

/-- **From raw bits to syntax success**: whenever `rawQuery bs = some q`, exactly `fullCost q`
transitions from the packer's initial configuration to `ok`, every region of the prepared frame
on its record stack, the input exhausted, echo, counters, scratch and accumulator empty. No
validity premise: semantic validity is not checked here. -/
theorem pack_full_run {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (fullCost q) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start .ok [] [] noCtr (recsAll q)) := by
  rw [rawQuery_bits h]
  have s1 := pack4_encQuery q
  have ht := specTail_tokens q.final q.queryState q.stack []
  rw [List.append_nil, tokensBits] at ht
  have hf : tokensBits (finalTailToks q)
      = tokensBits (encListWith encState q.final ++ (encState q.queryState ++
          encListWith encNat q.stack)) := by
    simp [finalTailToks, List.append_assoc]
  rw [hf] at s1
  have s2 := tail_run ht (recs4 q.states q.letters q.rules q.edges)
  rw [recsAll_eq] at s2
  exact RunsTo.trans s1 s2

theorem pack4Cost_le {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} {es : List EdgeTuple}
    (h : specHead4 bs = some ((((xs, cs), rs), es), rest)) :
    packCost xs cs + ruleCost rs + edgesCost es + 4 * rest.length ≤ 4 * bs.length + 3 := by
  have e := specHead4_sound h
  have c1 := packCost_le xs cs
  have c2 := ruleCost_le rs
  have c3 := edgesCost_le es
  rw [tokensBits_append, List.length_append] at c1
  rw [e]
  simp only [List.length_append]
  omega

/-- **Bounded rejection on arbitrary bits**: whenever `rawQuery bs = none` — odd or truncated
bits, a malformed field, or bits left over after a complete query — the packer halts in
`reject` within `4 * |bits| + 7` transitions. -/
theorem pack_full_reject {bs : List Bool} (h : rawQuery bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 4 * bs.length + 7 ∧
        RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
          (phlt .reject bs' o' cs' E') := by
  cases h₁ : specHead4 bs with
  | none => exact pack4_reject h₁
  | some p =>
    obtain ⟨⟨⟨⟨xs, cs⟩, rs⟩, es⟩, b₄⟩ := p
    have ht : ∀ t, specTail b₄ ≠ some (t, []) := by
      intro t ht
      have hs : specAll bs = some (((((xs, cs), rs), es), t), []) := by
        unfold specAll prodSpec
        rw [h₁]
        simp only
        rw [ht]
      rw [specAll_rawQuery hs] at h
      cases h
    obtain ⟨j, bs', o', cs', E', hj, hr⟩ := tail_reject ht (recs4 xs cs (rs.map toRule)
      (es.map toEdge))
    have hc := pack4Cost_le h₁
    exact ⟨_, bs', o', cs', E', by omega, RunsTo.trans (pack4_run h₁) hr⟩

/-- **Against #7936's frame, under its validity premise**: when `rawFrame` packs a frame, the
machine reaches syntax success with exactly that frame's regions on its record stacks. -/
theorem pack_full_rawFrame {bs : List Bool} {trailer frame : List WSym}
    (h : rawFrame bs trailer = some frame) :
    ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧
      RunsTo packProgram (fullCost q) (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start .ok [] [] noCtr (recsAll q)) ∧
      frame = frameOf (recsAll q) trailer := by
  obtain ⟨q, hq, hv, rfl⟩ := rawFrame_eq_some_iff.mp h
  exact ⟨q, hq, hv, pack_full_run hq, rfl⟩

/-! ## Assembly: every region onto one frame stack -/

theorem regionD_ne {d : Dst} (h : regionD d = true) : d ≠ .tmp ∧ d ≠ .frame := by
  cases d <;> simp_all [regionD]

theorem asmState_region {R : Dst → List WSym} {F : List WSym} {m : Dst → Bool} {d : Dst}
    (hr : regionD d = true) (hm : m d = false) : asmState R F m d = R d := by
  have := regionD_ne hr
  simp [asmState, this.2, hr, hm]

theorem asmState_tmp (R : Dst → List WSym) (F : List WSym) (m : Dst → Bool) :
    asmState R F m .tmp = [] := by simp [asmState, regionD]

theorem asmState_push (R : Dst → List WSym) (F : List WSym) (m : Dst → Bool) (x : WSym) :
    Function.update (asmState R F m) .frame (x :: asmState R F m .frame)
      = asmState R (x :: F) m := by
  funext k
  by_cases hk : k = .frame
  · subst hk; simp [asmState]
  · simp [asmState, hk, Function.update]

theorem asmState_move (R : Dst → List WSym) (F : List WSym) (m : Dst → Bool) (d : Dst)
    (hr : regionD d = true) (hm : m d = false) (X : List WSym) :
    Function.update (Function.update (Function.update (Function.update (asmState R F m) d [])
        .tmp X) .tmp []) .frame (R d ++ asmState R F m .frame)
      = asmState R (R d ++ F) (Function.update m d true) := by
  funext k
  cases d <;> simp [regionD] at hr <;> cases k <;> simp [asmState, Function.update, regionD]

theorem step_a2_end (d : Dst) (E : Dst → List WSym) (hE : E .tmp = []) :
    TM2.step packProgram (pcfg .start (.a2 d) [] [] noCtr E)
      = some (TM2.stepAux (asmNext d) .reject (extStk (stks [] [] noCtr) E)) :=
  step_xfer_end .tmp .frame (.a2 d) (asmNext d) rfl [] [] noCtr E hE

/-- **One region onto the frame**: moved to scratch reversed, then back onto the frame, so its
order survives; scratch empty again. -/
theorem move_run (R : Dst → List WSym) (F : List WSym) (m : Dst → Bool) (d : Dst)
    (hr : regionD d = true) (hm : m d = false) (hp : ∀ x ∈ R d, Plain x) :
    RunsTo packProgram (2 * (R d).length + 1) (pcfg .start (.a1 d) [] [] noCtr (asmState R F m))
      (pcfg .start (.a2 d) [] [] noCtr (asmState R (R d ++ F) (Function.update m d true))) := by
  have hne := regionD_ne hr
  have s1 := xfer_run d .tmp (.a1 d) _ rfl hne.1 [] [] noCtr (R d) (asmState R F m) hp
    (asmState_region hr hm)
  rw [asmState_tmp, List.append_nil] at s1
  have hd : (Function.update (Function.update (asmState R F m) d []) .tmp (R d).reverse) d
      = [] := by
    rw [Function.update_of_ne hne.1, Function.update_self]
  have s2 := RunsTo.one (step_xfer_end d .tmp (.a1 d) _ rfl [] [] noCtr _ hd)
  have hs2 : TM2.stepAux (.load (fun _ => .start) (.goto fun _ => .a2 d)) St.reject
      (extStk (stks [] [] noCtr)
        (Function.update (Function.update (asmState R F m) d []) .tmp (R d).reverse))
      = pcfg .start (.a2 d) [] [] noCtr
        (Function.update (Function.update (asmState R F m) d []) .tmp (R d).reverse) := rfl
  rw [hs2] at s2
  have s3 := xfer_run .tmp .frame (.a2 d) (asmNext d) rfl (by decide) [] [] noCtr
    (R d).reverse (Function.update (Function.update (asmState R F m) d []) .tmp (R d).reverse)
    (fun x hx => hp x (List.mem_reverse.mp hx)) (Function.update_self _ _ _)
  rw [List.reverse_reverse, Function.update_of_ne (by decide : Dst.frame ≠ Dst.tmp),
    Function.update_of_ne hne.2.symm, asmState_move R F m d hr hm] at s3
  exact RunsTo.cast (RunsTo.trans (RunsTo.trans s1 s2) s3) (by simp; omega)

theorem plainOf {R : Dst → List WSym} (hp : ∀ d, regionD d = true → ∀ x ∈ R d, Plain x)
    (d : Dst) (hd : regionD d = true := by rfl) : ∀ x ∈ R d, Plain x := hp d hd

/-- **The assembly**: from syntax success to the handoff, every region moved onto the frame
stack in `frameOf`'s order with its marks, every other stack left empty. -/
theorem asm_run (R : Dst → List WSym) (hp : ∀ d, regionD d = true → ∀ x ∈ R d, Plain x)
    (F : List WSym) (s : St) :
    RunsTo packProgram (asmCost R)
      (pcfg s (.n .asm0) [] [] noCtr (asmState R F (fun _ => false)))
      (pcfg .start .hand [] [] noCtr (asmState R (frameOf R F) (fun _ => true))) := by
  -- the first mark
  have s0 : RunsTo packProgram 1 (pcfg s (.n .asm0) [] [] noCtr (asmState R F (fun _ => false)))
      (pcfg .start (.a1 .fin) [] [] noCtr (asmState R (.ssep :: F) (fun _ => false))) := by
    apply RunsTo.one
    show some (TM2.stepAux (pushRec .frame .ssep (goA1 .fin)) _ _) = _
    simp only [pushRec, goA1, TM2.stepAux, extStk_update_inr, extStk_inr]
    rw [asmState_push]
    rfl
  -- one region and the marks after it
  have step : ∀ (d d' : Dst) (G : List WSym) (m : Dst → Bool) (ms : List WSym),
      regionD d = true → m d = false →
      TM2.stepAux (asmNext d) .reject (extStk (stks [] [] noCtr)
          (asmState R (R d ++ G) (Function.update m d true)))
        = pcfg .start (.a1 d') [] [] noCtr
          (asmState R (ms ++ (R d ++ G)) (Function.update m d true)) →
      RunsTo packProgram (2 * (R d).length + 2) (pcfg .start (.a1 d) [] [] noCtr (asmState R G m))
        (pcfg .start (.a1 d') [] [] noCtr
          (asmState R (ms ++ (R d ++ G)) (Function.update m d true))) := by
    intro d d' G m ms hr hm hN
    have s := move_run R G m d hr hm (hp d hr)
    have e := RunsTo.one (step_a2_end d (asmState R (R d ++ G) (Function.update m d true))
      (asmState_tmp _ _ _))
    rw [hN] at e
    exact RunsTo.cast (RunsTo.trans s e) (by omega)
  have one (x : WSym) (G : List WSym) (m : Dst → Bool) (k : TM2.Stmt palph PLbl St) :
      TM2.stepAux (pushRec .frame x k) .reject (extStk (stks [] [] noCtr) (asmState R G m))
        = TM2.stepAux k .reject (extStk (stks [] [] noCtr) (asmState R (x :: G) m)) := by
    simp only [pushRec, TM2.stepAux, extStk_update_inr, extStk_inr]
    rw [asmState_push]
  have go (d : Dst) (G : List WSym) (m : Dst → Bool) :
      TM2.stepAux (goA1 d) .reject (extStk (stks [] [] noCtr) (asmState R G m))
        = pcfg .start (.a1 d) [] [] noCtr (asmState R G m) := rfl
  let m0 : Dst → Bool := fun _ => false
  let m1 := Function.update m0 .fin true
  let m2 := Function.update m1 .root true
  let m3 := Function.update m2 .word true
  let m4 := Function.update m3 .letr true
  let m5 := Function.update m4 .rule true
  let m6 := Function.update m5 .edge true
  let m7 := Function.update m6 .decl true
  have r1 := step .fin .root (.ssep :: F) m0 [.ssep] rfl rfl
    (by simp only [asmNext]; rw [one, go]; rfl)
  have r2 := step .root .word ([.ssep] ++ (R .fin ++ (.ssep :: F))) m1 [.ssep, .zmark] rfl rfl
    (by simp only [asmNext]; rw [one, one, go]; rfl)
  have r3 := step .word .letr ([.ssep, .zmark] ++ (R .root ++ ([.ssep] ++ (R .fin ++
    (.ssep :: F))))) m2 [.ssep, .vmark] rfl rfl
    (by simp only [asmNext]; rw [one, one, go]; rfl)
  have r4 := step .letr .rule ([.ssep, .vmark] ++ (R .word ++ ([.ssep, .zmark] ++ (R .root ++
    ([.ssep] ++ (R .fin ++ (.ssep :: F))))))) m3 [.ssep] rfl rfl
    (by simp only [asmNext]; rw [one, go]; rfl)
  have r5 := step .rule .edge ([.ssep] ++ (R .letr ++ ([.ssep, .vmark] ++ (R .word ++
    ([.ssep, .zmark] ++ (R .root ++ ([.ssep] ++ (R .fin ++ (.ssep :: F))))))))) m4 [.ssep] rfl rfl
    (by simp only [asmNext]; rw [one, go]; rfl)
  have r6 := step .edge .decl ([.ssep] ++ (R .rule ++ ([.ssep] ++ (R .letr ++ ([.ssep, .vmark] ++
    (R .word ++ ([.ssep, .zmark] ++ (R .root ++ ([.ssep] ++ (R .fin ++ (.ssep :: F)))))))))))
    m5 [.ssep] rfl rfl
    (by simp only [asmNext]; rw [one, go]; rfl)
  have s7 := move_run R ([.ssep] ++ (R .edge ++ ([.ssep] ++ (R .rule ++ ([.ssep] ++ (R .letr ++
    ([.ssep, .vmark] ++ (R .word ++ ([.ssep, .zmark] ++ (R .root ++ ([.ssep] ++ (R .fin ++
      (.ssep :: F))))))))))))) m6 .decl rfl rfl (hp .decl rfl)
  have e7 := RunsTo.one (step_a2_end .decl (asmState R (R .decl ++ ([.ssep] ++ (R .edge ++
    ([.ssep] ++ (R .rule ++ ([.ssep] ++ (R .letr ++ ([.ssep, .vmark] ++ (R .word ++
      ([.ssep, .zmark] ++ (R .root ++ ([.ssep] ++ (R .fin ++ (.ssep :: F)))))))))))))) m7)
    (asmState_tmp _ _ _))
  have h7 : TM2.stepAux (asmNext .decl) .reject (extStk (stks [] [] noCtr)
      (asmState R (R .decl ++ ([.ssep] ++ (R .edge ++ ([.ssep] ++ (R .rule ++ ([.ssep] ++
        (R .letr ++ ([.ssep, .vmark] ++ (R .word ++ ([.ssep, .zmark] ++ (R .root ++ ([.ssep] ++
          (R .fin ++ (.ssep :: F)))))))))))))) m7))
      = pcfg .start .hand [] [] noCtr (asmState R (frameOf R F) m7) := rfl
  rw [h7] at e7
  have hm7 : asmState R (frameOf R F) m7 = asmState R (frameOf R F) (fun _ => true) := by
    funext k
    cases k <;> simp [asmState, regionD, m7, m6, m5, m4, m3, m2, m1, m0, Function.update]
  rw [hm7] at e7
  exact RunsTo.cast (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    (RunsTo.trans (RunsTo.trans (RunsTo.trans s0 r1) r2) r3) r4) r5) r6) s7) e7)
    (by simp [asmCost]; omega)

theorem asmState_done (R : Dst → List WSym) (F : List WSym) :
    asmState R F (fun _ => true) = handE F := by
  funext k
  cases k <;> simp [asmState, handE, noRec, Function.update, regionD]

theorem recsAll_asmState (q : Query) (trailer : List WSym) :
    asmState (recsAll q) trailer (fun _ => false) = Function.update (recsAll q) .frame trailer := by
  funext k
  cases k <;> simp [asmState, recsAll, Function.update, regionD]

theorem recsAll_plain (q : Query) : ∀ d, regionD d = true → ∀ x ∈ recsAll q d, Plain x := by
  intro d hd
  cases d <;> simp [regionD] at hd
  · exact storeSyms_plain _
  · exact storeSyms_plain _
  · exact tokens_plain _
  · exact storeSyms_plain _
  · exact storeSyms_plain _
  · exact storeSyms_plain _
  · exact tokens_plain _

/-- **The assembly of a query's regions**, from syntax success with any trailer on the frame
stack: the handoff, the frame stack holding exactly `Store.queryFrame`, every other stack
empty. -/
theorem assemble_run (q : Query) (trailer : List WSym) (s : St) :
    RunsTo packProgram (asmCost (recsAll q))
      (pcfg s (.n .asm0) [] [] noCtr (Function.update (recsAll q) .frame trailer))
      (pcfg .start .hand [] [] noCtr (handE (queryFrame q.states q.system q.automaton q.letters
        q.queryState q.stack trailer))) := by
  have r := asm_run (recsAll q) (recsAll_plain q) trailer s
  rw [recsAll_asmState, asmState_done] at r
  exact r

/-! ## The normalization, one transition at a time -/

section NormSteps

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable (s : St) (cs : Ctr → List Unit) (E : Dst → List WSym)

theorem step_n (l : NLbl) :
    TM2.step packProgram (pcfg s (.n l) [] [] cs E)
      = some (TM2.stepAux (normStmt l) s (extStk (stks [] [] cs) E)) := rfl

theorem nstep_dh_tag (m : DMode) (b : Bool) (R : List WSym) (hE : E (srcOf m) = tagTok b :: R) :
    TM2.step packProgram (pcfg s (.n (.dh m)) [] [] cs E)
      = some (pcfg (.got b) (.n (.drd m b)) [] [] cs (Function.update E (srcOf m) R)) := by
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  cases b <;> simp [normStmt, popSym, goN, TM2.stepAux, extStk_update_inr, extStk_inr, hE,
    symSt, tagTok, srcOf, pcfg, extCfg, cfg]

theorem nstep_dh_decl_end (hE : E .decl = []) :
    TM2.step packProgram (pcfg s (.n (.dh .decl)) [] [] cs E)
      = some (pcfg .reject (.n (.dend .decl)) [] [] cs E) := by
  rw [step_n]
  have hu : Function.update E .decl [] = E := by rw [← hE, Function.update_eq_self]
  simp [normStmt, popSym, goN, TM2.stepAux, extStk_update_inr, extStk_inr, hE, hu,
    symSt, srcOf, endVal, pcfg, extCfg, cfg]

theorem nstep_dh_tgt_end (R : List WSym) (hE : E .edge = .sep :: R) :
    TM2.step packProgram (pcfg s (.n (.dh .tgt)) [] [] cs E)
      = some (pcfg .accept (.n (.dend .tgt)) [] [] cs (Function.update E .edge R)) := by
  rw [step_n]
  simp [normStmt, popSym, goN, TM2.stepAux, extStk_update_inr, extStk_inr, hE,
    symSt, srcOf, endVal, pcfg, extCfg, cfg]

theorem nstep_drd_u (m : DMode) (t : Bool) (R : List WSym) (hE : E (srcOf m) = .tok .u :: R) :
    TM2.step packProgram (pcfg s (.n (.drd m t)) [] [] cs E)
      = some (pcfg .start (.n (.drd m t)) [] [] (Function.update cs .key (() :: cs .key))
          (Function.update E (srcOf m) R)) := by
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE]

theorem nstep_drd_s_decl (t : Bool) (R : List WSym) (hE : E .decl = .tok .s :: .sep :: R) :
    TM2.step packProgram (pcfg s (.n (.drd .decl t)) [] [] cs E)
      = some (pcfg .start (.n (.dsc .decl t false)) [] [] cs (Function.update E .decl R)) := by
  rw [step_n]
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE]

theorem nstep_drd_s_tgt (t : Bool) (R : List WSym) (hE : E .edge = .tok .s :: R) :
    TM2.step packProgram (pcfg s (.n (.drd .tgt t)) [] [] cs E)
      = some (pcfg .start (.n (.dsc .tgt t false)) [] [] cs (Function.update E .edge R)) := by
  rw [step_n]
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE]

theorem nstep_dsc_end (m : DMode) (t f : Bool) (hE : E (accOf m) = []) :
    TM2.step packProgram (pcfg s (.n (.dsc m t f)) [] [] cs E)
      = some (pcfg .reject (.n (.dre m t f)) [] [] cs E) := by
  have hu : Function.update E (accOf m) [] = E := by rw [← hE, Function.update_eq_self]
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  simp [normStmt, popSym, goN, TM2.stepAux, extStk_update_inr, extStk_inr, symSt, accOf, pcfg,
    extCfg, cfg, hE, hu]

theorem nstep_dsc_sep (m : DMode) (t f : Bool) (R : List WSym) (hE : E (accOf m) = .sep :: R) :
    TM2.step packProgram (pcfg s (.n (.dsc m t f)) [] [] cs E)
      = some (pcfg .accept (.n (.dsc1 m t f)) [] [] cs
          (Function.update (Function.update E (accOf m) R) .nscan
            (.sep :: Function.update E (accOf m) R .nscan))) := by
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE]

theorem nstep_dsc1 (m : DMode) (t f : Bool) (R : List WSym) (hE : E (accOf m) = .tok .s :: R) :
    TM2.step packProgram (pcfg s (.n (.dsc1 m t f)) [] [] cs E)
      = some (pcfg .term (.n (.dsu m t f false)) [] [] cs
          (Function.update (Function.update E (accOf m) R) .nscan
            (.tok .s :: Function.update E (accOf m) R .nscan))) := by
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE]

theorem nstep_dsu_some (m : DMode) (t f ov : Bool) (R : List WSym) (K : List Unit)
    (hE : E (accOf m) = .tok .u :: R) (hK : cs .key = () :: K) :
    TM2.step packProgram (pcfg s (.n (.dsu m t f ov)) [] [] cs E)
      = some (pcfg .start (.n (.dsu m t f ov)) [] []
          (Function.update (Function.update cs .key K) .bak
            (() :: Function.update cs .key K .bak))
          (Function.update (Function.update E (accOf m) R) .nscan
            (.tok .u :: Function.update E (accOf m) R .nscan))) := by
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE, hK]

theorem nstep_dsu_none (m : DMode) (t f ov : Bool) (R : List WSym)
    (hE : E (accOf m) = .tok .u :: R) (hK : cs .key = []) :
    TM2.step packProgram (pcfg s (.n (.dsu m t f ov)) [] [] cs E)
      = some (pcfg .accept (.n (.dsu m t f true)) [] [] cs
          (Function.update (Function.update E (accOf m) R) .nscan
            (.tok .u :: Function.update E (accOf m) R .nscan))) := by
  have hu : Function.update cs .key [] = cs := by rw [← hK, Function.update_eq_self]
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE, hK, hu]

theorem nstep_dsu_tag (m : DMode) (t f ov b : Bool) (R : List WSym)
    (hE : E (accOf m) = tagTok b :: R) :
    TM2.step packProgram (pcfg s (.n (.dsu m t f ov)) [] [] cs E)
      = some (pcfg (if cs .key = [] then .accept else .start)
          (.n (.dkr m t (if cs .key = [] ∧ b = t ∧ ov = false then true else f))) [] [] cs
          (Function.update (Function.update E (accOf m) R) .nscan
            (tagTok b :: Function.update E (accOf m) R .nscan))) := by
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  cases b <;> cases t <;> cases ov <;> cases hk : cs .key <;>
    simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux,
        extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE, hk]

theorem nstep_dkr_some (m : DMode) (t f : Bool) (B : List Unit) (hB : cs .bak = () :: B) :
    TM2.step packProgram (pcfg s (.n (.dkr m t f)) [] [] cs E)
      = some (pcfg .start (.n (.dkr m t f)) [] []
          (Function.update (Function.update cs .bak B) .key
            (() :: Function.update cs .bak B .key)) E) := by
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hB]

theorem nstep_dkr_none (m : DMode) (t f : Bool) (hB : cs .bak = []) :
    TM2.step packProgram (pcfg s (.n (.dkr m t f)) [] [] cs E)
      = some (pcfg .accept (.n (.dsc m t f)) [] [] cs E) := by
  have hu : Function.update cs .bak [] = cs := by rw [← hB, Function.update_eq_self]
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hB, hu]

theorem nstep_dap_found_some (m : DMode) (t : Bool) (K : List Unit) (hK : cs .key = () :: K) :
    TM2.step packProgram (pcfg s (.n (.dap m t true)) [] [] cs E)
      = some (pcfg .start (.n (.dap m t true)) [] [] (Function.update cs .key K) E) := by
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hK]

theorem nstep_dap_found_none (m : DMode) (t : Bool) (hK : cs .key = []) :
    TM2.step packProgram (pcfg s (.n (.dap m t true)) [] [] cs E)
      = some (pcfg .start (.n (.dh m)) [] [] cs E) := by
  have hu : Function.update cs .key [] = cs := by rw [← hK, Function.update_eq_self]
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hK, hu]

theorem nstep_dap_new (m : DMode) (t : Bool) :
    TM2.step packProgram (pcfg s (.n (.dap m t false)) [] [] cs E)
      = some (pcfg s (.n (.dau m)) [] [] cs
          (Function.update E (accOf m) (tagTok t :: E (accOf m)))) := by
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg]

theorem nstep_dau_some (m : DMode) (K : List Unit) (hK : cs .key = () :: K) :
    TM2.step packProgram (pcfg s (.n (.dau m)) [] [] cs E)
      = some (pcfg .start (.n (.dau m)) [] [] (Function.update cs .key K)
          (Function.update E (accOf m) (.tok .u :: E (accOf m)))) := by
  cases m <;> (try simp only [srcOf, accOf] at *) <;> rw [step_n] <;>
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hK]

theorem nstep_dau_none_decl (hK : cs .key = []) :
    TM2.step packProgram (pcfg s (.n (.dau .decl)) [] [] cs E)
      = some (pcfg .start (.n (.dh .decl)) [] [] cs
          (Function.update E .nacc (.sep :: .tok .s :: E .nacc))) := by
  rw [step_n]
  have hu : Function.update cs .key [] = cs := by rw [← hK, Function.update_eq_self]
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hK, hu]

theorem nstep_dau_none_tgt (hK : cs .key = []) :
    TM2.step packProgram (pcfg s (.n (.dau .tgt)) [] [] cs E)
      = some (pcfg .start (.n (.dh .tgt)) [] [] (Function.update cs .flag (() :: cs .flag))
          (Function.update E .ntgt (.sep :: .tok .s :: E .ntgt))) := by
  rw [step_n]
  have hu : Function.update cs .key [] = cs := by rw [← hK, Function.update_eq_self]
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hK, hu]

theorem nstep_dend_tgt :
    TM2.step packProgram (pcfg s (.n (.dend .tgt)) [] [] cs E)
      = some (pcfg s (.n .efin) [] [] cs E) := by
  rw [step_n]
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg]

theorem nstep_eh_tag (b : Bool) (R : List WSym) (hE : E .edge = tagTok b :: R) :
    TM2.step packProgram (pcfg s (.n .eh) [] [] cs E)
      = some (pcfg (.got b) (.n .ec1) [] [] cs
          (Function.update (Function.update E .edge R) .nedge
            (tagTok b :: Function.update E .edge R .nedge))) := by
  rw [step_n]
  cases b <;> simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux,
      extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE]

theorem nstep_eh_end (hE : E .edge = []) :
    TM2.step packProgram (pcfg s (.n .eh) [] [] cs E)
      = some (pcfg .reject (.n .efinal) [] [] cs E) := by
  rw [step_n]
  have hu : Function.update E .edge [] = E := by rw [← hE, Function.update_eq_self]
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE, hu]

theorem nstep_ec (l l' : NLbl) (hl : (l = .ec1 ∧ l' = .ec2) ∨ (l = .ec2 ∧ l' = .ecn))
    (R : List WSym) :
    (E .edge = .tok .u :: R → TM2.step packProgram (pcfg s (.n l) [] [] cs E)
      = some (pcfg .start (.n l) [] [] cs
          (Function.update (Function.update E .edge R) .nedge
            (.tok .u :: Function.update E .edge R .nedge)))) ∧
    (E .edge = .tok .s :: R → TM2.step packProgram (pcfg s (.n l) [] [] cs E)
      = some (pcfg .term (.n l') [] [] cs
          (Function.update (Function.update E .edge R) .nedge
            (.tok .s :: Function.update E .edge R .nedge)))) := by
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨fun hE => by rw [step_n]; simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN,
        tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE], fun hE => by rw [step_n]; simp [normStmt, popSym, popCtr, pushCtr, pushRec,
        goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE]⟩

theorem nstep_ecn_u (R : List WSym) (hE : E .edge = .tok .u :: R) :
    TM2.step packProgram (pcfg s (.n .ecn) [] [] cs E)
      = some (pcfg .start (.n .ecn) [] [] cs (Function.update E .edge R)) := by
  rw [step_n]
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE]

theorem nstep_ecn_s (R : List WSym) (hE : E .edge = .tok .s :: R) :
    TM2.step packProgram (pcfg s (.n .ecn) [] [] cs E)
      = some (pcfg .start (.n (.dh .tgt)) [] [] cs (Function.update E .edge R)) := by
  rw [step_n]
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE]

theorem nstep_efin_some (K : List Unit) (hK : cs .flag = () :: K) :
    TM2.step packProgram (pcfg s (.n .efin) [] [] cs E)
      = some (pcfg .start (.n .efin) [] [] (Function.update cs .flag K)
          (Function.update E .nedge (.tok .u :: E .nedge))) := by
  rw [step_n]
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hK]

theorem nstep_efin_none (hK : cs .flag = []) :
    TM2.step packProgram (pcfg s (.n .efin) [] [] cs E)
      = some (pcfg .start (.n .ef1) [] [] cs
          (Function.update E .nedge (.tok .s :: E .nedge))) := by
  rw [step_n]
  have hu : Function.update cs .flag [] = cs := by rw [← hK, Function.update_eq_self]
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hK, hu]

theorem nstep_ef2_tok (x : Tok) (R : List WSym) (hE : E .nfwd = .tok x :: R) :
    TM2.step packProgram (pcfg s (.n .ef2) [] [] cs E)
      = some (pcfg .start (.n .ef2) [] [] cs
          (Function.update (Function.update E .nfwd R) .nedge
            (.tok x :: Function.update E .nfwd R .nedge))) := by
  rw [step_n]
  cases x <;> simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux,
      extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE, stSym]

theorem nstep_ef2_sep (R : List WSym) (hE : E .nfwd = .sep :: R) :
    TM2.step packProgram (pcfg s (.n .ef2) [] [] cs E)
      = some (pcfg .accept (.n .ef2) [] [] cs (Function.update E .nfwd R)) := by
  rw [step_n]
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE]

theorem nstep_ef2_end (hE : E .nfwd = []) :
    TM2.step packProgram (pcfg s (.n .ef2) [] [] cs E)
      = some (pcfg .start (.n .eh) [] [] cs (Function.update E .nedge (.sep :: E .nedge))) := by
  rw [step_n]
  have hu : Function.update E .nfwd [] = E := by rw [← hE, Function.update_eq_self]
  simp [normStmt, popSym, popCtr, pushCtr, pushRec, goN, tagDecide, TM2.stepAux, extStk_update_inr,
    extStk_update_inl, extStk_inr, extStk_inl, stks, upd_ctr, symSt, tagTok, srcOf, accOf, endVal,
        pcfg,
    extCfg, cfg, hE, hu]

end NormSteps

/-! ## The deduplication loop -/

/-- A state, from its tag and its index. -/
def mkSt (t : Bool) (k : Nat) : Nat ⊕ Nat := if t then .inr k else .inl k

/-- A state's tag, as the machine reads it. -/
def tagOf : Nat ⊕ Nat → Bool
  | .inl _ => false
  | .inr _ => true

/-- A state's index. -/
def idxOf : Nat ⊕ Nat → Nat
  | .inl k => k
  | .inr k => k

theorem mkSt_tag_idx (x : Nat ⊕ Nat) : mkSt (tagOf x) (idxOf x) = x := by
  cases x <;> rfl

theorem encState_syms (x : Nat ⊕ Nat) :
    (encState x).map WSym.tok
      = tagTok (tagOf x) :: (List.replicate (idxOf x) (WSym.tok .u) ++ [WSym.tok .s]) := by
  cases x <;> simp [encState, encNat, tagTok, tagOf, idxOf, List.map_replicate]

/-- The rest of the source after a record. -/
def recTail : DMode → List WSym → List WSym
  | .decl, R => .sep :: R
  | .tgt, R => R

theorem drd_loop (m : DMode) (t : Bool) (rest : List WSym) :
    ∀ (k : Nat) (s : St) (cs : Ctr → List Unit) (E : Dst → List WSym),
      E (srcOf m) = List.replicate k (WSym.tok .u) ++ rest →
      RunsTo packProgram k (pcfg s (.n (.drd m t)) [] [] cs E)
        (pcfg (if k = 0 then s else .start) (.n (.drd m t)) [] []
          (Function.update cs .key (List.replicate k () ++ cs .key))
          (Function.update E (srcOf m) rest)) := by
  intro k
  induction k with
  | zero =>
    intro s cs E hE
    simp only [List.replicate_zero, List.nil_append] at hE ⊢
    rw [← hE, Function.update_eq_self, Function.update_eq_self]
    exact RunsTo.refl _ _
  | succ k ih =>
    intro s cs E hE
    have h1 := nstep_drd_u s cs E m t (List.replicate k (WSym.tok .u) ++ rest)
      (by rw [hE]; rfl)
    have h2 := ih .start (Function.update cs .key (() :: cs .key))
      (Function.update E (srcOf m) (List.replicate k (WSym.tok .u) ++ rest))
      (Function.update_self _ _ _)
    rw [Function.update_idem, Function.update_idem, Function.update_self] at h2
    have hc : List.replicate k () ++ () :: cs .key = List.replicate (k + 1) () ++ cs .key := by
      simp [List.replicate_succ']
    rw [hc] at h2
    have hv : (if k = 0 then St.start else St.start) = St.start := by split <;> rfl
    rw [hv] at h2
    exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) h2) (by omega)

/-- **Reading one record**: its tag into the label, its index onto the key counter. -/
theorem read_run (m : DMode) (x : Nat ⊕ Nat) (R : List WSym) (s : St) (cs : Ctr → List Unit)
    (E : Dst → List WSym) (hE : E (srcOf m) = (encState x).map WSym.tok ++ recTail m R) :
    RunsTo packProgram (idxOf x + 2) (pcfg s (.n (.dh m)) [] [] cs E)
      (pcfg .start (.n (.dsc m (tagOf x) false)) [] []
        (Function.update cs .key (List.replicate (idxOf x) () ++ cs .key))
        (Function.update E (srcOf m) R)) := by
  rw [encState_syms, List.cons_append] at hE
  have h1 := nstep_dh_tag s cs E m (tagOf x) _ hE
  have h2 := drd_loop m (tagOf x) (WSym.tok .s :: recTail m R) (idxOf x) (.got (tagOf x)) cs
    (Function.update E (srcOf m) ((List.replicate (idxOf x) (WSym.tok .u) ++ [WSym.tok .s])
      ++ recTail m R)) (by rw [Function.update_self, List.append_assoc]; rfl)
  rw [Function.update_idem] at h2
  have h3 : TM2.step packProgram (pcfg (if idxOf x = 0 then .got (tagOf x) else .start)
      (.n (.drd m (tagOf x))) [] []
      (Function.update cs .key (List.replicate (idxOf x) () ++ cs .key))
      (Function.update E (srcOf m) (WSym.tok .s :: recTail m R)))
      = some (pcfg .start (.n (.dsc m (tagOf x) false)) [] []
        (Function.update cs .key (List.replicate (idxOf x) () ++ cs .key))
        (Function.update E (srcOf m) R)) := by
    cases m with
    | decl =>
      have := nstep_drd_s_decl (if idxOf x = 0 then .got (tagOf x) else .start)
        (Function.update cs .key (List.replicate (idxOf x) () ++ cs .key))
        (Function.update E .decl (WSym.tok .s :: WSym.sep :: R)) (tagOf x) R
        (Function.update_self _ _ _)
      rw [Function.update_idem] at this
      exact this
    | tgt =>
      have := nstep_drd_s_tgt (if idxOf x = 0 then .got (tagOf x) else .start)
        (Function.update cs .key (List.replicate (idxOf x) () ++ cs .key))
        (Function.update E .edge (WSym.tok .s :: R)) (tagOf x) R
        (Function.update_self _ _ _)
      rw [Function.update_idem] at this
      exact this
  exact RunsTo.cast (RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) (RunsTo.one h3))
    (by omega)

theorem ticks_succ (k : Nat) : List.replicate (k + 1) () = () :: List.replicate k () := rfl

/-- The scanned record's index against the key: one `u` per transition. -/
theorem dsu_loop (m : DMode) (t f : Bool) (tail : List WSym) :
    ∀ (i k j : Nat) (ov : Bool) (s : St) (cs : Ctr → List Unit) (E : Dst → List WSym),
      E (accOf m) = List.replicate i (WSym.tok .u) ++ tail → cs .key = List.replicate k () →
      cs .bak = List.replicate j () →
      ∃ s', RunsTo packProgram i (pcfg s (.n (.dsu m t f ov)) [] [] cs E)
        (pcfg s' (.n (.dsu m t f (ov || decide (k < i)))) [] []
          (Function.update (Function.update cs .key (List.replicate (k - i) ())) .bak
            (List.replicate (j + min i k) ()))
          (Function.update (Function.update E (accOf m) tail) .nscan
            (List.replicate i (WSym.tok .u) ++ E .nscan))) := by
  intro i
  induction i with
  | zero =>
    intro k j ov s cs E hE hK hB
    refine ⟨s, ?_⟩
    simp only [List.replicate_zero, List.nil_append, Nat.sub_zero, Nat.zero_min, Nat.add_zero,
      Nat.not_lt_zero, decide_false, Bool.or_false] at hE ⊢
    rw [← hE, ← hK, ← hB, Function.update_eq_self, Function.update_eq_self,
      Function.update_eq_self]
    have : Function.update E .nscan (E .nscan) = E := Function.update_eq_self _ _
    rw [this]
    exact RunsTo.refl _ _
  | succ i ih =>
    intro k j ov s cs E hE hK hB
    have hne : accOf m ≠ .nscan := by cases m <;> decide
    cases k with
    | zero =>
      have h1 := nstep_dsu_none s cs E m t f ov (List.replicate i (WSym.tok .u) ++ tail)
        (by rw [hE]; rfl) hK
      obtain ⟨s', h2⟩ := ih 0 j true .accept cs
        (Function.update (Function.update E (accOf m) (List.replicate i (WSym.tok .u) ++ tail))
          .nscan (WSym.tok .u :: Function.update E (accOf m)
            (List.replicate i (WSym.tok .u) ++ tail) .nscan))
        (by rw [Function.update_of_ne hne, Function.update_self]) hK hB
      refine ⟨s', ?_⟩
      have e1 : Function.update (Function.update (Function.update (Function.update E (accOf m)
          (List.replicate i (WSym.tok .u) ++ tail)) .nscan
          (WSym.tok .u :: Function.update E (accOf m)
            (List.replicate i (WSym.tok .u) ++ tail) .nscan)) (accOf m) tail) .nscan
          (List.replicate i (WSym.tok .u) ++ Function.update (Function.update E (accOf m)
            (List.replicate i (WSym.tok .u) ++ tail)) .nscan
            (WSym.tok .u :: Function.update E (accOf m)
              (List.replicate i (WSym.tok .u) ++ tail) .nscan) .nscan)
          = Function.update (Function.update E (accOf m) tail) .nscan
            (List.replicate (i + 1) (WSym.tok .u) ++ E .nscan) := by
        funext d
        by_cases h1 : d = .nscan
        · subst h1; simp [Function.update_of_ne hne.symm, List.replicate_succ']
        · by_cases h2 : d = accOf m
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [e1] at h2
      have hv : (true || decide (0 < i)) = (ov || decide (0 < i + 1)) := by simp
      rw [hv] at h2
      simp only [Nat.zero_sub, Nat.min_zero, Nat.add_zero] at h2 ⊢
      exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) h2) (by omega)
    | succ k =>
      have h1 := nstep_dsu_some s cs E m t f ov (List.replicate i (WSym.tok .u) ++ tail)
        (List.replicate k ()) (by rw [hE]; rfl) (by rw [hK]; rfl)
      obtain ⟨s', h2⟩ := ih k (j + 1) ov .start
        (Function.update (Function.update cs .key (List.replicate k ())) .bak
          (() :: Function.update cs .key (List.replicate k ()) .bak))
        (Function.update (Function.update E (accOf m) (List.replicate i (WSym.tok .u) ++ tail))
          .nscan (WSym.tok .u :: Function.update E (accOf m)
            (List.replicate i (WSym.tok .u) ++ tail) .nscan))
        (by rw [Function.update_of_ne hne, Function.update_self])
        (by rw [Function.update_of_ne (by decide), Function.update_self])
        (by rw [Function.update_self, Function.update_of_ne (by decide), hB]; rfl)
      refine ⟨s', ?_⟩
      have e1 : Function.update (Function.update (Function.update (Function.update E (accOf m)
          (List.replicate i (WSym.tok .u) ++ tail)) .nscan
          (WSym.tok .u :: Function.update E (accOf m)
            (List.replicate i (WSym.tok .u) ++ tail) .nscan)) (accOf m) tail) .nscan
          (List.replicate i (WSym.tok .u) ++ Function.update (Function.update E (accOf m)
            (List.replicate i (WSym.tok .u) ++ tail)) .nscan
            (WSym.tok .u :: Function.update E (accOf m)
              (List.replicate i (WSym.tok .u) ++ tail) .nscan) .nscan)
          = Function.update (Function.update E (accOf m) tail) .nscan
            (List.replicate (i + 1) (WSym.tok .u) ++ E .nscan) := by
        funext d
        by_cases h1 : d = .nscan
        · subst h1; simp [Function.update_of_ne hne.symm, List.replicate_succ']
        · by_cases h2 : d = accOf m
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [e1] at h2
      have e2 : Function.update (Function.update (Function.update (Function.update cs .key
          (List.replicate k ())) .bak (() :: Function.update cs .key (List.replicate k ()) .bak))
          .key (List.replicate (k - i) ())) .bak (List.replicate (j + 1 + min i k) ())
          = Function.update (Function.update cs .key (List.replicate (k + 1 - (i + 1)) ())) .bak
            (List.replicate (j + min (i + 1) (k + 1)) ()) := by
        have a1 : k + 1 - (i + 1) = k - i := by omega
        have a2 : j + min (i + 1) (k + 1) = j + 1 + min i k := by omega
        rw [a1, a2]
        funext d
        by_cases h1 : d = .bak
        · subst h1; simp
        · by_cases h2 : d = .key
          · subst h2; simp
          · simp [h1, h2]
      rw [e2] at h2
      have hv : (ov || decide (k < i)) = (ov || decide (k + 1 < i + 1)) := by simp
      rw [hv] at h2
      exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) h2) (by omega)

theorem dkr_loop (m : DMode) (t f : Bool) :
    ∀ (j a : Nat) (s : St) (cs : Ctr → List Unit) (E : Dst → List WSym),
      cs .bak = List.replicate j () → cs .key = List.replicate a () →
      RunsTo packProgram (j + 1) (pcfg s (.n (.dkr m t f)) [] [] cs E)
        (pcfg .accept (.n (.dsc m t f)) [] []
          (Function.update (Function.update cs .bak []) .key (List.replicate (a + j) ())) E) := by
  intro j
  induction j with
  | zero =>
    intro a s cs E hB hK
    have e : Function.update (Function.update cs .bak []) .key (List.replicate (a + 0) ()) = cs :=
        by
      funext d
      by_cases h1 : d = .key
      · subst h1; simp [hK]
      · by_cases h2 : d = .bak
        · subst h2; simp [h1, hB]
        · simp [h1, h2]
    rw [e]
    exact RunsTo.one (nstep_dkr_none s cs E m t f hB)
  | succ j ih =>
    intro a s cs E hB hK
    have h1 := nstep_dkr_some s cs E m t f (List.replicate j ()) hB
    have h2 := ih (a + 1) .start
      (Function.update (Function.update cs .bak (List.replicate j ())) .key
        (() :: Function.update cs .bak (List.replicate j ()) .key)) E
      (by rw [Function.update_of_ne (by decide), Function.update_self])
      (by rw [Function.update_self, Function.update_of_ne (by decide), hK]; rfl)
    have e : Function.update (Function.update (Function.update (Function.update cs .bak
        (List.replicate j ())) .key (() :: Function.update cs .bak (List.replicate j ()) .key))
        .bak []) .key (List.replicate (a + 1 + j) ())
        = Function.update (Function.update cs .bak []) .key (List.replicate (a + (j + 1)) ()) := by
      rw [show a + 1 + j = a + (j + 1) by omega]
      funext d
      by_cases h1 : d = .key
      · subst h1; simp
      · by_cases h2 : d = .bak
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [e] at h2
    exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) h2) (by omega)

theorem recSyms_state_rev (y : Nat ⊕ Nat) :
    (recSyms (encState y)).reverse
      = WSym.sep :: WSym.tok .s :: (List.replicate (idxOf y) (WSym.tok .u) ++ [tagTok (tagOf y)])
          := by
  rw [recSyms, encState_syms]
  simp [List.reverse_replicate]

theorem recSyms_state (y : Nat ⊕ Nat) :
    recSyms (encState y)
      = tagTok (tagOf y) :: (List.replicate (idxOf y) (WSym.tok .u) ++ [WSym.tok .s,
          WSym.sep]) := by
  rw [recSyms, encState_syms]
  simp

theorem accOf_ne_nscan (m : DMode) : accOf m ≠ .nscan := by cases m <;> decide

theorem found_iff (y : Nat ⊕ Nat) (t : Bool) (k : Nat) (f : Bool) :
    (if List.replicate (k - idxOf y) () = [] ∧ tagOf y = t ∧ decide (k < idxOf y) = false
      then true else f) = (f || decide (y = mkSt t k)) := by
  obtain ⟨b, i, rfl⟩ : ∃ b i, y = mkSt b i := ⟨tagOf y, idxOf y, (mkSt_tag_idx y).symm⟩
  have hb : tagOf (mkSt b i) = b := by cases b <;> rfl
  have hi : idxOf (mkSt b i) = i := by cases b <;> rfl
  rw [hb, hi]
  have he : (mkSt b i = mkSt t k) ↔ (b = t ∧ i = k) := by
    cases b <;> cases t <;> simp [mkSt]
  simp only [List.replicate_eq_nil_iff, decide_eq_false_iff_not, he]
  by_cases h1 : b = t <;> by_cases h2 : i = k
  · subst h1; subst h2; simp
  · simp only [h2, and_false, decide_false, Bool.or_false]
    split
    · omega
    · rfl
  · simp [h1]
  · simp [h1]

/-- **One accumulated record against the key**: scanned onto the backup, the key restored. -/
theorem scan_rec (m : DMode) (t f : Bool) (y : Nat ⊕ Nat) (k : Nat) (A N : List WSym)
    (s : St) (cs : Ctr → List Unit) (E : Dst → List WSym)
    (hE : E (accOf m) = (recSyms (encState y)).reverse ++ A) (hN : E .nscan = N)
    (hK : cs .key = List.replicate k ()) (hB : cs .bak = []) :
    RunsTo packProgram (idxOf y + min (idxOf y) k + 4) (pcfg s (.n (.dsc m t f)) [] [] cs E)
      (pcfg .accept (.n (.dsc m t (f || decide (y = mkSt t k)))) [] [] cs
        (Function.update (Function.update E (accOf m) A) .nscan (recSyms (encState y) ++ N))) := by
  have hne := accOf_ne_nscan m
  rw [recSyms_state_rev] at hE
  set i := idxOf y
  set b := tagOf y
  have h1 := nstep_dsc_sep s cs E m t f _ hE
  set E1 := Function.update (Function.update E (accOf m)
    (WSym.tok .s :: (List.replicate i (WSym.tok .u) ++ [tagTok b] ++ A))) .nscan
    (WSym.sep :: Function.update E (accOf m)
      (WSym.tok .s :: (List.replicate i (WSym.tok .u) ++ [tagTok b] ++ A)) .nscan) with hE1
  have h2 := nstep_dsc1 .accept cs E1 m t f (List.replicate i (WSym.tok .u) ++ [tagTok b] ++ A)
    (by rw [hE1, Function.update_of_ne hne, Function.update_self])
  set E2 := Function.update (Function.update E1 (accOf m)
    (List.replicate i (WSym.tok .u) ++ [tagTok b] ++ A)) .nscan
    (WSym.tok .s :: Function.update E1 (accOf m)
      (List.replicate i (WSym.tok .u) ++ [tagTok b] ++ A) .nscan) with hE2
  obtain ⟨s3, h3⟩ := dsu_loop m t f (tagTok b :: A) i k 0 false .term cs E2
    (by rw [hE2, Function.update_of_ne hne, Function.update_self]; simp) hK
    (by rw [hB]; rfl)
  set cs3 := Function.update (Function.update cs .key (List.replicate (k - i) ())) .bak
    (List.replicate (0 + min i k) ()) with hcs3
  set E3 := Function.update (Function.update E2 (accOf m) (tagTok b :: A)) .nscan
    (List.replicate i (WSym.tok .u) ++ E2 .nscan) with hE3
  have h4 := nstep_dsu_tag s3 cs3 E3 m t f (false || decide (k < i)) b A
    (by rw [hE3, Function.update_of_ne hne, Function.update_self])
  have hk3 : cs3 .key = List.replicate (k - i) () := by
    rw [hcs3, Function.update_of_ne (by decide), Function.update_self]
  have hb3 : cs3 .bak = List.replicate (min i k) () := by
    rw [hcs3, Function.update_self]; simp
  rw [hk3] at h4
  have h5 := dkr_loop m t (if List.replicate (k - i) () = [] ∧ b = t ∧
      (false || decide (k < i)) = false then true else f) (min i k) (k - i)
    (if List.replicate (k - i) () = [] then .accept else .start) cs3
    (Function.update (Function.update E3 (accOf m) A) .nscan
      (tagTok b :: Function.update E3 (accOf m) A .nscan)) hb3 hk3
  have ecs : Function.update (Function.update cs3 .bak []) .key
      (List.replicate (k - i + min i k) ()) = cs := by
    have hm : k - i + min i k = k := by
      rcases Nat.le_total i k with h | h
      · rw [Nat.min_eq_left h]; omega
      · rw [Nat.min_eq_right h]; omega
    rw [hm]
    funext d
    by_cases h1 : d = .key
    · subst h1; simp [hK]
    · by_cases h2 : d = .bak
      · subst h2; simp [hcs3, h1, hB]
      · simp [hcs3, h1, h2]
  rw [ecs] at h5
  have hf : (if List.replicate (k - i) () = [] ∧ b = t ∧ (false || decide (k < i)) = false
      then true else f) = (f || decide (y = mkSt t k)) := by
    simpa using found_iff y t k f
  rw [hf] at h4 h5
  have eE : Function.update (Function.update E3 (accOf m) A) .nscan
      (tagTok b :: Function.update E3 (accOf m) A .nscan)
      = Function.update (Function.update E (accOf m) A) .nscan (recSyms (encState y) ++ N) := by
    rw [recSyms_state]
    funext d
    by_cases h1 : d = .nscan
    · subst h1; simp [hE3, hE2, hE1, Function.update_of_ne hne.symm, hN]; exact ⟨rfl, rfl⟩
    · by_cases h2 : d = accOf m
      · subst h2; simp [h1]
      · simp [hE3, hE2, hE1, h1, h2]
  rw [eE] at h4 h5
  have r := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.one h1)
    (RunsTo.one h2)) h3) (RunsTo.one h4)) h5
  exact RunsTo.cast r (by omega)

theorem stateStore_append (L : List (Nat ⊕ Nat)) (y : Nat ⊕ Nat) :
    stateStore (L ++ [y]) = stateStore L ++ recSyms (encState y) := by
  simp [stateStore, storeSyms]

theorem length_recSyms_state (y : Nat ⊕ Nat) : (recSyms (encState y)).length = idxOf y + 3 := by
  rw [recSyms_state]; simp

theorem stateStore_nil' : stateStore [] = [] := rfl

/-- **The membership scan**: every accumulated record against the key, the accumulator moved
onto the backup, the key intact. -/
theorem scan_run (m : DMode) (t : Bool) (k : Nat) (cs : Ctr → List Unit)
    (hK : cs .key = List.replicate k ()) (hB : cs .bak = []) (L : List (Nat ⊕ Nat)) :
    ∀ (f : Bool) (N : List WSym) (s : St) (E : Dst → List WSym),
      E (accOf m) = (stateStore L).reverse → E .nscan = N →
      ∃ j, j ≤ 2 * (stateStore L).length + 1 ∧
        RunsTo packProgram j (pcfg s (.n (.dsc m t f)) [] [] cs E)
          (pcfg .reject (.n (.dre m t (f || decide (mkSt t k ∈ L)))) [] [] cs
            (Function.update (Function.update E (accOf m) []) .nscan (stateStore L ++ N))) := by
  induction L using List.reverseRecOn with
  | nil =>
    intro f N s E hE hN
    rw [stateStore_nil'] at hE ⊢
    refine ⟨1, by simp, ?_⟩
    have e : Function.update (Function.update E (accOf m) []) .nscan ([] ++ N) = E := by
      funext d
      by_cases h1 : d = .nscan
      · subst h1; simp [hN]
      · by_cases h2 : d = accOf m
        · subst h2; simp [h1, hE]
        · simp [h1, h2]
    rw [e]
    simpa using RunsTo.one (nstep_dsc_end s cs E m t f (by simpa using hE))
  | append_singleton init y ih =>
    intro f N s E hE hN
    rw [stateStore_append, List.reverse_append] at hE
    have h1 := scan_rec m t f y k (stateStore init).reverse N s cs E hE hN hK hB
    obtain ⟨j, hj, h2⟩ := ih (f || decide (y = mkSt t k)) (recSyms (encState y) ++ N) .accept
      (Function.update (Function.update E (accOf m) (stateStore init).reverse) .nscan
        (recSyms (encState y) ++ N))
      (by rw [Function.update_of_ne (accOf_ne_nscan m), Function.update_self])
      (Function.update_self _ _ _)
    have ef : ((f || decide (y = mkSt t k)) || decide (mkSt t k ∈ init))
        = (f || decide (mkSt t k ∈ init ++ [y])) := by
      by_cases h₁ : mkSt t k ∈ init <;> by_cases h₂ : y = mkSt t k <;>
        simp [h₁, h₂, eq_comm]
    have eE : Function.update (Function.update (Function.update (Function.update E (accOf m)
        (stateStore init).reverse) .nscan (recSyms (encState y) ++ N)) (accOf m) []) .nscan
        (stateStore init ++ (recSyms (encState y) ++ N))
        = Function.update (Function.update E (accOf m) []) .nscan
          (stateStore (init ++ [y]) ++ N) := by
      rw [stateStore_append, List.append_assoc]
      funext d
      by_cases h1 : d = .nscan
      · subst h1; simp
      · by_cases h2 : d = accOf m
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [ef, eE] at h2
    refine ⟨_, ?_, RunsTo.trans h1 h2⟩
    rw [stateStore_append, List.length_append, length_recSyms_state]
    have := Nat.min_le_left (idxOf y) k
    omega

theorem step_xfer_var (src dst : Dst) (self : PLbl) (fin : TM2.Stmt palph PLbl St)
    (hM : packProgram self = xferStmt src dst self fin) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg s self bs o cs E) = TM2.step packProgram (pcfg .start self bs o cs
        E) := by
  show some (TM2.stepAux (packProgram self) _ _) = some (TM2.stepAux (packProgram self) _ _)
  rw [hM]
  rfl

/-- **A whole transfer, from any state**: the source reversed onto the destination, then the
finishing statement. -/
theorem xfer_full (src dst : Dst) (self : PLbl) (fin : TM2.Stmt palph PLbl St)
    (hM : packProgram self = xferStmt src dst self fin) (hsd : src ≠ dst) (s : St)
    (cs : Ctr → List Unit) (xs : List WSym) (E : Dst → List WSym) (hp : ∀ x ∈ xs, Plain x)
    (hE : E src = xs) :
    RunsTo packProgram (xs.length + 1) (pcfg s self [] [] cs E)
      (TM2.stepAux fin .reject (extStk (stks [] [] cs)
        (Function.update (Function.update E src []) dst (xs.reverse ++ E dst)))) := by
  cases xs with
  | nil =>
    have h := step_xfer_end src dst self fin hM [] [] cs E hE
    rw [← step_xfer_var src dst self fin hM s] at h
    have e : Function.update (Function.update E src []) dst ([].reverse ++ E dst) = E := by
      rw [List.reverse_nil, List.nil_append, ← hE, Function.update_eq_self,
        Function.update_eq_self]
    rw [e]
    exact RunsTo.one h
  | cons x xs =>
    have h1 := step_xfer src dst self fin hM hsd x (hp x (by simp)) xs [] [] cs E hE
    rw [← step_xfer_var src dst self fin hM s] at h1
    have hE1 : (Function.update (Function.update E src xs) dst (x :: E dst)) src = xs := by
      rw [Function.update_of_ne hsd, Function.update_self]
    have h2 := xfer_run src dst self fin hM hsd [] [] cs xs _ (fun y hy => hp y (by simp [hy])) hE1
    rw [Function.update_self, update_two E src dst hsd] at h2
    have e : xs.reverse ++ x :: E dst = (x :: xs).reverse ++ E dst := by simp
    rw [e] at h2
    have h3 := step_xfer_end src dst self fin hM [] [] cs
      (Function.update (Function.update E src []) dst ((x :: xs).reverse ++ E dst))
      (by rw [Function.update_of_ne hsd, Function.update_self])
    exact RunsTo.cast (RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) (RunsTo.one h3))
      (by simp; omega)

theorem stateStore_plain (L : List (Nat ⊕ Nat)) : ∀ x ∈ stateStore L, Plain x :=
  storeSyms_plain _

/-- **Putting the accumulator back**, in its order. -/
theorem restore_run (m : DMode) (t f : Bool) (L : List (Nat ⊕ Nat)) (cs : Ctr → List Unit)
    (E : Dst → List WSym) (hN : E .nscan = stateStore L) (hA : E (accOf m) = []) :
    RunsTo packProgram ((stateStore L).length + 1) (pcfg .reject (.n (.dre m t f)) [] [] cs E)
      (pcfg .reject (.n (.dap m t f)) [] [] cs
        (Function.update (Function.update E .nscan []) (accOf m) (stateStore L).reverse)) := by
  have hne : Dst.nscan ≠ accOf m := (accOf_ne_nscan m).symm
  have h1 := xfer_full .nscan (accOf m) (.n (.dre m t f)) (goN (.dap m t f)) rfl hne .reject cs
    (stateStore L) E (stateStore_plain L) hN
  rw [hA, List.append_nil] at h1
  exact h1

theorem dau_loop (m : DMode) :
    ∀ (k : Nat) (s : St) (cs : Ctr → List Unit) (E : Dst → List WSym),
      cs .key = List.replicate k () →
      ∃ s', RunsTo packProgram k (pcfg s (.n (.dau m)) [] [] cs E)
        (pcfg s' (.n (.dau m)) [] [] (Function.update cs .key [])
          (Function.update E (accOf m) (List.replicate k (WSym.tok .u) ++ E (accOf m)))) := by
  intro k
  induction k with
  | zero =>
    intro s cs E hK
    refine ⟨s, ?_⟩
    simp only [List.replicate_zero, List.nil_append] at hK ⊢
    rw [← hK, Function.update_eq_self, Function.update_eq_self]
    exact RunsTo.refl _ _
  | succ k ih =>
    intro s cs E hK
    have h1 := nstep_dau_some s cs E m (List.replicate k ()) hK
    obtain ⟨s', h2⟩ := ih .start (Function.update cs .key (List.replicate k ()))
      (Function.update E (accOf m) (WSym.tok .u :: E (accOf m))) (Function.update_self _ _ _)
    refine ⟨s', ?_⟩
    rw [Function.update_idem, Function.update_idem, Function.update_self] at h2
    have e : List.replicate k (WSym.tok .u) ++ WSym.tok .u :: E (accOf m)
        = List.replicate (k + 1) (WSym.tok .u) ++ E (accOf m) := by
      simp [List.replicate_succ']
    rw [e] at h2
    exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) h2) (by omega)

theorem dap_drop (m : DMode) (t : Bool) :
    ∀ (k : Nat) (s : St) (cs : Ctr → List Unit) (E : Dst → List WSym),
      cs .key = List.replicate k () →
      RunsTo packProgram (k + 1) (pcfg s (.n (.dap m t true)) [] [] cs E)
        (pcfg .start (.n (.dh m)) [] [] (Function.update cs .key []) E) := by
  intro k
  induction k with
  | zero =>
    intro s cs E hK
    simp only [List.replicate_zero] at hK
    have e : Function.update cs .key [] = cs := by rw [← hK]; exact Function.update_eq_self _ _
    rw [e]
    exact RunsTo.one (nstep_dap_found_none s cs E m t hK)
  | succ k ih =>
    intro s cs E hK
    have h1 := nstep_dap_found_some s cs E m t (List.replicate k ()) hK
    have h2 := ih .start (Function.update cs .key (List.replicate k ())) E
      (Function.update_self _ _ _)
    rw [Function.update_idem] at h2
    exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) h2) (by omega)

/-- The counters after an append: the key spent, and for an edge's obligations one more tick of
the count. -/
def appCtr (m : DMode) (cs : Ctr → List Unit) : Ctr → List Unit :=
  match m with
  | .decl => Function.update cs .key []
  | .tgt => Function.update (Function.update cs .key []) .flag (() :: cs .flag)

/-- **Appending a record not found**: its tag, its index off the key, its terminator and the
record separator; for an edge's obligations, one tick of the new count. -/
theorem append_run (m : DMode) (t : Bool) (k : Nat) (s : St) (cs : Ctr → List Unit)
    (E : Dst → List WSym) (hK : cs .key = List.replicate k ()) :
    RunsTo packProgram (k + 2) (pcfg s (.n (.dap m t false)) [] [] cs E)
      (pcfg .start (.n (.dh m)) [] [] (appCtr m cs)
        (Function.update E (accOf m)
          ((recSyms (encState (mkSt t k))).reverse ++ E (accOf m)))) := by
  have h1 := nstep_dap_new s cs E m t
  obtain ⟨s', h2⟩ := dau_loop m k s cs
    (Function.update E (accOf m) (tagTok t :: E (accOf m))) hK
  rw [Function.update_idem, Function.update_self] at h2
  have hrev : (recSyms (encState (mkSt t k))).reverse
      = WSym.sep :: WSym.tok .s :: (List.replicate k (WSym.tok .u) ++ [tagTok t]) := by
    rw [recSyms_state_rev]; cases t <;> rfl
  cases m with
  | decl =>
    have h3 := nstep_dau_none_decl s' (Function.update cs .key [])
      (Function.update E .nacc (List.replicate k (WSym.tok .u) ++ tagTok t :: E .nacc))
      (Function.update_self _ _ _)
    rw [Function.update_idem, Function.update_self] at h3
    simp only [accOf] at h2 ⊢
    rw [hrev]
    have e : WSym.sep :: WSym.tok .s :: (List.replicate k (WSym.tok .u) ++ tagTok t :: E .nacc)
        = WSym.sep :: WSym.tok .s :: (List.replicate k (WSym.tok .u) ++ [tagTok t]) ++ E .nacc := by
      simp
    rw [e] at h3
    exact RunsTo.cast (RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) (RunsTo.one h3)) (by omega)
  | tgt =>
    have h3 := nstep_dau_none_tgt s' (Function.update cs .key [])
      (Function.update E .ntgt (List.replicate k (WSym.tok .u) ++ tagTok t :: E .ntgt))
      (Function.update_self _ _ _)
    rw [Function.update_idem, Function.update_self,
      Function.update_of_ne (by decide : Ctr.flag ≠ Ctr.key)] at h3
    simp only [accOf] at h2 ⊢
    rw [hrev]
    have e : WSym.sep :: WSym.tok .s :: (List.replicate k (WSym.tok .u) ++ tagTok t :: E .ntgt)
        = WSym.sep :: WSym.tok .s :: (List.replicate k (WSym.tok .u) ++ [tagTok t]) ++ E .ntgt := by
      simp
    rw [e] at h3
    exact RunsTo.cast (RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) (RunsTo.one h3)) (by omega)

/-- One step of first-occurrence deduplication. -/
def ddStep (L : List (Nat ⊕ Nat)) (x : Nat ⊕ Nat) : List (Nat ⊕ Nat) :=
  if x ∈ L then L else L ++ [x]

theorem declDedup_eq_foldl (xs : List (Nat ⊕ Nat)) :
    Normalize.declDedup xs = xs.foldl ddStep [] := by
  simp only [Normalize.declDedup]
  congr
  funext acc x
  by_cases h : x ∈ acc <;> simp [ddStep, h]

/-- The obligation count after one step. -/
def ctrAfter (m : DMode) (cs : Ctr → List Unit) (L' : List (Nat ⊕ Nat)) : Ctr → List Unit :=
  match m with
  | .decl => cs
  | .tgt => Function.update cs .flag (List.replicate L'.length ())

theorem srcOf_ne_accOf (m : DMode) : srcOf m ≠ accOf m := by cases m <;> decide
theorem srcOf_ne_nscan (m : DMode) : srcOf m ≠ .nscan := by cases m <;> decide

/-- **One record deduplicated**: read, scanned against the accumulator, the accumulator put back,
and the record dropped or appended. -/
theorem dedup_step (m : DMode) (x : Nat ⊕ Nat) (L : List (Nat ⊕ Nat)) (R : List WSym) (s : St)
    (cs : Ctr → List Unit) (E : Dst → List WSym)
    (hsrc : E (srcOf m) = (encState x).map WSym.tok ++ recTail m R)
    (hacc : E (accOf m) = (stateStore L).reverse) (hscan : E .nscan = [])
    (hK : cs .key = []) (hB : cs .bak = []) (hF : m = .tgt → cs .flag = List.replicate L.length
        ()) :
    ∃ j, j ≤ 3 * (stateStore L).length + 3 * (idxOf x + 3) ∧
      RunsTo packProgram j (pcfg s (.n (.dh m)) [] [] cs E)
        (pcfg .start (.n (.dh m)) [] [] (ctrAfter m cs (ddStep L x))
          (Function.update (Function.update E (srcOf m) R) (accOf m)
            (stateStore (ddStep L x)).reverse)) := by
  have hsa := srcOf_ne_accOf m
  have hsn := srcOf_ne_nscan m
  have han := accOf_ne_nscan m
  have r1 := read_run m x R s cs E hsrc
  rw [hK, List.append_nil] at r1
  set cs1 := Function.update cs .key (List.replicate (idxOf x) ()) with hcs1
  set E1 := Function.update E (srcOf m) R with hE1
  obtain ⟨j2, hj2, r2⟩ := scan_run m (tagOf x) (idxOf x) cs1
    (by rw [hcs1, Function.update_self])
    (by rw [hcs1, Function.update_of_ne (by decide), hB]) L false [] .start E1
    (by rw [hE1, Function.update_of_ne hsa.symm, hacc])
    (by rw [hE1, Function.update_of_ne hsn.symm, hscan])
  rw [mkSt_tag_idx, Bool.false_or, List.append_nil] at r2
  set E2 := Function.update (Function.update E1 (accOf m) []) .nscan (stateStore L) with hE2
  have r3 := restore_run m (tagOf x) (decide (x ∈ L)) L cs1 E2
    (by rw [hE2, Function.update_self]) (by rw [hE2, Function.update_of_ne han,
        Function.update_self])
  set E3 := Function.update (Function.update E2 .nscan []) (accOf m) (stateStore L).reverse
    with hE3
  by_cases hx : x ∈ L
  · have hd : decide (x ∈ L) = true := decide_eq_true hx
    rw [hd] at r2 r3
    have r4 := dap_drop m (tagOf x) (idxOf x) .reject cs1 E3 (by rw [hcs1, Function.update_self])
    have ec : Function.update cs1 .key [] = ctrAfter m cs (ddStep L x) := by
      have e0 : Function.update cs1 .key [] = cs := by
        rw [hcs1, Function.update_idem, ← hK, Function.update_eq_self]
      rw [e0]
      cases m with
      | decl => rfl
      | tgt =>
        simp only [ctrAfter, ddStep, hx, ↓reduceIte]
        rw [← hF rfl, Function.update_eq_self]
    have eE : E3 = Function.update (Function.update E (srcOf m) R) (accOf m)
        (stateStore (ddStep L x)).reverse := by
      simp only [hE3, hE2, hE1, ddStep, hx, ↓reduceIte]
      funext d
      by_cases h1 : d = accOf m
      · subst h1; simp
      · by_cases h2 : d = .nscan
        · subst h2; simp [h1, hscan, hsn.symm]
        · simp [h1, h2]
    rw [eE] at r3 r4
    rw [ec] at r4
    refine ⟨_, ?_, RunsTo.trans (RunsTo.trans (RunsTo.trans r1 r2) r3) r4⟩
    omega
  · have hd : decide (x ∈ L) = false := decide_eq_false hx
    rw [hd] at r2 r3
    have r4 := append_run m (tagOf x) (idxOf x) .reject cs1 E3 (by rw [hcs1, Function.update_self])
    rw [mkSt_tag_idx] at r4
    have ec : appCtr m cs1 = ctrAfter m cs (ddStep L x) := by
      have e0 : Function.update cs1 .key [] = cs := by
        rw [hcs1, Function.update_idem, ← hK, Function.update_eq_self]
      cases m with
      | decl => exact e0
      | tgt =>
        simp only [appCtr]
        rw [e0]
        simp only [ctrAfter, ddStep, hx, ↓reduceIte, List.length_append, List.length_singleton]
        rw [hcs1, Function.update_of_ne (by decide : Ctr.flag ≠ Ctr.key), hF rfl]
        rfl
    have eE : Function.update E3 (accOf m) ((recSyms (encState x)).reverse ++ E3 (accOf m))
        = Function.update (Function.update E (srcOf m) R) (accOf m)
          (stateStore (ddStep L x)).reverse := by
      simp only [hE3, hE2, hE1, ddStep, hx, ↓reduceIte, stateStore_append, List.reverse_append]
      funext d
      by_cases h1 : d = accOf m
      · subst h1; simp
      · by_cases h2 : d = .nscan
        · subst h2; simp [h1, hscan, hsn.symm]
        · simp [h1, h2]
    rw [ec, eE] at r4
    refine ⟨_, ?_, RunsTo.trans (RunsTo.trans (RunsTo.trans r1 r2) r3) r4⟩
    omega

/-- A deduplication's source: the declaration records, or one edge's obligation records up to
the edge's separator. -/
def srcList : DMode → List (Nat ⊕ Nat) → List WSym → List WSym
  | .decl, xs, R => stateStore xs ++ R
  | .tgt, xs, R => (xs.flatMap encState).map WSym.tok ++ WSym.sep :: R

theorem srcList_cons (m : DMode) (x : Nat ⊕ Nat) (xs : List (Nat ⊕ Nat)) (R : List WSym) :
    srcList m (x :: xs) R = (encState x).map WSym.tok ++ recTail m (srcList m xs R) := by
  cases m
  · simp [srcList, recTail, stateStore_cons]
  · simp [srcList, recTail]

theorem ctrAfter_idem (m : DMode) (cs : Ctr → List Unit) (A B : List (Nat ⊕ Nat)) :
    ctrAfter m (ctrAfter m cs A) B = ctrAfter m cs B := by
  cases m
  · rfl
  · simp [ctrAfter, Function.update_idem]

theorem stateStore_ddStep_le (L : List (Nat ⊕ Nat)) (x : Nat ⊕ Nat) :
    (stateStore (ddStep L x)).length ≤ (stateStore L).length + (recSyms (encState x)).length := by
  unfold ddStep
  split
  · omega
  · rw [stateStore_append, List.length_append]

/-- **The deduplication loop**: every record of the list, each against the accumulator so far. -/
theorem dedup_loop (m : DMode) (R : List WSym) (B : Nat) :
    ∀ (xs L : List (Nat ⊕ Nat)) (s : St) (cs : Ctr → List Unit) (E : Dst → List WSym),
      E (srcOf m) = srcList m xs R → E (accOf m) = (stateStore L).reverse → E .nscan = [] →
      cs .key = [] → cs .bak = [] → (m = .tgt → cs .flag = List.replicate L.length ()) →
      (stateStore L).length + (stateStore xs).length ≤ B →
      ∃ j s', j ≤ xs.length * (3 * B) ∧
        RunsTo packProgram j (pcfg s (.n (.dh m)) [] [] cs E)
          (pcfg s' (.n (.dh m)) [] [] (ctrAfter m cs (xs.foldl ddStep L))
            (Function.update (Function.update E (srcOf m) (srcList m [] R)) (accOf m)
              (stateStore (xs.foldl ddStep L)).reverse)) := by
  intro xs
  induction xs with
  | nil =>
    intro L s cs E hsrc hacc _ _ _ hF _
    refine ⟨0, s, Nat.zero_le _, ?_⟩
    have ec : ctrAfter m cs ([].foldl ddStep L) = cs := by
      cases m
      · rfl
      · simp only [ctrAfter, List.foldl_nil]; rw [← hF rfl, Function.update_eq_self]
    rw [ec, List.foldl_nil, ← hsrc, ← hacc, Function.update_eq_self, Function.update_eq_self]
    exact RunsTo.refl _ _
  | cons x xs ih =>
    intro L s cs E hsrc hacc hscan hK hB hF hsz
    rw [srcList_cons] at hsrc
    obtain ⟨j1, hj1, r1⟩ := dedup_step m x L (srcList m xs R) s cs E hsrc hacc hscan hK hB hF
    have hsa := srcOf_ne_accOf m
    have hsn := srcOf_ne_nscan m
    have han := accOf_ne_nscan m
    have hsz' : (stateStore L).length + (stateStore (x :: xs)).length ≤ B := hsz
    rw [stateStore_cons, List.length_append, List.length_cons, List.length_map] at hsz'
    have hlen : (encState x).length = idxOf x + 2 := by
      cases x <;> simp [encState, encNat, idxOf]
    obtain ⟨j2, s', hj2, r2⟩ := ih (ddStep L x) .start (ctrAfter m cs (ddStep L x))
      (Function.update (Function.update E (srcOf m) (srcList m xs R)) (accOf m)
        (stateStore (ddStep L x)).reverse)
      (by rw [Function.update_of_ne hsa, Function.update_self])
      (by rw [Function.update_self])
      (by rw [Function.update_of_ne han.symm, Function.update_of_ne hsn.symm, hscan])
      (by cases m <;> simp [ctrAfter, hK])
      (by cases m <;> simp [ctrAfter, hB])
      (by intro h; subst h; simp [ctrAfter])
      (by
        have := stateStore_ddStep_le L x
        rw [length_recSyms_state] at this
        omega)
    rw [ctrAfter_idem] at r2
    have eE : Function.update (Function.update (Function.update (Function.update E (srcOf m)
        (srcList m xs R)) (accOf m) (stateStore (ddStep L x)).reverse) (srcOf m) (srcList m [] R))
        (accOf m) (stateStore (xs.foldl ddStep (ddStep L x))).reverse
        = Function.update (Function.update E (srcOf m) (srcList m [] R)) (accOf m)
          (stateStore ((x :: xs).foldl ddStep L)).reverse := by
      rw [List.foldl_cons]
      funext d
      by_cases h1 : d = accOf m
      · subst h1; simp
      · by_cases h2 : d = srcOf m
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [eE] at r2
    refine ⟨_, s', ?_, RunsTo.trans r1 r2⟩
    have : (stateStore L).length + (idxOf x + 3) ≤ B := by omega
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! ## The edges, normalized one at a time -/

theorem ec_loop (l l' : NLbl) (hl : (l = .ec1 ∧ l' = .ec2) ∨ (l = .ec2 ∧ l' = .ecn))
    (rest : List WSym) :
    ∀ (i : Nat) (s : St) (cs : Ctr → List Unit) (E : Dst → List WSym),
      E .edge = List.replicate i (WSym.tok .u) ++ WSym.tok .s :: rest →
      RunsTo packProgram (i + 1) (pcfg s (.n l) [] [] cs E)
        (pcfg .term (.n l') [] [] cs (Function.update (Function.update E .edge rest) .nedge
          (WSym.tok .s :: (List.replicate i (WSym.tok .u) ++ E .nedge)))) := by
  intro i
  induction i with
  | zero =>
    intro s cs E hE
    have h := (nstep_ec s cs E l l' hl rest).2 (by simpa using hE)
    rw [Function.update_of_ne (by decide : Dst.nedge ≠ Dst.edge)] at h
    simpa using RunsTo.one h
  | succ i ih =>
    intro s cs E hE
    have h1 := (nstep_ec s cs E l l' hl (List.replicate i (WSym.tok .u) ++ WSym.tok .s :: rest)).1
      (by rw [hE]; rfl)
    have h2 := ih .start cs (Function.update (Function.update E .edge
      (List.replicate i (WSym.tok .u) ++ WSym.tok .s :: rest)) .nedge
      (WSym.tok .u :: Function.update E .edge
        (List.replicate i (WSym.tok .u) ++ WSym.tok .s :: rest) .nedge))
      (by rw [Function.update_of_ne (by decide), Function.update_self])
    have e : Function.update (Function.update (Function.update (Function.update E .edge
        (List.replicate i (WSym.tok .u) ++ WSym.tok .s :: rest)) .nedge
        (WSym.tok .u :: Function.update E .edge
          (List.replicate i (WSym.tok .u) ++ WSym.tok .s :: rest) .nedge)) .edge rest) .nedge
        (WSym.tok .s :: (List.replicate i (WSym.tok .u) ++ Function.update (Function.update E .edge
          (List.replicate i (WSym.tok .u) ++ WSym.tok .s :: rest)) .nedge
          (WSym.tok .u :: Function.update E .edge
            (List.replicate i (WSym.tok .u) ++ WSym.tok .s :: rest) .nedge) .nedge))
        = Function.update (Function.update E .edge rest) .nedge
          (WSym.tok .s :: (List.replicate (i + 1) (WSym.tok .u) ++ E .nedge)) := by
      funext d
      by_cases h1 : d = .nedge
      · subst h1; simp [List.replicate_succ']
      · by_cases h2 : d = .edge
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [e] at h2
    exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) h2) (by omega)

theorem ecn_loop (rest : List WSym) :
    ∀ (k : Nat) (s : St) (cs : Ctr → List Unit) (E : Dst → List WSym),
      E .edge = List.replicate k (WSym.tok .u) ++ WSym.tok .s :: rest →
      RunsTo packProgram (k + 1) (pcfg s (.n .ecn) [] [] cs E)
        (pcfg .start (.n (.dh .tgt)) [] [] cs (Function.update E .edge rest)) := by
  intro k
  induction k with
  | zero =>
    intro s cs E hE
    exact RunsTo.one (nstep_ecn_s s cs E rest (by simpa using hE))
  | succ k ih =>
    intro s cs E hE
    have h1 := nstep_ecn_u s cs E (List.replicate k (WSym.tok .u) ++ WSym.tok .s :: rest)
      (by rw [hE]; rfl)
    have h2 := ih .start cs (Function.update E .edge
      (List.replicate k (WSym.tok .u) ++ WSym.tok .s :: rest)) (Function.update_self _ _ _)
    rw [Function.update_idem] at h2
    exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) h2) (by omega)

theorem efin_loop :
    ∀ (k : Nat) (s : St) (cs : Ctr → List Unit) (E : Dst → List WSym),
      cs .flag = List.replicate k () →
      RunsTo packProgram (k + 1) (pcfg s (.n .efin) [] [] cs E)
        (pcfg .start (.n .ef1) [] [] (Function.update cs .flag [])
          (Function.update E .nedge (WSym.tok .s :: (List.replicate k (WSym.tok .u) ++ E
              .nedge)))) := by
  intro k
  induction k with
  | zero =>
    intro s cs E hK
    simp only [List.replicate_zero] at hK
    have e : Function.update cs .flag [] = cs := by rw [← hK]; exact Function.update_eq_self _ _
    rw [e]
    simpa using RunsTo.one (nstep_efin_none s cs E hK)
  | succ k ih =>
    intro s cs E hK
    have h1 := nstep_efin_some s cs E (List.replicate k ()) hK
    have h2 := ih .start (Function.update cs .flag (List.replicate k ()))
      (Function.update E .nedge (WSym.tok .u :: E .nedge)) (Function.update_self _ _ _)
    rw [Function.update_idem, Function.update_idem, Function.update_self] at h2
    have e : WSym.tok .s :: (List.replicate k (WSym.tok .u) ++ WSym.tok .u :: E .nedge)
        = WSym.tok .s :: (List.replicate (k + 1) (WSym.tok .u) ++ E .nedge) := by
      simp [List.replicate_succ']
    rw [e] at h2
    exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) h2) (by omega)

/-- The tokens of a list, separators dropped. -/
def dropSeps : List WSym → List WSym := List.filter fun x => x != WSym.sep

theorem ef2_loop :
    ∀ (xs : List WSym) (s : St) (cs : Ctr → List Unit) (E : Dst → List WSym),
      (∀ x ∈ xs, Plain x) → E .nfwd = xs →
      ∃ s', RunsTo packProgram xs.length (pcfg s (.n .ef2) [] [] cs E)
        (pcfg s' (.n .ef2) [] [] cs (Function.update (Function.update E .nfwd []) .nedge
          ((dropSeps xs).reverse ++ E .nedge))) := by
  intro xs
  induction xs with
  | nil =>
    intro s cs E _ hE
    refine ⟨s, ?_⟩
    simp only [dropSeps, List.filter_nil, List.reverse_nil, List.nil_append, List.length_nil]
    rw [← hE, Function.update_eq_self, Function.update_eq_self]
    exact RunsTo.refl _ _
  | cons x xs ih =>
    intro s cs E hp hE
    obtain ⟨t, rfl | rfl⟩ := hp x (by simp)
    · have h1 := nstep_ef2_tok s cs E t xs hE
      obtain ⟨s', h2⟩ := ih .start cs (Function.update (Function.update E .nfwd xs) .nedge
          (WSym.tok t :: Function.update E .nfwd xs .nedge)) (fun y hy => hp y (by simp [hy]))
        (by rw [Function.update_of_ne (by decide), Function.update_self])
      refine ⟨s', ?_⟩
      have e : Function.update (Function.update (Function.update (Function.update E .nfwd xs)
          .nedge (WSym.tok t :: Function.update E .nfwd xs .nedge)) .nfwd []) .nedge
          ((dropSeps xs).reverse ++ Function.update (Function.update E .nfwd xs) .nedge
            (WSym.tok t :: Function.update E .nfwd xs .nedge) .nedge)
          = Function.update (Function.update E .nfwd []) .nedge
            ((dropSeps (WSym.tok t :: xs)).reverse ++ E .nedge) := by
        funext d
        by_cases h1 : d = .nedge
        · subst h1; simp [dropSeps]
        · by_cases h2 : d = .nfwd
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [e] at h2
      exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) h2) (by simp; omega)
    · have h1 := nstep_ef2_sep s cs E xs hE
      obtain ⟨s', h2⟩ := ih .accept cs (Function.update E .nfwd xs)
        (fun y hy => hp y (by simp [hy])) (Function.update_self _ _ _)
      refine ⟨s', ?_⟩
      have e : Function.update (Function.update (Function.update E .nfwd xs) .nfwd []) .nedge
          ((dropSeps xs).reverse ++ Function.update E .nfwd xs .nedge)
          = Function.update (Function.update E .nfwd []) .nedge
            ((dropSeps (WSym.sep :: xs)).reverse ++ E .nedge) := by
        rw [Function.update_idem, Function.update_of_ne (by decide)]
        simp [dropSeps]
      rw [e] at h2
      exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) h2) (by simp; omega)

theorem dropSeps_stateStore (L : List (Nat ⊕ Nat)) :
    dropSeps (stateStore L) = (L.flatMap encState).map WSym.tok := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [stateStore_cons, List.flatMap_cons, List.map_append]
    simp only [dropSeps, List.filter_append, List.filter_cons] at ih ⊢
    rw [ih]
    simp [List.filter_eq_self]

/-- One edge, its obligations deduplicated on their own. -/
def normE (e : Saturation.Edge (Nat ⊕ Nat) Nat) : Saturation.Edge (Nat ⊕ Nat) Nat :=
  ⟨e.source, e.letter, Normalize.declDedup e.targets⟩

theorem encEdge_syms (e : Saturation.Edge (Nat ⊕ Nat) Nat) :
    (encEdge e).map WSym.tok = tagTok (tagOf e.source) ::
      (List.replicate (idxOf e.source) (WSym.tok .u) ++ WSym.tok .s ::
        (List.replicate e.letter (WSym.tok .u) ++ WSym.tok .s ::
          (List.replicate e.targets.length (WSym.tok .u) ++ WSym.tok .s ::
            (e.targets.flatMap encState).map WSym.tok))) := by
  have h := encState_syms e.source
  simp only [encEdge, encListWith, encNat, List.map_append] at h ⊢
  rw [h]
  simp [List.map_replicate]

theorem stateStore_length_le_edge (e : Saturation.Edge (Nat ⊕ Nat) Nat) :
    (stateStore e.targets).length ≤ (recSyms (encEdge e)).length ∧
      e.targets.length ≤ (recSyms (encEdge e)).length := by
  have := stateStore_length e.targets
  simp only [recSyms, encEdge, encListWith, List.length_append, List.length_map,
    length_encNat, List.length_singleton] at this ⊢
  omega

theorem stateStore_sublist_le {l₁ l₂ : List (Nat ⊕ Nat)} (h : List.Sublist l₁ l₂) :
    (stateStore l₁).length ≤ (stateStore l₂).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [stateStore_cons, List.length_append, List.length_cons]; omega
  | cons_cons a _ ih => rw [stateStore_cons, stateStore_cons, List.length_append,
      List.length_append,
      List.length_cons, List.length_cons]; omega

theorem edge_W (e : Saturation.Edge (Nat ⊕ Nat) Nat) :
    (recSyms (encEdge e)).length
      = idxOf e.source + e.letter + e.targets.length + 5
        + ((e.targets.flatMap encState).map WSym.tok).length := by
  have h := congrArg List.length (encEdge_syms e)
  simp only [List.length_map, List.length_cons, List.length_append, List.length_replicate] at h
  simp only [recSyms, List.length_append, List.length_map, List.length_singleton, h]
  omega

/-- **One edge record normalized**: its source and letter copied, its count dropped, its
obligations deduplicated, the new count written, the obligations laid after it, and the record
separator. -/
theorem edge_norm_step (e : Saturation.Edge (Nat ⊕ Nat) Nat) (R : List WSym) (s : St)
    (cs : Ctr → List Unit) (E : Dst → List WSym) (hE : E .edge = recSyms (encEdge e) ++ R)
    (hT : E .ntgt = []) (hF : E .nfwd = []) (hS : E .nscan = []) (hK : cs .key = [])
    (hB : cs .bak = []) (hFl : cs .flag = []) :
    ∃ j, j ≤ 3 * (recSyms (encEdge e)).length * (recSyms (encEdge e)).length
        + 6 * (recSyms (encEdge e)).length + 10 ∧
      RunsTo packProgram j (pcfg s (.n .eh) [] [] cs E)
        (pcfg .start (.n .eh) [] [] cs (Function.update (Function.update E .edge R) .nedge
          ((recSyms (encEdge (normE e))).reverse ++ E .nedge))) := by
  set T' := Normalize.declDedup e.targets with hT'
  have hsyms := encEdge_syms e
  have hE' : E .edge = tagTok (tagOf e.source) :: (List.replicate (idxOf e.source) (WSym.tok .u)
      ++ WSym.tok .s ::
      (List.replicate e.letter (WSym.tok .u) ++ WSym.tok .s :: (List.replicate e.targets.length
          (WSym.tok .u) ++
        WSym.tok .s :: srcList .tgt e.targets R))) := by
    rw [hE, recSyms, hsyms]; simp [srcList, List.append_assoc]
  -- source tag
  have r1 := nstep_eh_tag s cs E (tagOf e.source) _ hE'
  set E1 := Function.update (Function.update E .edge (List.replicate (idxOf e.source) (WSym.tok
      .u) ++
      WSym.tok .s :: (List.replicate e.letter (WSym.tok .u) ++ WSym.tok .s :: (List.replicate
          e.targets.length
        (WSym.tok .u) ++ WSym.tok .s :: srcList .tgt e.targets R)))) .nedge
    (tagTok (tagOf e.source) :: Function.update E .edge (List.replicate (idxOf e.source) (WSym.tok
        .u) ++
      WSym.tok .s :: (List.replicate e.letter (WSym.tok .u) ++ WSym.tok .s :: (List.replicate
          e.targets.length
        (WSym.tok .u) ++ WSym.tok .s :: srcList .tgt e.targets R))) .nedge) with hE1
  -- source index and letter
  have r2 := ec_loop .ec1 .ec2 (Or.inl ⟨rfl, rfl⟩) _ (idxOf e.source) (.got (tagOf e.source))
    cs E1
    (by rw [hE1, Function.update_of_ne (by decide), Function.update_self])
  set E2 := Function.update (Function.update E1 .edge (List.replicate e.letter (WSym.tok .u) ++
      WSym.tok .s :: (List.replicate e.targets.length (WSym.tok .u) ++ WSym.tok .s :: srcList .tgt
          e.targets R)))
    .nedge (WSym.tok .s :: (List.replicate (idxOf e.source) (WSym.tok .u) ++ E1 .nedge)) with hE2
  have r3 := ec_loop .ec2 .ecn (Or.inr ⟨rfl, rfl⟩) _ e.letter .term cs E2
    (by rw [hE2, Function.update_of_ne (by decide), Function.update_self])
  set E3 := Function.update (Function.update E2 .edge (List.replicate e.targets.length (WSym.tok
      .u) ++
      WSym.tok .s :: srcList .tgt e.targets R)) .nedge
    (WSym.tok .s :: (List.replicate e.letter (WSym.tok .u) ++ E2 .nedge)) with hE3
  -- the old count
  have r4 := ecn_loop (srcList .tgt e.targets R) e.targets.length .term cs E3
    (by rw [hE3, Function.update_of_ne (by decide), Function.update_self])
  set E4 := Function.update E3 .edge (srcList .tgt e.targets R) with hE4
  -- the obligations
  have hv : ∀ d, d ≠ .edge → d ≠ .nedge → E4 d = E d := by
    intro d h1 h2
    simp [hE4, hE3, hE2, hE1, Function.update_of_ne h1, Function.update_of_ne h2]
  obtain ⟨j5, s5, hj5,
      r5⟩ := dedup_loop .tgt R (stateStore e.targets).length e.targets [] .start cs E4
    (by rw [hE4]; exact Function.update_self _ _ _)
    (by simp only [accOf]; rw [hv _ (by decide) (by decide), hT]; rfl)
    (by rw [hv _ (by decide) (by decide), hS]) hK hB (fun _ => hFl) (by simp [stateStore_nil'])
  rw [← declDedup_eq_foldl] at r5
  set cs5 := ctrAfter .tgt cs T' with hcs5
  set E5 := Function.update (Function.update E4 (srcOf .tgt) (srcList .tgt [] R)) (accOf .tgt)
    (stateStore T').reverse with hE5
  have r6 := nstep_dh_tgt_end s5 cs5 E5 R (by simp [hE5, srcOf, accOf, srcList])
  have r7 := nstep_dend_tgt .accept cs5 (Function.update E5 .edge R)
  have r8 := efin_loop T'.length .accept cs5 (Function.update E5 .edge R)
    (by rw [hcs5]; simp [ctrAfter])
  set E8 := Function.update (Function.update E5 .edge R) .nedge (WSym.tok .s ::
    (List.replicate T'.length (WSym.tok .u) ++ Function.update E5 .edge R .nedge)) with hE8
  set E9 := Function.update (Function.update E8 .ntgt []) .nfwd
    ((stateStore T').reverse.reverse ++ E8 .nfwd) with hE9
  have r9 : RunsTo packProgram ((stateStore T').reverse.length + 1)
      (pcfg .start (.n .ef1) [] [] (Function.update cs5 .flag []) E8)
      (pcfg .reject (.n .ef2) [] [] (Function.update cs5 .flag []) E9) :=
    xfer_full .ntgt .nfwd (.n .ef1) (goN .ef2) rfl (by decide) .start
      (Function.update cs5 .flag []) (stateStore T').reverse E8
      (fun x hx => stateStore_plain T' x (List.mem_reverse.mp hx))
      (by simp [hE8, hE5, accOf, srcOf])
  have hE9f : E9 .nfwd = stateStore T' := by
    rw [hE9, Function.update_self, List.reverse_reverse, hE8, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), hE5, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), hv _ (by decide) (by decide), hF, List.append_nil]
  obtain ⟨s10, r10⟩ := ef2_loop (stateStore T') .reject (Function.update cs5 .flag []) E9
    (stateStore_plain T') hE9f
  set E10 := Function.update (Function.update E9 .nfwd []) .nedge
    ((dropSeps (stateStore T')).reverse ++ E9 .nedge) with hE10
  have r11 := nstep_ef2_end s10 (Function.update cs5 .flag []) E10
    (by rw [hE10, Function.update_of_ne (by decide), Function.update_self])
  have ecs : Function.update cs5 .flag [] = cs := by
    rw [hcs5]; simp only [ctrAfter]; rw [Function.update_idem, ← hFl, Function.update_eq_self]
  rw [ecs] at r8 r9 r10 r11
  have eE : Function.update E10 .nedge (WSym.sep :: E10 .nedge)
      = Function.update (Function.update E .edge R) .nedge
        ((recSyms (encEdge (normE e))).reverse ++ E .nedge) := by
    have hrec : (recSyms (encEdge (normE e))).reverse = WSym.sep ::
        (((T'.flatMap encState).map WSym.tok).reverse ++ WSym.tok .s ::
          (List.replicate T'.length (WSym.tok .u) ++ WSym.tok .s ::
            (List.replicate e.letter (WSym.tok .u) ++ WSym.tok .s ::
              (List.replicate (idxOf e.source) (WSym.tok .u) ++ [tagTok (tagOf e.source)])))) := by
      rw [recSyms, encEdge_syms]
      simp [normE, T', List.reverse_replicate]
    rw [hrec, ← dropSeps_stateStore]
    funext d
    by_cases h1 : d = .nedge
    · subst h1
      simp [hE10, hE9, hE8, hE5, hE4, hE3, hE2, hE1, srcOf, accOf]
    · by_cases h2 : d = .edge
      · subst h2; simp [hE10, hE9, hE8, hE5, hE4, hE3, hE2, hE1, h1, srcOf, accOf]
      · by_cases h3 : d = .ntgt
        · subst h3; simp [hE10, hE9, hE8, hE5, hE4, hE3, hE2, hE1, h1, h2, srcOf, accOf, hT]
        · by_cases h4 : d = .nfwd
          · subst h4; simp [hE10, hE9, hE8, hE5, hE4, hE3, hE2, hE1, h1, h2, h3, srcOf, accOf, hF]
          · simp [hE10, hE9, hE8, hE5, hE4, hE3, hE2, hE1, h1, h2, h3, h4, srcOf, accOf]
  rw [eE] at r11
  have r := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.one r1) r2) r3) r4) r5)
      (RunsTo.one r6)) (RunsTo.one r7)) r8) r9) r10) (RunsTo.one r11)
  refine ⟨_, ?_, r⟩
  have hW := edge_W e
  obtain ⟨hS1, hS2⟩ := stateStore_length_le_edge e
  have hT1 : T'.length ≤ e.targets.length := Normalize.declDedup_length_le e.targets
  have hT2 : (stateStore T').length ≤ (stateStore e.targets).length :=
    stateStore_sublist_le (Normalize.declDedup_sublist e.targets)
  have hm : e.targets.length * (3 * (stateStore e.targets).length)
      ≤ (recSyms (encEdge e)).length * (3 * (recSyms (encEdge e)).length) :=
    Nat.mul_le_mul hS2 (by omega)
  have hm' : (recSyms (encEdge e)).length * (3 * (recSyms (encEdge e)).length)
      = 3 * (recSyms (encEdge e)).length * (recSyms (encEdge e)).length := by
    rw [Nat.mul_left_comm, ← Nat.mul_assoc]
  simp only [List.length_reverse]
  omega

theorem edgeStore_cons' (e : Saturation.Edge (Nat ⊕ Nat) Nat)
    (es : List (Saturation.Edge (Nat ⊕ Nat) Nat)) :
    edgeStore (e :: es) = recSyms (encEdge e) ++ edgeStore es := by
  simp [edgeStore, storeSyms]

/-- **The edge loop**: every edge record normalized, the normalized records accumulated
reversed. -/
theorem edge_loop (B : Nat) :
    ∀ (es : List (Saturation.Edge (Nat ⊕ Nat) Nat)) (s : St) (cs : Ctr → List Unit)
      (E : Dst → List WSym),
      E .edge = edgeStore es → E .ntgt = [] → E .nfwd = [] → E .nscan = [] →
      cs .key = [] → cs .bak = [] → cs .flag = [] → (edgeStore es).length ≤ B →
      ∃ j s', j ≤ es.length * (3 * B * B + 6 * B + 10) ∧
        RunsTo packProgram j (pcfg s (.n .eh) [] [] cs E)
          (pcfg s' (.n .eh) [] [] cs (Function.update (Function.update E .edge []) .nedge
            ((edgeStore (es.map normE)).reverse ++ E .nedge))) := by
  intro es
  induction es with
  | nil =>
    intro s cs E hE _ _ _ _ _ _ _
    refine ⟨0, s, Nat.zero_le _, ?_⟩
    have e : Function.update (Function.update E .edge []) .nedge
        ((edgeStore (List.map normE [])).reverse ++ E .nedge) = E := by
      have h0 : edgeStore ([] : List (Saturation.Edge (Nat ⊕ Nat) Nat)) = [] := rfl
      rw [List.map_nil, h0, List.reverse_nil, List.nil_append, ← h0, ← hE,
        Function.update_eq_self, Function.update_eq_self]
    rw [e]
    exact RunsTo.refl _ _
  | cons e es ih =>
    intro s cs E hE hT hF hS hK hB hFl hsz
    rw [edgeStore_cons'] at hE hsz
    rw [List.length_append] at hsz
    obtain ⟨j1, hj1, r1⟩ := edge_norm_step e (edgeStore es) s cs E hE hT hF hS hK hB hFl
    obtain ⟨j2, s', hj2, r2⟩ := ih .start cs (Function.update (Function.update E .edge
        (edgeStore es)) .nedge ((recSyms (encEdge (normE e))).reverse ++ E .nedge))
      (by simp) (by simp [hT]) (by simp [hF]) (by simp [hS]) hK hB hFl (by omega)
    have eE : Function.update (Function.update (Function.update (Function.update E .edge
        (edgeStore es)) .nedge ((recSyms (encEdge (normE e))).reverse ++ E .nedge)) .edge [])
        .nedge ((edgeStore (es.map normE)).reverse ++ Function.update (Function.update E .edge
          (edgeStore es)) .nedge ((recSyms (encEdge (normE e))).reverse ++ E .nedge) .nedge)
        = Function.update (Function.update E .edge []) .nedge
          ((edgeStore ((e :: es).map normE)).reverse ++ E .nedge) := by
      rw [List.map_cons, edgeStore_cons', List.reverse_append]
      funext d
      by_cases h1 : d = .nedge
      · subst h1; simp
      · by_cases h2 : d = .edge
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [eE] at r2
    refine ⟨_, s', ?_, RunsTo.trans r1 r2⟩
    have hW : (recSyms (encEdge e)).length ≤ B := by omega
    have m1 : (recSyms (encEdge e)).length * (recSyms (encEdge e)).length ≤ B * B :=
      Nat.mul_le_mul hW hW
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    have : 3 * (recSyms (encEdge e)).length * (recSyms (encEdge e)).length
        = 3 * ((recSyms (encEdge e)).length * (recSyms (encEdge e)).length) := Nat.mul_assoc _ _ _
    have : 3 * B * B = 3 * (B * B) := Nat.mul_assoc _ _ _
    omega

theorem flatMap_sublist_le {l₁ l₂ : List (Nat ⊕ Nat)} (h : List.Sublist l₁ l₂) :
    (l₁.flatMap encState).length ≤ (l₂.flatMap encState).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [List.flatMap_cons, List.length_append]; omega
  | cons_cons a _ ih => rw [List.flatMap_cons, List.flatMap_cons, List.length_append,
      List.length_append]; omega

theorem recSyms_normE_le (e : Saturation.Edge (Nat ⊕ Nat) Nat) :
    (recSyms (encEdge (normE e))).length ≤ (recSyms (encEdge e)).length := by
  rw [edge_W, edge_W]
  have h1 := Normalize.declDedup_length_le e.targets
  have h2 := flatMap_sublist_le (Normalize.declDedup_sublist e.targets)
  simp only [normE, List.length_map]
  omega

theorem edgeStore_normE_le (es : List (Saturation.Edge (Nat ⊕ Nat) Nat)) :
    (edgeStore (es.map normE)).length ≤ (edgeStore es).length := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [List.map_cons, edgeStore_cons', edgeStore_cons', List.length_append, List.length_append]
    have := recSyms_normE_le e
    omega

theorem normStream_edges (q : Query) : (normStream q).edges = q.edges.map normE := rfl

/-- **The normalization, from syntax success to the assembly**: the declaration records
deduplicated keeping first occurrences, each edge's obligation records likewise with the count
rewritten, every scratch stack empty again. -/
theorem norm_run (q : Query) (s : St) :
    ∃ j, j ≤ normBound q.states.length (stateStore q.states).length q.edges.length
        (edgeStore q.edges).length ∧
      RunsTo packProgram j (pcfg s .ok [] [] noCtr (recsAll q))
        (pcfg .reject (.n .asm0) [] [] noCtr (recsAll (normStream q))) := by
  have r0 : RunsTo packProgram 1 (pcfg s .ok [] [] noCtr (recsAll q))
      (pcfg s (.n (.dh .decl)) [] [] noCtr (recsAll q)) := RunsTo.one rfl
  obtain ⟨j1, s1, hj1, r1⟩ := dedup_loop .decl [] (stateStore q.states).length q.states [] s
    noCtr (recsAll q) (by simp [srcOf, srcList, recsAll]) (by simp [accOf, recsAll,
        stateStore_nil'])
    (by simp [recsAll]) rfl rfl (fun h => by cases h) (by simp [stateStore_nil'])
  rw [← declDedup_eq_foldl] at r1
  simp only [ctrAfter] at r1
  set D := Normalize.declDedup q.states
  set E1 := Function.update (Function.update (recsAll q) (srcOf .decl) (srcList .decl [] []))
    (accOf .decl) (stateStore D).reverse with hE1
  have r2 := nstep_dh_decl_end s1 noCtr E1 (by simp [hE1, srcOf, accOf, srcList, stateStore_nil'])
  have r3 : RunsTo packProgram ((stateStore D).reverse.length + 1)
      (pcfg .reject (.n (.dend .decl)) [] [] noCtr E1)
      (pcfg .reject (.n .eh) [] [] noCtr (Function.update (Function.update E1 .nacc []) .decl
        ((stateStore D).reverse.reverse ++ E1 .decl))) :=
    xfer_full .nacc .decl (.n (.dend .decl)) (goN .eh) rfl (by decide) .reject noCtr
      (stateStore D).reverse E1 (fun x hx => stateStore_plain D x (List.mem_reverse.mp hx))
      (by simp [hE1, srcOf, accOf])
  set E2 := Function.update (Function.update E1 .nacc []) .decl
    ((stateStore D).reverse.reverse ++ E1 .decl) with hE2
  obtain ⟨j4, s4, hj4, r4⟩ := edge_loop (edgeStore q.edges).length q.edges .reject noCtr E2
    (by simp [hE2, hE1, srcOf, accOf, recsAll]) (by simp [hE2, hE1, srcOf, accOf, recsAll])
    (by simp [hE2, hE1, srcOf, accOf, recsAll]) (by simp [hE2, hE1, srcOf, accOf, recsAll])
    rfl rfl rfl le_rfl
  set E4 := Function.update (Function.update E2 .edge []) .nedge
    ((edgeStore (q.edges.map normE)).reverse ++ E2 .nedge) with hE4
  have r5 := nstep_eh_end s4 noCtr E4 (by simp [hE4])
  have r6 : RunsTo packProgram ((edgeStore (q.edges.map normE)).reverse.length + 1)
      (pcfg .reject (.n .efinal) [] [] noCtr E4)
      (pcfg .reject (.n .asm0) [] [] noCtr (Function.update (Function.update E4 .nedge []) .edge
        ((edgeStore (q.edges.map normE)).reverse.reverse ++ E4 .edge))) :=
    xfer_full .nedge .edge (.n .efinal) (goN .asm0) rfl (by decide) .reject noCtr
      (edgeStore (q.edges.map normE)).reverse E4
      (fun x hx => storeSyms_plain _ x (List.mem_reverse.mp hx))
      (by simp [hE4, hE2, hE1, srcOf, accOf, recsAll])
  have eE : Function.update (Function.update E4 .nedge []) .edge
      ((edgeStore (q.edges.map normE)).reverse.reverse ++ E4 .edge) = recsAll (normStream q) := by
    funext d
    cases d <;> simp [hE4, hE2, hE1, srcOf, accOf, srcList, recsAll, normStream_edges, D,
      stateStore_nil'] <;> rfl
  rw [eE] at r6
  refine ⟨_, ?_, RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans r0 r1)
    (RunsTo.one r2)) r3) r4) (RunsTo.trans (RunsTo.one r5) r6)⟩
  have h1 : (stateStore D).length ≤ (stateStore q.states).length :=
    stateStore_sublist_le (Normalize.declDedup_sublist q.states)
  have h2 : (edgeStore (q.edges.map normE)).length ≤ (edgeStore q.edges).length :=
    edgeStore_normE_le q.edges
  simp only [List.length_reverse, normBound]
  omega

/-- The handoff halts in `accept`, changing nothing. -/
theorem step_hand (s : St) (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg s .hand bs o cs E) = some (phlt .accept bs o cs E) := rfl

/-! ### Uniform linear bounds -/

theorem length_encListWith' {α : Type} (f : α → List Tok) (l : List α) :
    (encListWith f l).length = l.length + 1 + (l.flatMap f).length := by
  simp [encListWith, length_encNat]

theorem letterStore_length (cs : List Nat) :
    (letterStore cs).length = (cs.flatMap encNat).length + cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [letterStore, storeSyms, recSyms] at ih ⊢
    omega

theorem edgeStore_length (es : List (Saturation.Edge (Nat ⊕ Nat) Nat)) :
    (edgeStore es).length = (es.flatMap encEdge).length + es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [length_edgeStore_cons, ih, List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem length_encQuery (q : Query) :
    (encQuery q).length = (encListWith encState q.states).length
      + (encListWith encNat q.letters).length + (encListWith encRule q.rules).length
      + (encListWith encEdge q.edges).length + (encListWith encState q.final).length
      + (encState q.queryState).length + (encListWith encNat q.stack).length := by
  simp [encQuery]
  omega

/-- The seven regions hold three fewer symbols than the encoding has tokens. -/
theorem regionSum_le (q : Query) :
    (recsAll q .decl).length + (recsAll q .letr).length + (recsAll q .rule).length
      + (recsAll q .edge).length + (recsAll q .fin).length + (recsAll q .root).length
      + (recsAll q .word).length + 3 ≤ (encQuery q).length := by
  have h1 := stateStore_length q.states
  have h2 := letterStore_length q.letters
  have h3 := edgeStore_length q.edges
  have h4 := stateStore_length q.final
  have h5 := stateStore_length [q.queryState]
  have l1 := length_encListWith' encState q.states
  have l2 := length_encListWith' encNat q.letters
  have l4 := length_encListWith' encEdge q.edges
  have l5 := length_encListWith' encState q.final
  rw [length_encQuery]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
    List.length_nil] at h5
  simp only [recsAll, ruleRegion, wordSyms, List.length_map]
  omega

theorem frameOf_recsAll' (q : Query) (trailer : List WSym) :
    frameOf (recsAll q) trailer = queryFrame q.states q.system q.automaton q.letters
      q.queryState q.stack trailer := rfl

theorem frameOf_length (R : Dst → List WSym) (trailer : List WSym) :
    (frameOf R trailer).length = (R .decl).length + (R .letr).length + (R .rule).length
      + (R .edge).length + (R .fin).length + (R .root).length + (R .word).length + 9
      + trailer.length := by
  simp [frameOf]
  omega

/-- **The frame is linear in the input**: twice its length is at most the input's bit length,
twice the trailer's, and twelve. -/
theorem frame_length_le (q : Query) (trailer : List WSym) :
    2 * (queryFrame q.states q.system q.automaton q.letters q.queryState q.stack trailer).length
      ≤ (tokensBits (encQuery q)).length + 2 * trailer.length + 12 := by
  rw [← frameOf_recsAll', frameOf_length, length_tokensBits]
  have := regionSum_le q
  omega

theorem tailCost_le (fs : List (Nat ⊕ Nat)) (x : Nat ⊕ Nat) (w : List Nat) :
    tailCost fs x w ≤ 3 * (tokensBits (encListWith encState fs ++ (encState x
      ++ encListWith encNat w))).length + 4 := by
  have c1 := finals_cost_le fs
  have c2 := root_cost_le x
  have c3 := word_cost_le w
  change _ ≤ 3 * (encListB encStateB fs).length + 1 at c1
  change _ ≤ 3 * (encListB encNum w).length + 1 at c3
  rw [encListB_states] at c1
  rw [encListB_letters] at c3
  rw [fPRoot_enc] at c2
  rw [tokensBits_append, tokensBits_append]
  simp only [List.length_append]
  unfold tailCost
  omega

theorem fullCost_le (q : Query) : fullCost q ≤ 4 * (tokensBits (encQuery q)).length + 7 := by
  have hh := specHead4_tokens q.states q.letters q.rules q.edges (finalTailToks q)
  have c1 := pack4Cost_le hh
  have c2 := tailCost_le q.final q.queryState q.stack
  have hf : tokensBits (finalTailToks q) = tokensBits (encListWith encState q.final ++
      (encState q.queryState ++ encListWith encNat q.stack)) := by
    simp [finalTailToks, List.append_assoc]
  rw [hf] at c1
  rw [encQuery_split4]
  unfold fullCost
  omega

/-! ### Through the normalization -/

/-- **From raw bits to the assembled, normalized frame.** Whenever `rawQuery bs = some q`: one
bounded run from the initial configuration on `bs` to the handoff, with `Store.queryFrame` of
the normalized query on the frame stack and every other stack empty. -/
theorem pack_assemble {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    ∃ j, j ≤ assembleBound q ∧
      RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start .hand [] [] noCtr (handE (queryFrame (normStream q).states q.system
          (normStream q).automaton q.letters q.queryState q.stack []))) := by
  have r1 := pack_full_run h
  obtain ⟨j2, hj2, r2⟩ := norm_run q .start
  have r3 := assemble_run (normStream q) [] .reject
  have he : Function.update (recsAll (normStream q)) .frame [] = recsAll (normStream q) := by
    funext k; cases k <;> simp [recsAll, Function.update]
  rw [he] at r3
  refine ⟨_, ?_, RunsTo.trans (RunsTo.trans r1 r2) r3⟩
  unfold assembleBound
  omega

theorem pack_assemble_accept {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    ∃ j, j ≤ assembleBound q + 1 ∧
      RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
        (phlt .accept [] [] noCtr (handE (queryFrame (normStream q).states q.system
          (normStream q).automaton q.letters q.queryState q.stack []))) := by
  obtain ⟨j, hj, r⟩ := pack_assemble h
  exact ⟨j + 1, by omega, RunsTo.trans r (RunsTo.one (step_hand _ _ _ _ _))⟩

theorem regions_norm_le (q : Query) :
    (recsAll (normStream q) .decl).length ≤ (recsAll q .decl).length ∧
      (recsAll (normStream q) .edge).length ≤ (recsAll q .edge).length := by
  refine ⟨stateStore_sublist_le (Normalize.declDedup_sublist q.states), ?_⟩
  show (edgeStore (normStream q).edges).length ≤ (edgeStore q.edges).length
  rw [normStream_edges]
  exact edgeStore_normE_le q.edges

theorem queryFrame_norm_le (q : Query) :
    (queryFrame (normStream q).states q.system (normStream q).automaton q.letters q.queryState
        q.stack []).length
      ≤ (queryFrame q.states q.system q.automaton q.letters q.queryState q.stack []).length := by
  show (queryFrame (normStream q).states (normStream q).system (normStream q).automaton
    (normStream q).letters (normStream q).queryState (normStream q).stack []).length ≤ _
  rw [← frameOf_recsAll' (normStream q), ← frameOf_recsAll' q, frameOf_length, frameOf_length]
  obtain ⟨h1, h2⟩ := regions_norm_le q
  have : ∀ d, d ≠ .decl → d ≠ .edge → recsAll (normStream q) d = recsAll q d := by
    intro d h1 h2; cases d <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  rw [this .letr (by decide) (by decide), this .rule (by decide) (by decide),
    this .fin (by decide) (by decide), this .root (by decide) (by decide),
    this .word (by decide) (by decide)]
  omega

theorem stateStore_length_ge (xs : List (Nat ⊕ Nat)) : xs.length ≤ (stateStore xs).length := by
  rw [stateStore_length]; omega

theorem edgeStore_length_ge (es : List (Saturation.Edge (Nat ⊕ Nat) Nat)) :
    es.length ≤ (edgeStore es).length := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih => rw [edgeStore_cons', List.length_append,
      List.length_cons]; simp [recSyms]; omega

/-- **Cubic in the input**: the syntax and the assembly are linear, the normalization's
membership scans quadratic in a region, and its per-edge scans in an edge. -/
theorem assembleBound_le (q : Query) :
    assembleBound q ≤ 50 * ((tokensBits (encQuery q)).length + 1) ^ 3 := by
  have c := fullCost_le q
  have f := regionSum_le q
  obtain ⟨n1, n2⟩ := regions_norm_le q
  rw [length_tokensBits] at c ⊢
  set T := (encQuery q).length
  have hsd : (stateStore q.states).length ≤ T := by simp [recsAll] at f; omega
  have hse : (edgeStore q.edges).length ≤ T := by simp [recsAll] at f; omega
  have hnd := (stateStore_length_ge q.states).trans hsd
  have hne := (edgeStore_length_ge q.edges).trans hse
  have ha : asmCost (recsAll (normStream q)) ≤ 2 * T + 9 := by
    have : ∀ d, d ≠ .decl → d ≠ .edge → recsAll (normStream q) d = recsAll q d := by
      intro d h1 h2; cases d <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
    unfold asmCost
    rw [this .letr (by decide) (by decide), this .rule (by decide) (by decide),
      this .fin (by decide) (by decide), this .root (by decide) (by decide),
      this .word (by decide) (by decide)]
    omega
  have m1 : q.states.length * (3 * (stateStore q.states).length) ≤ T * (3 * T) :=
    Nat.mul_le_mul hnd (by omega)
  have m2 : (edgeStore q.edges).length * (edgeStore q.edges).length ≤ T * T := Nat.mul_le_mul hse
      hse
  have m3 : q.edges.length * (3 * (edgeStore q.edges).length * (edgeStore q.edges).length
      + 6 * (edgeStore q.edges).length + 10) ≤ T * (3 * (T * T) + 6 * T + 10) := by
    apply Nat.mul_le_mul hne
    have : 3 * (edgeStore q.edges).length * (edgeStore q.edges).length
        = 3 * ((edgeStore q.edges).length * (edgeStore q.edges).length) := Nat.mul_assoc _ _ _
    omega
  unfold assembleBound normBound
  have e1 : (2 * T + 1) ^ 3 = 8 * (T * (T * T)) + 12 * (T * T) + 6 * T + 1 := by ring
  have e2 : T * (3 * (T * T) + 6 * T + 10) = 3 * (T * (T * T)) + 6 * (T * T) + 10 * T := by ring
  have e3 : T * (3 * T) = 3 * (T * T) := by ring
  rw [e1]
  omega

theorem pack_assemble_le {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    assembleBound q ≤ 50 * (bs.length + 1) ^ 3 ∧
      2 * (queryFrame q.states q.system q.automaton q.letters q.queryState q.stack []).length
        ≤ bs.length + 12 := by
  rw [rawQuery_bits h]
  exact ⟨assembleBound_le q, by simpa using frame_length_le q []⟩

theorem valid_targets_canon {q : Query} (hv : Checker.valid q = true) :
    ∀ e ∈ q.edges, e.targets = Saturation.canon q.states e.targets := by
  intro e he
  simp only [Checker.valid, Bool.and_eq_true, List.all_eq_true] at hv
  have := hv.1.1.1.1.2 e he
  simp only [Checker.edgeOk, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.2

/-- **On a valid query the machine's normalization is `Normalize.normQuery`**: its obligation
lists are canonical, and for those first-occurrence deduplication is re-filtering against the
deduplicated declarations (`Normalize.canon_declDedup`). -/
theorem normStream_eq_normQuery {q : Query} (hv : Checker.valid q = true) :
    normStream q = Normalize.normQuery q := by
  simp only [normStream, Normalize.normQuery]
  congr 1
  apply List.map_congr_left
  intro e he
  show _ = (⟨e.source, e.letter, Saturation.canon (Normalize.declDedup q.states) e.targets⟩ :
    Saturation.Edge (Nat ⊕ Nat) Nat)
  rw [Normalize.canon_declDedup (valid_targets_canon hv e he)]

end Silmaril.Proofs.Computability.Pds.Pack

end
