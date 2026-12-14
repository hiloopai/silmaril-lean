module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Decoder
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Calls.Bridge

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Proofs
open Vex

private theorem operand_inv (a : Operand) : operand? a.expr = some a := by
  cases a with
  | literal _ => rfl
  | slot s => cases s <;> rfl

private theorem operand_sound {e a} (h : operand? e = some a) : a.expr = e := by
  unfold operand? at h
  split at h <;> cases h <;> rfl

private theorem write_sound {d e o} (h : write? d e = some o) : o.stmt = d.write e := by
  unfold write? at h
  cases d <;> split at h <;> simp [Option.bind_eq_some_iff] at h <;>
    first | (obtain ⟨a, ha, rfl⟩ := h; simp [Op.stmt, Slot.write, operand_sound ha])
          | grind [operand_sound, Op.stmt, Slot.write]

private theorem op_sound {s o} (h : op? s = some o) : o.stmt = s := by
  unfold op? at h
  split at h <;> first
    | exact write_sound h
    | simp [Option.bind_eq_some_iff] at h <;> grind [operand_sound, Op.stmt]

private theorem op_inv (o : Op) : op? o.stmt = some o := by
  cases o with
  | COPY d a =>
    cases a with
    | literal _ => cases d <;> rfl
    | slot s => cases d <;> cases s <;> rfl
  | INT_EQUAL d a b | INT_ADD d a b | INT_SUB d a b =>
    cases d <;> simp [Op.stmt, Slot.write, op?, write?, operand_inv]
  | _ => simp [Op.stmt, op?, write?, operand_inv]

private theorem list_inv {α β : Type} (f : α → β) (g : β → Option α)
    (inv : ∀ x, g (f x) = some x) (xs : List α) :
    (xs.map f).mapM g = some xs := by
  induction xs <;> simp_all [List.mapM_cons]

private theorem list_sound {α β : Type} (f : α → β) (g : β → Option α)
    (sound : ∀ y x, g y = some x → f x = y) (ys : List β) (xs : List α)
    (h : ys.mapM g = some xs) : xs.map f = ys := by
  induction ys generalizing xs with
  | nil => simp at h; subst xs; rfl
  | cons y ys ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at h
    grind

theorem normalize_expand (b : Code Next) : normalize (expand b) = some b := by
  rcases b with ⟨pc, types, ops, last⟩
  have hi := list_inv Op.stmt op? op_inv ops
  have hr (s : Slot) : operand? s.read = some (.slot s) := operand_inv (.slot s)
  cases last <;> simp [normalize, expand, hi, operand_inv, hr, next?]

theorem expand_normalize (b : Block) (c : Code Next) (h : normalize b = some c) :
    expand c = b := by
  rcases b with ⟨⟨p,ts,ss,e,k,ip⟩,resume⟩
  simp [normalize, Option.bind_eq_some_iff] at h
  obtain ⟨rfl, ops, ho, a, ha, last, hl, rfl⟩ := h
  have hs := list_sound Op.stmt op? (fun _ _ => op_sound) ss ops ho
  have he := operand_sound ha
  cases resume <;> cases a <;> simp [next?] at hl <;> grind [expand, Operand.expr]

theorem raw_image (b : Block) (p : Code Terminal) :
    decodeRaw b = some p ↔ expand (encode p) = b := by
  constructor
  · intro h
    simp [decodeRaw] at h
    obtain ⟨c, hc, rfl⟩ := h
    rw [encode_decode, expand_normalize b c hc]
  · rintro rfl
    simp [decodeRaw, normalize_expand, decode_encode]

theorem program_image (bs : List Block) (ps : List (Code Terminal)) :
    bs.mapM decodeRaw = some ps ↔ ps.map (expand ∘ encode) = bs := by
  constructor
  · exact list_sound _ _ (fun b p => (raw_image b p).mp) bs ps
  · rintro rfl
    exact list_inv _ _ (fun p => (raw_image _ p).mpr rfl) ps

theorem transfer_commit (l : Codec.Layout) (h : Hint) (e : Raw.Expr) (ks : List Nat)
    (g : Guest) (env : TempEnv) (m m' : Codec.State) (pc : Nat)
    (ev : evalExpr .withMemory l g env m e = .ok (64, pc, m')) (ok : pc < bitMod 64) :
    transfer l h e ks (g, env, m) = commit h pc ks g m' := by
  simp [transfer, ev, Except.mapError, bind, Except.bind, ok]

theorem commit_call (pc k : Nat) (ks : List Nat) (g : Guest) (m : Codec.State)
    (ok : k < bitMod 64) :
    commit (.call k) pc ks g m = .ok ⟨{g with rip := pc}, m, k :: ks⟩ := by
  simp [commit, ok]
  rfl

theorem commit_return (pc k : Nat) (ks : List Nat) (g : Guest) (m : Codec.State) :
    commit .ret pc (k :: ks) g m =
      if k = pc then .ok ⟨{g with rip := pc}, m, ks⟩ else .error (.mismatch k pc) := by
  by_cases h : k = pc <;> simp [commit, h] <;> rfl

theorem taken_exit (l : Codec.Layout) (ts ks : List Nat) (finish : Frame → Except Error Machine)
    (guard : Raw.Expr) (pc : Nat) (rest : List Raw.Stmt) (g g' : Guest) (env : TempEnv)
    (m m' : Codec.State)
    (taken : execStmts .withMemory l ts [.exit guard pc "Ijk_Boring" offRIP] g env m =
      .ok (.inr (.next pc g' m'))) :
    body l ts ks finish (.exit guard pc "Ijk_Boring" offRIP :: rest) (g, env, m) =
      .ok ⟨g', m', ks⟩ := by
  rw [body, taken]
  rfl

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Proofs
