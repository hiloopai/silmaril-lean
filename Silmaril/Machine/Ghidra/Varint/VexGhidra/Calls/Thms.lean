module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Decoder
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Calls.Bridge
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Calls.Recognition

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls

theorem decode_encode (b : Code Terminal) : decode (encode b) = b :=
  Proofs.decode_encode b

theorem encode_decode (b : Code Next) : encode (decode b) = b :=
  Proofs.encode_decode b

theorem step_encode (l : Codec.Layout) (b : Code Terminal) (s : Machine) :
    step l (expand (encode b)) s = pstep l b s :=
  Proofs.step_encode l b s

theorem execute_encode (l : Codec.Layout) (bs : List (Code Terminal)) :
    execute l (bs.map (expand ∘ encode)) = pexecute l bs :=
  Proofs.execute_encode l bs

theorem execute_decode (l : Codec.Layout) (bs : List (Code Next)) :
    pexecute l (bs.map decode) = execute l (bs.map expand) :=
  Proofs.execute_decode l bs

theorem step_decode (l : Codec.Layout) (b : Code Next) (s : Machine) :
    pstep l (decode b) s = step l (expand b) s := by
  rw [← step_encode, encode_decode]

open Vex

theorem normalize_expand (b : Code Next) : normalize (expand b) = some b :=
  Proofs.normalize_expand b

theorem expand_normalize (b : Block) (c : Code Next) (h : normalize b = some c) :
    expand c = b :=
  Proofs.expand_normalize b c h

theorem raw_image (b : Block) (p : Code Terminal) :
    decodeRaw b = some p ↔ expand (encode p) = b :=
  Proofs.raw_image b p

theorem program_image (bs : List Block) (ps : List (Code Terminal)) :
    bs.mapM decodeRaw = some ps ↔ ps.map (expand ∘ encode) = bs :=
  Proofs.program_image bs ps

theorem transfer_commit (l : Codec.Layout) (h : Hint) (e : Raw.Expr) (ks : List Nat)
    (g : Guest) (env : TempEnv) (m m' : Codec.State) (pc : Nat)
    (ev : evalExpr .withMemory l g env m e = .ok (64, pc, m')) (ok : pc < bitMod 64) :
    transfer l h e ks (g, env, m) = commit h pc ks g m' :=
  Proofs.transfer_commit l h e ks g env m m' pc ev ok

theorem commit_call (pc k : Nat) (ks : List Nat) (g : Guest) (m : Codec.State)
    (ok : k < bitMod 64) :
    commit (.call k) pc ks g m = .ok ⟨{g with rip := pc}, m, k :: ks⟩ :=
  Proofs.commit_call pc k ks g m ok

theorem commit_return (pc k : Nat) (ks : List Nat) (g : Guest) (m : Codec.State) :
    commit .ret pc (k :: ks) g m =
      if k = pc then .ok ⟨{g with rip := pc}, m, ks⟩ else .error (.mismatch k pc) :=
  Proofs.commit_return pc k ks g m

theorem taken_exit (l : Codec.Layout) (ts ks : List Nat) (finish : Frame → Except Error Machine)
    (guard : Raw.Expr) (pc : Nat) (rest : List Raw.Stmt) (g g' : Guest) (env : TempEnv)
    (m m' : Codec.State)
    (taken : execStmts .withMemory l ts [.exit guard pc "Ijk_Boring" offRIP] g env m =
      .ok (.inr (.next pc g' m'))) :
    body l ts ks finish (.exit guard pc "Ijk_Boring" offRIP :: rest) (g, env, m) =
      .ok ⟨g', m', ks⟩ :=
  Proofs.taken_exit l ts ks finish guard pc rest g g' env m m' taken

theorem commit_jump (pc : Nat) (ks : List Nat) (g : Guest) (m : Codec.State) :
    commit .jump pc ks g m = .ok ⟨{g with rip := pc}, m, ks⟩ := rfl

theorem commit_empty (pc : Nat) (g : Guest) (m : Codec.State) :
    commit .ret pc [] g m = .error .emptyReturn := rfl

theorem step_raw (l : Codec.Layout) (b : Block) (p : Code Terminal)
    (h : decodeRaw b = some p) (s : Machine) : step l b s = pstep l p s := by
  rw [← (raw_image b p).mp h, step_encode]

theorem execute_raw (l : Codec.Layout) (bs : List Block) (ps : List (Code Terminal))
    (h : bs.mapM decodeRaw = some ps) : execute l bs = pexecute l ps := by
  rw [← (program_image bs ps).mp h, execute_encode]

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls
