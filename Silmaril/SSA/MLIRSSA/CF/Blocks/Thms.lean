module

public import Silmaril.SSA.MLIRSSA.CF.Blocks.Defs
import Silmaril.Proofs.SSA.MLIRSSA.CF.Blocks.Simulation

/-! Ordinary SSA, lexical SSA and MLIR Basic CF block semantics. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Eval)
open MLIR.CF (Block)

variable {O : OpSignature} {Γ R : List Width} {D : List (List Width)} {X : SSA.Ctx (vocab O)}

theorem fields_payload (vs : Env Γ) : fields Γ (payload vs) = vs :=
  Proofs.MLIRSSA.CF.fields_payload vs

theorem payload_fields (A : List Width) (p : Payload A) : payload (fields A p) = p :=
  Proofs.MLIRSSA.CF.payload_fields A p

theorem read_reply (ev : Eval O) (x : Reply D R) : readReply ev R D (reply ev x) = x :=
  Proofs.MLIRSSA.CF.read_reply ev x

theorem reply_read (ev : Eval O) (D : List (List Width))
    (y : (interp ev).ty (SSA.lty (targets O D R)).erase) :
    reply ev (readReply ev R D y) = y :=
  Proofs.MLIRSSA.CF.reply_read ev D y

/-- The block-argument product has exactly one field per width. -/
def payloadEquiv (A : List Width) : Env A ≃ Payload A where
  toFun := payload
  invFun := fields A
  left_inv := fields_payload
  right_inv := payload_fields A

/-- The erased record includes every successor and the external return. -/
def replyEquiv (ev : Eval O) (D : List (List Width)) (R : List Width) :
    Reply D R ≃ (interp ev).ty (SSA.lty (targets O D R)).erase where
  toFun := reply ev
  invFun := readReply ev R D
  left_inv := read_reply ev
  right_inv := reply_read ev D

/-- A lowered block has exactly the MLIR transfer in Krishnaswami's relational model,
after the source ordinary-to-lexical and lexical-to-label translations. -/
theorem lower_eval (ev : Eval O) {ρ : Refs O Γ X} {e : Env Γ} {d : (interp ev).ctx X}
    (h : Agrees ev ρ e d) (b : Block O (Label D) Γ R) :
    (interp ev).interpL (lower ρ b).2.rgn.tr d = {reply ev (execute ev b e)} :=
  Proofs.MLIRSSA.CF.lower_eval ev h b

/-- A record projection supplies the corresponding nested sum tag. -/
theorem project {S : SSA.Sig} (I : SSA.Interp S SSA.TypeModel.rel.{0})
    {X J : SSA.Ctx S} {L : S.LTy} {T : S.Ty}
    (l : SSA.Var J T) (t : SSA.Lbl S X L (SSA.lty J)) (d : I.ctx X) (v : I.ty T) :
    I.interpL (SSA.LTm.proj l t) (d, v) = I.interpL t (d, tag I l v) :=
  Proofs.MLIRSSA.CF.project I l t d v

end Silmaril.MLIRSSA.CF
