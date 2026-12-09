------------------------------- MODULE CallFair -------------------------------

EXTENDS Integers, Sequences, FiniteSets, TLC, Apalache, Variants

VARIABLE
  (*
    @type: Int;
  *)
  x

VARIABLE
  (*
    @type: Int;
  *)
  y

(*
  @type: ((Int, Int) => Bool);
*)
start(a_17, b_17) == x = a_17 /\ y = b_17

(*
  @type: ((Int, Int) => Bool);
*)
move(u_34, v_34) == x = u_34 /\ x' := v_34 /\ y' := y

(*
  @type: (() => Bool);
*)
init == x = 0 /\ y = 0

(*
  @type: (() => Bool);
*)
step == move(0, 1)

(*
  @type: (() => Bool);
*)
fair ==
  (start(0, 0) /\ []([move(0, 1)]_(<<x, y>>))) /\ WF_(<<x, y>>)(move(0, 1))

(*
  @type: (() => Bool);
*)
strong ==
  (start(0, 0) /\ []([move(0, 1)]_(<<x, y>>))) /\ SF_(<<x, y>>)(move(0, 1))

(*
  @type: (() => Bool);
*)
q_init == init

(*
  @type: (() => Bool);
*)
q_step == step

================================================================================
