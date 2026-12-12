// Litmus outcome-sep-unsupported: an Advanced SIMD instruction, which the model does not
// cover (Silmaril.Machine.AArch64.Litmus.Defs): the outcome is "unsupported", which makes no
// claim about what the instruction does. On an implementation with FEAT_AdvSIMD and EL0 access
// enabled, as under Linux, it executes; it is not an Undefined Instruction. One instruction,
// ADD (vector), Arm ARM DDI 0487 M.d, C7.2.2.
	add	v0.4s, v1.4s, v2.4s
