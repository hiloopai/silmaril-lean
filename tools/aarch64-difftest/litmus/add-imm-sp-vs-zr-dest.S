// Litmus add-imm-sp-vs-zr-dest: in the destination of ADD (immediate) register 31 is the
// stack pointer. The test starts with X0 = 0x0000FFFFFFFFFFF0 and SP = 0x7FF0
// (Silmaril.Machine.AArch64.Litmus.Defs): SP becomes X0 + 16 = 0x0001000000000000, where a
// write to the zero register would leave SP = 0x7FF0. One instruction, ADD (immediate), Arm ARM
// DDI 0487 M.d, C6.2.5; register 31, C1.2.6.1.
	add	sp, x0, #16
