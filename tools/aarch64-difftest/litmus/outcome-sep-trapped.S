// Litmus outcome-sep-trapped: BRK ends the step with a breakpoint exception that carries its
// 16-bit immediate (Silmaril.Machine.AArch64.Litmus.Defs): the outcome is a trap with the
// value 1000. One instruction, BRK, Arm ARM DDI 0487 M.d, C6.2.49.
	brk	#1000
