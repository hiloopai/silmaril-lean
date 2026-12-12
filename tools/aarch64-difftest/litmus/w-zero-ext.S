// Litmus w-zero-ext: a write to a 32-bit register clears bits 63:32 of the 64-bit register
// (Arm ARM DDI 0487 M.d, C1.2.6.1). One instruction, ADD (shifted register), C6.2.6.
	add	w0, w1, w2
