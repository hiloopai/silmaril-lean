extern int provide(void);
extern int unused(void);

static int helper(void) { return 11; }

int entry(void) { return provide() + helper(); }
