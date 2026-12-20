# Naktam language design

Keep the grammar minimal. Do not add keywords. Prefer the existing expression
forms and ordinary Naktam library functions over new syntax. Aim to eliminate
even contextual declaration words. Prefer inferring information to replacing
each word with a new symbol. Discuss breaking grammar changes before migrating
existing programs. Use matching lambdas for branching and semicolon blocks for
local bindings, with optional `name : T = value;` annotations.
Keep parser behavior, editor highlighting, tests and examples consistent.

Construction programs consume and return immutable Store and Drv references.
Preserve identities, sharing and dependency context, including named outputs.
Keep policy in checked Naktam libraries. Verify against symbolic input shapes;
never query Nix, import host files or run staged IO while evaluating programs.
Keep store registration and realization explicit. Test interchange without
Nix-language evaluation as well as compatibility with existing projects.
