CPLUnify is a simple, open-source tool for finding all solutions (unifiers) of formulas in classical propositional logic. It can handle both variables and constants, and works by combining SymPy for parsing formulas and Z3 for checking correctness.

Given a formula, it tries different substitutions and keeps the ones that make the formula valid. It also provides a compact version of each solution (called a Löwenheim most general unifier). Thanks to Z3’s efficient solving, it can handle formulas with about 15 variables.

Overall, CPLUnify is a practical and easy-to-use tool, useful for learning and for applications like hardware verification and logic programming.
