import re
from typing import Dict, List
from itertools import product
from sympy import Symbol, true, false, And, Or, Not, Implies, simplify

from z3 import (
    Solver, Bool, BoolVal,
    Not as ZNot, And as ZAnd, Or as ZOr, Implies as ZImplies,
    unsat
)

# ===============================================================
# CPL Unification Solver with Constants
# ===============================================================


# ---------------- Tokenizer ----------------

TOKEN_SPEC = [
    ("LPAREN", r"\("),
    ("RPAREN", r"\)"),
    ("IMP", r"->"),
    ("AND", r"&"),
    ("OR", r"\|"),
    ("NOT", r"~"),
    ("TRUE", r"True"),
    ("FALSE", r"False"),
    ("IDENT", r"[A-Za-z_][A-Za-z0-9_]*"),
    ("SPACE", r"\s+"),
]

master_pat = re.compile("|".join(
    f"(?P<{name}>{pattern})" for name, pattern in TOKEN_SPEC
))


def tokenize(s: str):
    for mo in master_pat.finditer(s):
        kind = mo.lastgroup
        value = mo.group()
        if kind != "SPACE":
            yield (kind, value)
    yield ("EOF", "")


# ---------------- Parser ----------------

class ParserError(Exception):
    pass


class Parser:

    def __init__(self, s: str):
        self.tokens = tokenize(s)
        self._advance()
        self.sym_map: Dict[str, Symbol] = {}

    def _advance(self):
        self.tok, self.tokval = next(self.tokens)

    def _accept(self, kind: str):
        if self.tok == kind:
            val = self.tokval
            self._advance()
            return val
        return None

    def _expect(self, kind: str):
        if not self._accept(kind):
            raise ParserError(f"Expected {kind}, got '{self.tokval}'")

    def parse(self):
        expr = self.parse_imp()
        if self.tok != "EOF":
            raise ParserError(f"Unexpected token '{self.tokval}'")
        return expr, self.sym_map

    def parse_imp(self):
        left = self.parse_or()
        if self._accept("IMP"):
            return Implies(left, self.parse_imp())
        return left

    def parse_or(self):
        left = self.parse_and()
        while self._accept("OR"):
            left = Or(left, self.parse_and())
        return left

    def parse_and(self):
        left = self.parse_not()
        while self._accept("AND"):
            left = And(left, self.parse_not())
        return left

    def parse_not(self):
        if self._accept("NOT"):
            return Not(self.parse_not())
        return self.parse_atom()

    def parse_atom(self):

        if self._accept("LPAREN"):
            expr = self.parse_imp()
            self._expect("RPAREN")
            return expr

        if self._accept("TRUE"):
            return true

        if self._accept("FALSE"):
            return false

        name = self._accept("IDENT")

        if name:
            if name not in self.sym_map:
                self.sym_map[name] = Symbol(name)
            return self.sym_map[name]

        raise ParserError(f"Unexpected token '{self.tokval}'")


# ---------------- SymPy → Z3 ----------------

def sympy_to_z3(expr, z3_vars):

    if expr == true:
        return BoolVal(True)

    if expr == false:
        return BoolVal(False)

    if expr.is_Symbol:
        return z3_vars[str(expr)]

    if expr.func.__name__ == "Not":
        return ZNot(sympy_to_z3(expr.args[0], z3_vars))

    if expr.func.__name__ == "And":
        return ZAnd(*[sympy_to_z3(a, z3_vars) for a in expr.args])

    if expr.func.__name__ == "Or":
        return ZOr(*[sympy_to_z3(a, z3_vars) for a in expr.args])

    if expr.func.__name__ == "Implies":
        a, b = expr.args
        return ZImplies(sympy_to_z3(a, z3_vars),
                        sympy_to_z3(b, z3_vars))

    raise Exception("Unsupported expression")


# ---------------- Tautology Test ----------------

def is_tautology(expr):

    vars_list = sorted(expr.free_symbols, key=lambda x: x.name)
    z3_vars = {str(v): Bool(str(v)) for v in vars_list}

    solver = Solver()
    solver.add(ZNot(sympy_to_z3(expr, z3_vars)))

    return solver.check() == unsat


# ---------------- Detect Constants ----------------

def detect_constants(sym_map):

    constants = []
    variables = []

    for name, sym in sym_map.items():
        if re.fullmatch(r"[a-zA-Z]+_\d+", name):
            constants.append(sym)
        else:
            variables.append(sym)

    return variables, constants


# ---------------- Unifier Search ----------------

def find_unifiers(expr, variables: List[Symbol], constants: List[Symbol]):

    candidates = [true, false] + constants
    unifiers = []

    for combo in product(candidates, repeat=len(variables)):

        substitution = dict(zip(variables, combo))
        substituted = expr.subs(substitution)

        if is_tautology(substituted):
            unifiers.append(substitution)

    return unifiers


# ---------------- Löwenheim λ ----------------

def compute_lowenheim_lambda(expr, unifier):

    lam = {}

    for v, val in unifier.items():
        lam[v] = simplify((expr & v) | (~expr & val))

    return lam


# ---------------- Main ----------------

def main():

    print("\nCPL Unification Solver (with Constants)\n")

    s = input("Enter propositional formula: ").strip()

    try:
        parser = Parser(s)
        expr, sym_map = parser.parse()

    except ParserError as e:
        print("Parser error:", e)
        return

    variables, constants = detect_constants(sym_map)

    print("\nVariables:", variables)
    print("Constants:", constants)

    # ✅ FIX: detect tautology early
    if is_tautology(expr):
        print("\nThe formula is a tautology.")
        print("The formula is unifiable for all substitutions.\n")
        return

    # Continue only if NOT a tautology
    unifiers = find_unifiers(expr, variables, constants)

    if not unifiers:
        print("\nNo unifiers exist.\n")
        return

    print(f"\nFound {len(unifiers)} unifier(s):\n")

    for i, u in enumerate(unifiers, 1):

        print(f"Unifier {i}:")

        for v, val in u.items():
            print(f"   ν({v}) = {val}")

        lam = compute_lowenheim_lambda(expr, u)

        print("   Löwenheim λ:")

        for v, f in lam.items():
            print(f"      λ({v}) = {f}")

        print("-" * 40)


if __name__ == "__main__":
    main()

