#!/usr/bin/env python3
"""Check that Challenge.lean states Formal Conjectures' four Dixmier statements, and nothing else.

Palomar's Comparator checks that Solution proves the statements of Challenge.lean, with the same
definitions. This script checks the other link: that Challenge.lean is Formal Conjectures' text.

The check regenerates Challenge.lean's code from Formal Conjectures' files at FC_COMMIT and
requires an exact match. Challenge.lean must be:

* a header comment, `module`, `public import Mathlib` and a module docstring, and nothing else
  (free-text comments may not contain `/-`, so nested comments cannot hide or expose code);
* then, character for character, the text that `expected_challenge` builds:
  - all of Formal Conjectures' `WeylAlgebra.lean` after its `@[expose] public section`;
  - Formal Conjectures' `RegularFunction.lean` from `namespace MvPolynomial` up to (not including)
    `RegularFunction.aeval`, which the statements do not use, then `end RegularFunction` and
    `end MvPolynomial`;
  - `namespace JacobianConjecture`, `open MvPolynomial RegularFunction`, Formal Conjectures'
    `JacobianConjectureProp`, `end JacobianConjecture`;
  - `namespace Arxiv.«math.0608009»`, `open JacobianConjecture`, Formal Conjectures' `variable`
    line and its `DixmierConjectureFor` (with its `variable (K) in`), `end Arxiv.«math.0608009»`;
  - `namespace DixmierConjecture`, `open JacobianConjecture Arxiv.«math.0608009»`, the same
    `variable` line, and Formal Conjectures' four statements `dixmier_conjecture`,
    `dixmier_conjecture.variants.dimension_three`, `...dimension_ge_three` and
    `...jacobian_implication`, in Formal Conjectures' order, each with its docstring and
    without its `category`/`AMS` attribute, ending `by sorry`; then `end DixmierConjecture`.
    (Palomar rejects escaped name components such as `«math.0608009»` in theorem names; the
    definitions keep their names, so each statement is the same term.)

On the Formal Conjectures side the script checks that nothing before the copied text, in each of
the four source files, can change its meaning: every top-level command that is not a declaration
(a `variable`, `open`, `omit`, `universe`, `notation`, `set_option`, `instance`, `attribute`, a
macro, ..., including one behind an attribute or a modifier such as `public`) must be on a fixed
list, and so must the names of the declarations before it, which could otherwise shadow a name the
copied text uses. In `DixmierConjecture.lean` the commands between the four statements are checked
the same way.

Two of the four files also import Formal Conjectures' `FormalConjecturesUtil`, which this script
does not read; it supplies the `category` and `AMS` attributes and `name_poly_vars`, none of which
appears in the copied text. `DixmierConjecture.lean` reaches `WeylAlgebra.lean` and
`JacobianConjecture.lean` through `PoissonConjecture.lean`, whose declarations in the namespace
`Arxiv.«math.0608009»` (`IsPoissonEndomorphism`, `PoissonConjectureFor` and the
`poisson_conjecture` statements) are not names the copied text uses.

`DixJac/Defs.lean` is checked the same way (all of `RegularFunction.lean` this time, since the
proof uses `aeval`), as a regression check; Comparator is what guarantees that it agrees with
Challenge.lean.

Usage:
  check-fc-match.py [FC_CHECKOUT]   check; without an argument, download FC at FC_COMMIT
  check-fc-match.py --self-test [FC_CHECKOUT]
                                    check, then confirm that a list of altered Challenge, Defs and
                                    Formal Conjectures files all fail
"""
import re
import subprocess
import sys
import urllib.request
from pathlib import Path

FC_COMMIT = "7bdc4a42f24c0316f81c73b26121794b2bed96a3"
WEYL = "FormalConjecturesForMathlib/Algebra/WeylAlgebra.lean"
REGULAR = "FormalConjecturesForMathlib/Algebra/MvPolynomial/RegularFunction.lean"
JACOBIAN = "FormalConjectures/Wikipedia/JacobianConjecture.lean"
DIXMIER = "FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean"
SOURCES = [WEYL, REGULAR, JACOBIAN, DIXMIER]
VAR_K = "variable {K : Type*} [Field K] [CharZero K]"
EXPOSE = "@[expose] public section\n"
# The four statements, in Formal Conjectures' order, with the attribute each carries there.
STATEMENTS = [
    ("dixmier_conjecture", "@[category research solved, AMS 16]\n"),
    ("dixmier_conjecture.variants.dimension_three", "@[category research solved, AMS 16]\n"),
    ("dixmier_conjecture.variants.dimension_ge_three", "@[category research solved, AMS 16]\n"),
    ("dixmier_conjecture.variants.jacobian_implication",
     "@[category research solved, AMS 14 16]\n"),
]

# What Formal Conjectures' files may contain before (and, in DIXMIER, between) the copied text:
# top-level commands that are not declarations, and declaration names. Anything else fails.
FC_CONTEXT = {
    WEYL: (["module", "public import Mathlib.Algebra.FreeAlgebra",
            "public import Mathlib.Algebra.RingQuot", "@[expose] public section"], []),
    REGULAR: (["module", "public import Mathlib.Algebra.MvPolynomial.Monad",
               "public import Mathlib.Algebra.MvPolynomial.PDeriv",
               "public import Mathlib.Data.Matrix.Basic", "@[expose] public section"], []),
    JACOBIAN: (["module", "public import FormalConjecturesUtil", "@[expose] public section",
                "namespace JacobianConjecture", "section Conjecture",
                "open MvPolynomial RegularFunction", "variable (k : Type*)",
                "name_poly_vars X, Y, Z over k"],
               ["F", "G", "det_jacobian_F", "det_jacobian_G", "aeval_F_eq", "aeval_G_eq"]),
    DIXMIER: (["module", "public import FormalConjectures.Arxiv.«math.0608009».PoissonConjecture",
               "public import FormalConjecturesUtil",
               "@[expose] public section", "namespace Arxiv.«math.0608009»",
               "open JacobianConjecture", VAR_K, "variable (K) in"],
              ["dixmier_conjecture.variants.dimension_one",
               "dixmier_conjecture.variants.dimension_two"]),
}

ROOT = Path(__file__).resolve().parent.parent


class Mismatch(Exception):
    pass


def fetch(path, checkout):
    if checkout:
        out = subprocess.run(["git", "-C", checkout, "show", f"{FC_COMMIT}:{path}"],
                             capture_output=True, check=True).stdout
    else:
        url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{FC_COMMIT}/{path}"
        with urllib.request.urlopen(url) as r:
            out = r.read()
    return out.decode("utf8").replace("\r\n", "\n")


def between(text, start, end):
    if text.count(start) != 1:
        raise Mismatch(f"Formal Conjectures: {start[:60]!r} occurs {text.count(start)} times")
    a = text.index(start)
    b = text.index(end, a)
    return text[a:b]


def statement(text, name, attr):
    """The docstring, attribute and statement of `theorem name`, through its `sorry`."""
    head = f"\ntheorem {name} "
    if text.count(head) != 1 and text.count(f"\ntheorem {name}\n") != 1:
        raise Mismatch(f"Formal Conjectures: theorem {name} not found exactly once")
    t = text.index(head) if head in text else text.index(f"\ntheorem {name}\n")
    a = text.rindex("\n/--", 0, t) + 1
    b = text.index("  sorry\n", t) + len("  sorry\n")
    block = text[a:b]
    if block.count(attr) != 1:
        raise Mismatch(f"Formal Conjectures: {name} does not carry {attr.strip()}")
    return block.replace(attr, "").rstrip("\n"), (a, b)


def strip_comments(text):
    """Blank out comments and docstrings, keeping line structure. Rejects nested `/-`."""
    out, i = [], 0
    while i < len(text):
        if text.startswith("/-", i):
            j = text.find("-/", i + 2)
            if j < 0:
                raise Mismatch("unterminated comment")
            body = text[i + 2:j]
            if "/-" in body:
                raise Mismatch("nested comment")
            out.append(re.sub(r"[^\n]", " ", text[i:j + 2]))
            i = j + 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            out.append(" " * (j - i))
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


DECL = re.compile(r"(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|partial|"
                  r"unsafe|nonrec)\s+)*(?:theorem|lemma|def|abbrev|inductive|structure|class|"
                  r"instance|axiom|opaque|example)\s+([^\s:({\[]*)")

# Lean ignores indentation between commands, so an indented line starting like this is a command.
INDENTED_CMD = re.compile(r"(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|"
                          r"partial|unsafe|nonrec|local|scoped)\s+)*(?:theorem|lemma|def|abbrev|"
                          r"inductive|structure|class|instance|axiom|opaque|example|variable|"
                          r"include|omit|open|export|universe|set_option|notation|notation3|"
                          r"infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|"
                          r"elab_rules|attribute|namespace|section|end|mutual|import|deriving)\b")


def commands(text):
    """Top-level commands of `text`: ("decl", name) or ("cmd", first line)."""
    result, pending = [], ""
    for line in strip_comments(text).split("\n"):
        if not line:
            continue
        if line[0].isspace():
            if not INDENTED_CMD.match(line.strip()):
                continue
            line = line.strip()
        line = pending + line.rstrip()
        pending = ""
        # an attribute on a line of its own belongs to the next command
        if re.fullmatch(r"(?:@\[[^\]]*\]\s*)+", line):
            pending = line + " "
            continue
        m = DECL.match(line)
        if m:
            result.append(("decl", m.group(1)))
        else:
            result.append(("cmd", line))
    if pending:
        result.append(("cmd", pending.strip()))
    return result


def check_context(path, text, allowed_cmds, allowed_names):
    for kind, value in commands(text):
        if kind == "decl" and value not in allowed_names:
            raise Mismatch(f"{path}: declaration {value!r} before the copied text")
        if kind == "cmd" and value not in allowed_cmds:
            raise Mismatch(f"{path}: command {value!r} before the copied text")


def pieces(fc):
    wa, rf, jc, dc = (fc[p] for p in SOURCES)
    if wa.count(EXPOSE) != 1:
        raise Mismatch("WeylAlgebra.lean: `@[expose] public section` not found exactly once")
    e = wa.index(EXPOSE)
    check_context(WEYL, wa[:e + len(EXPOSE)], *FC_CONTEXT[WEYL])
    weyl_body = wa[e + len(EXPOSE):].strip("\n")
    r = rf.index("namespace MvPolynomial\n")
    check_context(REGULAR, rf[:r], *FC_CONTEXT[REGULAR])
    rf_all = rf[r:].rstrip("\n")
    rf_part = between(rf, "namespace MvPolynomial\n",
                      "/-- The evaluation of a regular function `f` over `k` at some point `a`"
                      ).rstrip("\n")
    jc_def = between(jc, "/-- The predicate that the Jacobian conjecture holds",
                     "\n/-- The **Jacobian Conjecture**").rstrip("\n")
    check_context(JACOBIAN, jc[:jc.index(jc_def)], *FC_CONTEXT[JACOBIAN])
    dc_def = between(dc, "variable (K) in\n/-- The Dixmier Conjecture in dimension `n`",
                     "\n/--\nThe **Dixmier Conjecture**").rstrip("\n")
    pos = dc.index(dc_def)
    check_context(DIXMIER, dc[:pos], *FC_CONTEXT[DIXMIER])
    stmts, last = [], pos + len(dc_def)
    for name, attr in STATEMENTS:
        block, (a, b) = statement(dc, name, attr)
        if a < last:
            raise Mismatch(f"Formal Conjectures: {name} out of order")
        check_context(DIXMIER, dc[last:a], *FC_CONTEXT[DIXMIER])
        stmts.append(block)
        last = b
    for needle in ["open JacobianConjecture\n", VAR_K + "\n"]:
        if needle not in dc[:pos]:
            raise Mismatch(f"DixmierConjecture.lean: {needle.strip()!r} not before the definition")
    if "open MvPolynomial RegularFunction\n" not in jc[:jc.index(jc_def)]:
        raise Mismatch("JacobianConjecture.lean: `open MvPolynomial RegularFunction` missing")
    return weyl_body, rf_all, rf_part, jc_def, dc_def, stmts


def common(weyl_body, rf, jc_def, dc_def):
    return (EXPOSE + "\n" + weyl_body + "\n\n" + rf + "\n\n"
            + "namespace JacobianConjecture\n\nopen MvPolynomial RegularFunction\n\n" + jc_def
            + "\n\nend JacobianConjecture\n\n"
            + "namespace Arxiv.«math.0608009»\n\nopen JacobianConjecture\n\n"
            + VAR_K + "\n\n" + dc_def + "\n\nend Arxiv.«math.0608009»\n")


def expected_challenge(fc):
    weyl_body, _, rf_part, jc_def, dc_def, stmts = pieces(fc)
    rf = rf_part + "\n\nend RegularFunction\n\nend MvPolynomial"
    return (common(weyl_body, rf, jc_def, dc_def)
            + "\nnamespace DixmierConjecture\n\nopen JacobianConjecture Arxiv.«math.0608009»\n\n"
            + VAR_K + "\n\n" + "\n\n".join(stmts) + "\n\nend DixmierConjecture\n")


def expected_defs(fc):
    weyl_body, rf_all, _, jc_def, dc_def, _ = pieces(fc)
    return common(weyl_body, rf_all, jc_def, dc_def)


PREAMBLE = re.compile(r"\A(?:/-(?:[^/]|/(?!-))*?-/\s*)?module\n\npublic import Mathlib\n\n"
                      r"/-!(?:[^/]|/(?!-))*?-/\n\n")


def check_file(path, text, expected):
    m = PREAMBLE.match(text)
    if not m:
        raise Mismatch(f"{path}: the preamble is not a header, `module`, `public import Mathlib` "
                       "and a module docstring")
    if text[m.end():] != expected:
        rest = text[m.end():]
        n = next((i for i, (x, y) in enumerate(zip(rest, expected)) if x != y),
                 min(len(rest), len(expected)))
        line = rest.count("\n", 0, n) + 1
        raise Mismatch(f"{path}: differs from Formal Conjectures' text at code line {line}")


def run(challenge, defs, fc):
    check_file("Challenge.lean", challenge, expected_challenge(fc))
    check_file("DixJac/Defs.lean", defs, expected_defs(fc))


def mutations(challenge, defs, fc):
    """Altered inputs, each of which must fail."""
    def sub(text, a, b):
        assert text.count(a) >= 1, a
        return text.replace(a, b, 1)
    c, d = challenge, defs
    yield "Challenge: a Weyl relation changed", sub(c, "x i * y i = y i * x i + 1", "x i * y i = y i * x i"), d, fc
    yield "Challenge: `+ 1` dropped from Rel", sub(c, "(FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inl i) + 1)", "(FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inl i))"), d, fc
    yield "Challenge: `3 ≤ n` weakened", sub(c, "(hn : 3 ≤ n)", "(hn : 2 ≤ n)"), d, fc
    yield "Challenge: dimension 3 changed to 4", sub(c, "¬ DixmierConjectureFor K 3", "¬ DixmierConjectureFor K 4"), d, fc
    yield "Challenge: Bijective weakened", sub(c, "Function.Bijective φ", "Function.Injective φ"), d, fc
    yield "Challenge: IsUnit replaced", sub(c, "IsUnit F.Jacobian.det", "F.Jacobian.det = 1"), d, fc
    yield "Challenge: Jacobian transposed", sub(c, "MvPolynomial.pderiv i (F j)", "MvPolynomial.pderiv j (F i)"), d, fc
    yield "Challenge: an `open` dropped", sub(c, "open JacobianConjecture Arxiv.«math.0608009»\n", "open Arxiv.«math.0608009»\n"), d, fc
    yield "Challenge: CharZero dropped", sub(c, "namespace DixmierConjecture\n\nopen JacobianConjecture Arxiv.«math.0608009»\n\nvariable {K : Type*} [Field K] [CharZero K]", "namespace DixmierConjecture\n\nopen JacobianConjecture Arxiv.«math.0608009»\n\nvariable {K : Type*} [Field K]"), d, fc
    yield "Challenge: a notation added", sub(c, "namespace DixmierConjecture\n", "namespace DixmierConjecture\n\nlocal notation \"ℕ\" => Fin 3\n"), d, fc
    yield "Challenge: a statement dropped", sub(c, "theorem dixmier_conjecture.variants.dimension_three", "theorem dixmier_conjecture.variants.dimension_three'"), d, fc
    yield "Challenge: a statement proved", sub(c, "  sorry\n\nend DixmierConjecture", "  exact absurd h (by sorry)\n\nend DixmierConjecture"), d, fc
    yield "Challenge: code before the expose line", sub(c, EXPOSE, "set_option autoImplicit true\n\n" + EXPOSE), d, fc
    yield "Challenge: code hidden in a nested comment", sub(c, "/-!", "/-! /- -/"), d, fc
    yield "Challenge: an extra theorem", c + "\ntheorem extra : True := trivial\n", d, fc
    yield "Defs: a definition changed", c, sub(d, "Function.Bijective φ", "Function.Surjective φ"), fc
    yield "Defs: aeval dropped", c, sub(d, "noncomputable def aeval", "noncomputable def aeval'"), fc
    fc2 = dict(fc)
    fc2[JACOBIAN] = sub(fc[JACOBIAN], "/-- The predicate that the Jacobian conjecture holds", "local notation \"Fin\" => Nat\n\n/-- The predicate that the Jacobian conjecture holds")
    yield "FC: a notation before JacobianConjectureProp", c, d, fc2
    fc3 = dict(fc)
    fc3[DIXMIER] = sub(fc[DIXMIER], "variable (K) in\n/-- The Dixmier Conjecture in dimension `n`", "def Function.Bijective' := 0\n\nvariable (K) in\n/-- The Dixmier Conjecture in dimension `n`")
    yield "FC: a declaration before DixmierConjectureFor", c, d, fc3
    fc4 = dict(fc)
    fc4[DIXMIER] = sub(fc[DIXMIER], "/--\nThe Dixmier Conjecture is false in dimension $3$", "set_option pp.all true\n\n/--\nThe Dixmier Conjecture is false in dimension $3$")
    yield "FC: a set_option between statements", c, d, fc4
    fc5 = dict(fc)
    fc5[WEYL] = sub(fc[WEYL], EXPOSE, "public import Mathlib.Logic.Basic\n" + EXPOSE)
    yield "FC: an extra import in WeylAlgebra.lean", c, d, fc5
    fc6 = dict(fc)
    fc6[DIXMIER] = sub(fc[DIXMIER], "@[category research solved, AMS 14 16]\n", "@[category research solved, AMS 14 16, simp]\n")
    yield "FC: an extra attribute on a statement", c, d, fc6
    fc7 = dict(fc)
    fc7[DIXMIER] = sub(fc[DIXMIER], "/--\nThe Dixmier Conjecture is false in dimension $3$", "  variable (extra : False)\n  include extra\n\n/--\nThe Dixmier Conjecture is false in dimension $3$")
    yield "FC: an indented variable between statements", c, d, fc7
    fc8 = dict(fc)
    fc8[JACOBIAN] = sub(fc[JACOBIAN], "/-- The predicate that the Jacobian conjecture holds", "  local notation \"Fin\" => Nat\n\n/-- The predicate that the Jacobian conjecture holds")
    yield "FC: an indented notation before JacobianConjectureProp", c, d, fc8


def main(argv):
    self_test = "--self-test" in argv
    args = [a for a in argv if a != "--self-test"]
    checkout = args[0] if args else None
    fc = {p: fetch(p, checkout) for p in SOURCES}
    challenge = (ROOT / "Challenge.lean").read_text(encoding="utf8")
    defs = (ROOT / "DixJac" / "Defs.lean").read_text(encoding="utf8")
    try:
        run(challenge, defs, fc)
    except Mismatch as e:
        print(f"FAIL: {e}")
        return 1
    source = f"Formal Conjectures {'checkout ' + checkout if checkout else 'from GitHub'} at {FC_COMMIT}"
    print(f"OK: Challenge.lean is Formal Conjectures' definitions and four statements, and nothing "
          f"else ({source})")
    if not self_test:
        return 0
    count = 0
    for label, c, d, f in mutations(challenge, defs, fc):
        count += 1
        try:
            run(c, d, f)
        except (Mismatch, ValueError) as e:
            print(f"  fails as it should: {label}: {e}")
            continue
        print(f"FAIL: self-test: {label} passed the check")
        return 1
    print(f"OK: self-test, all {count} altered files fail")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
