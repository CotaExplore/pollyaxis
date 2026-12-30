# Binder shadowing

[Pollyaxis research](README.md) · Investigation 32

Identical spellings in nested scopes require the reader to identify the declaration meant by each occurrence.

[Related engine code](../src/lib/pollyaxis/bindings.ts)

Specification sections listing this investigation in Appendix A.1 — [3](../specification/README.md#section-3), [10](../specification/README.md#section-10), [11](../specification/README.md#section-11).

## Sources cited for this investigation

- Python Software Foundation, *Operator precedence*. https://docs.python.org/3/reference/expressions.html#operator-precedence
- Agda, *Mixfix Operators*. https://agda.readthedocs.io/en/latest/language/mixfix-operators.html
- Lean Language Reference, *Precedence*. https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Precedence/
- SMT-LIB Standard. https://smt-lib.org/language.shtml
