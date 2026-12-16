# Divergence of the extra tile count in square coverings

## Original statement

For every nonnegative integer $K$, is it true that for all sufficiently large integers $n$ no square of side $L>n$ can be covered with at most $n^2+K$ unit squares?

## Source or original work

Soifer prints a lower bound in asymptotic notation on page 382. We follow Sira Sriswasdi’s explicit interpretation in Section 1 that a bounded excess cannot suffice.

## Definitions and assumptions

Use closed unit squares with independent rotations and translations. Overlaps and protrusions are allowed. The entire closed target must be covered.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Covering a square with unit squares

https://web.archive.org/web/20260608144240id_/https://www.openproblemgarden.org/op/covering_a_square_with_unit_squares

File SHA-256: 046dae8c2af764aa0dc8651da4d5a9a449ba53e6607f1825e37122be2aea612d

Open Problem Garden, node 37327, Discussion, lower bound conjecture

Alexander Soifer in [S] raises the question of the smallest number $ \Pi (n) $ of unit squares that can cover a square of side $ n+\epsilon $. He conjectures the asymptotic lower bound $ n^2+O(1) $.
