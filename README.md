# Kourovka Notebook Problem 20.52

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-18-000126.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000126)
[PALOMAR-2026-12-18-000126](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000126)

**The first missing positive level is 16384.** Write $k(G)$ for the number of
conjugacy classes of a finite group. No group of odd order has
$|G|-k(G)=262144=16\cdot 16384$. Every smaller positive multiple of 16 occurs,
so D. MacHale's question has a negative answer.

[H. Jiao](https://github.com/MortisQAQ/kourovka-20-52) announced the negative
answer on 28 November 2026 with a computer-assisted argument using character
theory and the Feit–Thompson theorem. This Lean 4 proof draws on Jiao's use
of sections and cyclic actions. The finite sieve proves the solvability
needed for this one deficiency and counts commuting pairs directly, without
Feit–Thompson or character theory.

## Statements

[Challenge.lean](Challenge.lean) imports only `Mathlib.GroupTheory.ClassEquation`.
[Solution.lean](Solution.lean) proves the same three statements in namespace
`Kourovka2052`. It imports the proof library independently of Challenge.

| Declaration | Claim |
| --- | --- |
| `not_kourovka_20_52` | Negation of the entire [Formal Conjectures question](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Kourovka/20_52.lean). |
| `below_16384` | For each $0<m<16384$ a finite nonabelian group of odd order realizes $16m$. |
| `first_missing` | The set of positive integers for which no such group exists has least element 16384. |

The stronger fixed-deficiency theorem [`no_262144`](Kourovka2052/Disproof.lean)
needs no noncommutativity hypothesis. The result leaves open which larger
levels are missing.

## Proof guide

1. **Bound the order.** Put $n=|G|$ and $k=k(G)$. Counting commuting pairs
   gives commuting probability $k/n$. In a nonabelian odd-order group the
   center has index at least nine and noncentral classes have at least three
   elements. Thus $27k\le 11n$. At the target $n=k+262144$ this puts $n$ in
   $[262145,442368]$ and forces $\gcd(n,k)=1$.
   See [Bounds](Kourovka2052/Bounds.lean).
2. **Prove solvability within the bound.** Commuting probability can only
   increase on passage to a subgroup or quotient. A nonsolvable target would
   therefore have a nonabelian simple section meeting a lower bound on that
   probability. Sylow numbers, transfer and faithful coset actions restrict
   its order. [SimpleData](Kourovka2052/SimpleData.lean) certifies the finite
   search. [Solvable](Kourovka2052/Solvable.lean) treats order 7371 separately
   and proves `target_solvable`.
3. **Count stable classes.** For a normal subgroup $B$ of prime index $p$
   in $X$, let $f$ count the conjugacy classes of $B$ fixed by $X$. Counting
   commuting pairs inside and outside $B$ gives
   $p k(X)=k(B)+(p^2-1)f$, even for nonsplit extensions.
   [Prime](Kourovka2052/Prime.lean) and [Congruence](Kourovka2052/Congruence.lean)
   yield divisibility by three of the target order. The possible orders are
   now $262149+6j$ for $0\le j<30037$.
4. **Exclude every remaining order.** [TopData](Kourovka2052/TopData.lean)
   proves that a target belongs to a list of 113 orders. For smaller groups
   the 251 rows in [RowData](Kourovka2052/RowData.lean) bound possible class
   numbers. Each row contains every actual value, so extra values are harmless.
   [Exclusions](Kourovka2052/Exclusions.lean) rules out 106 orders.
   The remaining seven use the arguments below. [Disproof](Kourovka2052/Disproof.lean)
   proves coverage of the full list.

   | Orders | Argument |
   | --- | --- |
   | 262521, 263655 | [Successive normal Sylow subgroups](Kourovka2052/Peel.lean) |
   | 263169 | [Action on a kernel of order 361 and stable classes](Kourovka2052/Case263169.lean) |
   | 264627, 273375 | [Bounds for two-prime orders](Kourovka2052/Last.lean) |
   | 268119 | [Power map on conjugacy classes](Kourovka2052/Power.lean) |
   | 269325 | [Intersecting subgroups of index three](Kourovka2052/Overlap.lean) |

5. **Construct all smaller levels.** Write $m=2^j u$ with $u$ odd.
   Below 16384 we have $j\le13$. [ClassNumber](Kourovka2052/ClassNumber.lean)
   constructs witnesses for these exponents. Taking the direct product with a
   cyclic group of order $u$ multiplies both order and class number by $u$.
   For example, at $m=1024$ two factors with order and class count $(81,17)$
   and $(205,13)$ give $16605-221=16384$. This is a deficiency of 16384,
   distinct from the missing **level** 16384.

The numerical hints in the data modules have no authority on their own.
[Check](Kourovka2052/Check.lean), [Rows](Kourovka2052/Rows.lean) and
[Program](Kourovka2052/Program.lean) connect the checks to the group-theoretic
claims. Lean verifies the actual certificates by `decide +kernel`. No GAP
installation, group catalogue, generator or external search result is a proof
premise.

## Verification

Use Lean 4.36.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json).
From the repository root on Linux with Python 3 and Bubblewrap installed, run

```sh
lake exe cache get
lake --wfail build
lake env lean scripts/Audit.lean
scripts/verify-comparator.sh
```

The audit checks the three results and every project declaration, including
private and auxiliary declarations. The shell script adds the bundled con-ron and nanoda executables to a temporary
configuration and runs Lake Comparator with Lean's default kernel as well.
The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.
The three deliberate placeholders are confined to Challenge.

Local replay passed with all three kernels using `--inadvisably-no-sandbox`
because the host denied Bubblewrap's user namespace setup. This mode runs
project code without isolation. Use the sandboxed default for independent
verification. The manual [Palomar workflow](.github/workflows/palomar-preflight.yml)
is a separate hosted check.

## Sources and contributions

- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v50), Problem 20.52,
  proposed by D. MacHale.
- S. M. Buckley and D. MacHale, [Conjugate deficiency in finite groups](https://www.irishmathsoc.org/bull71/Buckley.pdf)
  (2013), Problem 5 and the reduction to powers of two.
- A. Ferudun, [Groups of Odd Order with Conjugate Deficiency 16m](https://doi.org/10.5281/zenodo.23685552)
  (2026), Theorem 1.2 and Table 1 for the positive range.
- Earlier Lean proofs cover [odd levels and odd 2-adic valuations](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000085)
  by Marcos Martín Salvador and [the family $m=2^{3^r-1}$](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000062)
  by Ariel Ben Avi (arielbenavi).

See [formalization.yaml](formalization.yaml) for provenance and review scope.

Licensed under [Apache-2.0](LICENSE).
