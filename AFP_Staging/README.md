# Local AFP entry staging

Build the staged sessions with Isabelle2026 and the matching AFP checkout.
Use the AFP copies of Gelfond–Schneider and its prerequisites.

## Staged sessions

| Entry | Role | State |
| --- | --- | --- |
| `Bounded_Integer_Kernels` | Sharp integer Siegel lemma used by GS and Roth | In the AFP |
| `Finite_Embedding_Bounds` | House, coordinate recovery, and embedding-kernel bounds | In the AFP |
| `Gelfond_Schneider` | Gelfond–Schneider transcendence theorem | In the AFP |
| `Multivariate_Hasse_Derivatives` | Multivariate polynomial translation, Taylor coefficients, and Hasse derivative calculus | Standalone session, PDF, and Roth integration passed on 28 November 2026 |
| `Multivariate_Polynomial_Heights` | Primitive integral representatives and projective heights for rational multivariate polynomials | Standalone session, PDF, and Roth integration builds passed on 28 November 2026 |
| `Polynomial_Wronskians` | Univariate and generalized multivariate Hasse Wronskians via Kronecker substitution | Standalone session, PDF, and Roth integration passed on 28 November 2026 |
| `Roth_Diophantine_Approximation` | Rational Roth theorem | Submitted to the AFP |
| `Bivariate_Resultants` | Bivariate specialisation, derivative multiplicity, and pair resultants | Session and PDF checked with `No_Siegel` on 29 December 2026 |
| `Primitive_Real_Characters` | Primitive real-character classification and fundamental discriminants | Session and PDF checked with `No_Siegel` on 29 December 2026 |
| `Stokes` | Manifold Stokes theorem | Submitted to the AFP |
| `Green_Cauchy_Pompeiu` | Planar Green, winding, and Cauchy–Pompeiu | Standalone session and PDF passed on 12 November 2026 |
| [Large_Cardinals](Large_Cardinals/README.md) | Large cardinals, Aronszajn trees, graph colouring and partition relations for pairs | Staged. Session and PDF built with Isabelle2026 |
| [Constructible_Universe](Constructible_Universe/document/root.tex) | Absoluteness of the constructible hierarchy, L ⊨ ZFC + V = L, and Scott’s theorem that a measurable cardinal implies V ≠ L | Session and PDF built with Isabelle2026. [Inner-model theorem](Constructible_Universe/Constructible_Choice.thy) · [Scott’s theorem](Constructible_Universe/Scott.thy) |

The joint submission consists of [No_Siegel](../No_Siegel/document/root.tex)
and its two local prerequisites, [Bivariate_Resultants](Bivariate_Resultants/document/root.tex)
and [Primitive_Real_Characters](Primitive_Real_Characters/document/root.tex).

## Distinctness and deferred candidates

* **Planar Green and Cauchy–Pompeiu.** The split entry has 20 theories and
  imports `Stokes_Local` and `Smooth_Cutoff` from Stokes. The existing AFP
  `Green` entry proves a type-II Green theorem for graph-bounded domains; this
  entry includes rectangular-union boundary cancellation, absolutely
  continuous winding, and Cauchy–Pompeiu formulas. The public statements
  appear distinct, but their proof arguments need an editorial overlap review
  before submission.
* **Hasse derivatives and weighted index.** Roth develops the weighted index in
  `Disjoint_Index` and `Roth_Index_Count`, using `Multivariate_Hasse_Derivatives`.
  Assess the public interface and overlap with AFP's polynomial libraries before extracting it. The Wronskian and determinant
  estimates remain part of Roth's proof unless a separate application
  warrants another entry.

`Roth_Hancl_Rucki` is an integration bridge to an existing AFP theorem locale.
It is better prepared as an update or companion to that entry than presented
as an independent mathematical submission.
