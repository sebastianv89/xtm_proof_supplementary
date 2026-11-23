# EasyCrypt proofs of the XtM theorems

Machine-checked proofs of the hybrid IND-CCA security of the
XOR-then-MAC combiner of `paper/main.tex` and of its variants:

| File | Construction | Result |
|------|--------------|--------|
| `Generic.ec` | any combiner `(c1, c2, mktag k1^m k2^m c1 c2)` with canonical tag check | Lemma 1 (`Proof.lemma1`), Lemma 2 and the hybrid theorem (`Full.theorem`), the aggregated-tag family (`Agg`) |
| `XtM.ec` | XtM, tags `(t1, t2)` (Listing 3) | `theorem1` = Theorem 1 |
| `XtMXor.ec` | XtM', tag `t1 + t2` (Appendix A.1) | `theorem_xor`, the bound of Theorem 1 |
| `XtMWC.ec` | XtM'', Wegman-Carter tag `(a1 + a2) m + b1 + b2` (Appendix A.2) | `theorem_wc`, the bound of Theorem 1 w.r.t. the Wegman-Carter MAC |
| `XtNM.ec` | XtNM, nested tags `t2 = MAC(k2^m, c1 ‖ c2 ‖ t1)` (Section 5) | `theorem_xtnm` = the theorem of Section 5 |

Check everything with

```
for f in Generic XtM XtMXor XtMWC XtNM; do easycrypt compile easycrypt/$f.ec || break; done
```

(tested with EasyCrypt `r2026.09-68-g26b6596`, provers Alt-Ergo 2.6.0,
CVC5 1.0.8, Z3 4.12.6; about ten seconds in total).  There are no
`admit`s.  The instance files `require Generic`, so they must be checked
from the repository root or with `-I easycrypt`.

## The generic proof

All four combiners encapsulate as

```
(k1^s ‖ k1^m, c1) <- KEM1.Encaps(pk1);  (k2^s ‖ k2^m, c2) <- KEM2.Encaps(pk2)
return (k1^s + k2^s, (c1, c2, mktag k1^m k2^m c1 c2))
```

and decapsulate by recomputing the tag component `mktag` from the two
decapsulated keys.  The games G0 .. G7 of Lemma 1 and the reductions `B1`
(to KEM1) and `B4` (to the MAC) are the same for all of them; only the
step G2 -> G3 looks inside `mktag`.  The abstract theory `XtMGen.Proof`
therefore proves Lemma 1 once, for an abstract `mktag` together with an
interface describing how `B4` simulates the tag check with a single
Verify query:

* `mstar k2^m c1 c2` is the message `B4` submits to its challenger and
  `build k2^m c1 c2 t` the tag component of `c*` given the challenge tag
  (`mktag_build`);
* the check `mktag k1^m k2^m c1 c2 = t` is one Verify query on
  `(qmsg, qtag)` under `k1^m` plus a condition `side` that `B4` checks
  itself (`check_split`);
* an accepted query that is not `c*` is a forgery (`query_fresh`).

The flag `fix2` says whether G1 also replaces the decapsulation of `c2*`
by `k2*`.  When it does not, `delta_2` disappears from Lemma 1; this is
what the nested variant exploits.  `XtMGen.Full` glues two instances of
`Proof` together (the construction and its mirror image, with the roles
of the KEMs exchanged, related by the `Swap` adversary wrapper) into
Lemma 2 and the hybrid theorem.  `XtMGen.Agg` instantiates `Full` for
tags aggregated in a commutative group, which covers both XtM' (XOR) and
XtM'' (field addition, using `(a1 + a2) m + (b1 + b2) = (a1 m + b1) +
(a2 m + b2)`).

## Statements

`XtM.theorem1`: for any `K1`, `K2` (with lossless key generation and
encapsulation) and any lossless adversary `A`,

```
|Pr[INDCCA(XtM(K1,K2), A).main(false)] - Pr[INDCCA(XtM(K1,K2), A).main(true)]|
  <= 2 * ( delta_1 + delta_2
         + min { max {Adv_KEM1(B1'), Adv_KEM1(B1'')},
                 max {Adv_KEM2(B2'), Adv_KEM2(B2'')} }
         + max { Adv_MAC(B4'), Adv_MAC(B4''), Adv_MAC(B5'), Adv_MAC(B5'') } )
```

where `delta_i = Pr[CorrectnessError(Ki).main()]` and the reductions are
explicit modules: `B1' = F.P.B1(K2, A)`, `B1'' = F.P.B1(K2, F.P.RandK(A))`,
`B4' = F.P.B4(K1, K2, A)`, `B4'' = F.P.B4(K1, K2, F.P.RandK(A))`, and the
`B2`/`B5` ones are the same modules of the mirror clone `F.PM` run on
`F.Swap(A)`.  The paper's `argmax` over two adversaries is rendered as
the maximum of their advantages, and its `B3` as the maximum over the
four MAC reductions.  `XtMXor.theorem_xor` and `XtMWC.theorem_wc` have
the same shape.

`XtNM.theorem_xtnm`:

```
  <= 2 * ( delta_2
         + min { delta_1 + max {Adv_KEM1(B1'), Adv_KEM1(B1'')},
                 max {Adv_KEM2(B2'), Adv_KEM2(B2'')} }
         + max { Adv_MAC(B3'), Adv_MAC(B3''), Adv_MAC(B3'''), Adv_MAC(B3'''') } )
```

## Modelling choices

* Decapsulation is a deterministic operator (`decaps1`, `decaps2`,
  `xtm_decaps`); key generation and encapsulation are procedures.  The
  paper notes that Decaps is deterministic.
* KEM keys are pairs `(k^s, k^m)`; the IND-CCA key distribution of the
  component KEMs is ``dkey `*` dmkey``, that of the combiner is `dkey`.
* The MAC is canonical: `Verify(k, m, t) = (mac k m = t)`; the MAC key is
  sampled from `dmkey`, the distribution of the MAC part of a KEM key.
  For XtM'' the MAC is `mac (a, b) m = a * m + b` over an abstract field
  with key distribution ``dfe `*` dfe``, and the theorem is in terms of
  the OT-SUF-CMA-M advantage against that MAC (its information-theoretic
  bound of `1/|F|` per verification query is not formalised).
* MAC messages `c1 ‖ c2` and `c1 ‖ c2 ‖ t1` are `encode c1 c2` and
  `encode2 c1 c2 t1` for injective encodings (the paper assumes
  fixed-size components, which gives injectivity; for XtM'' the encoding
  is into the field, which is the paper's remark on the size of F).
* The games with uniform `k*` (G4 .. G7) are not separate modules: they
  are the games with real `k*` run against `RandK(A)`, which discards the
  key it is given and runs `A` on a fresh uniform key.  This is why every
  reduction appears twice (on `A` and on `RandK(A)`), exactly as `B1'`,
  `B1''` and `B4'`, `B4''` in the paper.
* Hypotheses: `keygen`/`encaps` of both KEMs and `A` are lossless, and
  `A`, `K1`, `K2` do not share state with each other or with the games.

## Relation to the paper's games

G1 is the one of the revised Listing 4: the decapsulation of `c_i*` is
`k_i*` itself (for `i = 1`, and for `i = 2` when `fix2` holds), rather
than a rejection when `Decaps(sk_i, c_i*) <> k_i*`, which the reduction
to KEM1 could not simulate.  The listings of Appendix A still show the
old form of G1.

For XtNM the proof relying on KEM2 (the mirror instance, `fix2 = false`)
decapsulates `c1` honestly in every game: a query `(c1, c2*, t1, t2)`
that passes the check has `t2 = MAC(k2^m*, c1 ‖ c2* ‖ t1)`, which is a
forgery unless `(c1, t1) = (c1*, t1*)`, i.e. unless the query is `c*`.
Hence `delta_1` only appears in the branch relying on KEM1.

Not formalised: running-time claims and the count of verification
queries made by the MAC adversary.
