(* ------------------------------------------------------------------------
   IND-CCA security of the XtM variant with aggregated tags  (XtM')

   Appendix A.1 of paper/main.tex: the ciphertext is c1 || c2 || (t1 + t2)
   with the two tags XORed together.  This is the aggregated-tag theory of
   Generic.ec with XOR as the group operation on tags.  The bound is that
   of Theorem 1.
   ------------------------------------------------------------------------ *)
require import AllCore Real StdOrder.
(*---*) import RealOrder.
require Generic.

(* key material and the canonical MAC, all abstract *)
clone import Generic.XtMGen as X.

(* XOR on tags *)
op txor  : tag -> tag -> tag.
op tzero : tag.
axiom txorC : commutative txor.
axiom txorA : associative txor.
axiom txorK (t : tag) : txor t t = tzero.
axiom txor0 (t : tag) : txor t tzero = t.

type pkey1, skey1, ctxt1.
type pkey2, skey2, ctxt2.

op decaps1 : skey1 -> ctxt1 -> (key * mkey) option.
op decaps2 : skey2 -> ctxt2 -> (key * mkey) option.

(* the MAC message c1 || c2 *)
op encode : ctxt1 -> ctxt2 -> msg.
axiom encode_inj (c1 c1' : ctxt1) (c2 c2' : ctxt2) :
  encode c1 c2 = encode c1' c2' => c1 = c1' /\ c2 = c2'.

(* XtM': tag component MAC(k1^m, c1 || c2) + MAC(k2^m, c1 || c2) *)
clone X.Agg as AG with
  type pkey1  <- pkey1,  type skey1 <- skey1, type ctxt1 <- ctxt1,
  type pkey2  <- pkey2,  type skey2 <- skey2, type ctxt2 <- ctxt2,
  op   decaps1 <- decaps1,
  op   decaps2 <- decaps2,
  op   encode  <- encode,
  op   tadd    <- txor,
  op   tneg    <- idfun,
  op   tzero   <- tzero,
  op   ctag    <- (fun (k1 k2 : mkey) (m : msg) => txor (mac k1 m) (mac k2 m))
  proof *.
realize encode_inj by exact encode_inj.
realize taddC by exact txorC.
realize taddA by exact txorA.
realize tadd0 by exact txor0.
realize taddN by move=> x; rewrite /idfun /= txorK.
realize ctag_mac by done.

(* the construction, its games and reductions, in the paper's notation:
   AG.F.P.XtM (K1, K2)        XtM'[KEM1, KEM2, MAC]
   AG.F.P.B1 (K2, A)          B1' ;  AG.F.P.B1 (K2, AG.F.P.RandK(A))       B1''
   AG.F.P.B4 (K1, K2, A)      B3' ;  AG.F.P.B4 (K1, K2, AG.F.P.RandK(A))   B3''
   AG.F.PM.B1 (K1, AG.F.Swap(A))     B2' and, with AG.F.PM.RandK,        B2''
   AG.F.PM.B4 (K2, K1, ...)   the MAC reductions when relying on KEM2       *)

section THEOREM.

declare module K1 <: AG.F.P.KEM1.Scheme{-AG.F.P.V, -AG.F.PM.V,
                                        -AG.F.P.KEM1.OCCA, -AG.F.P.KEM2.OCCA,
                                        -AG.F.PM.KEM1.OCCA, -AG.F.PM.KEM2.OCCA,
                                        -AG.F.P.XtMK.OCCA, -AG.F.PM.XtMK.OCCA, -OVer}.
declare module K2 <: AG.F.P.KEM2.Scheme{-AG.F.P.V, -AG.F.PM.V,
                                        -AG.F.P.KEM1.OCCA, -AG.F.P.KEM2.OCCA,
                                        -AG.F.PM.KEM1.OCCA, -AG.F.PM.KEM2.OCCA,
                                        -AG.F.P.XtMK.OCCA, -AG.F.PM.XtMK.OCCA, -OVer, -K1}.
declare module A  <: AG.F.P.XtMK.Adversary{-AG.F.P.V, -AG.F.PM.V,
                                           -AG.F.P.KEM1.OCCA, -AG.F.P.KEM2.OCCA,
                                           -AG.F.PM.KEM1.OCCA, -AG.F.PM.KEM2.OCCA,
                                           -AG.F.P.XtMK.OCCA, -AG.F.PM.XtMK.OCCA, -OVer,
                                           -K1, -K2}.

declare axiom K1_keygen_ll : islossless K1.keygen.
declare axiom K1_encaps_ll : islossless K1.encaps.
declare axiom K2_keygen_ll : islossless K2.keygen.
declare axiom K2_encaps_ll : islossless K2.encaps.
declare axiom A_ll : forall (O <: AG.F.P.XtMK.CCA_Oracle{-A}),
  islossless O.dec => islossless A(O).guess.

(* Theorem 1 for XtM' *)
lemma theorem_xor &m :
  `| Pr[AG.F.P.XtMK.INDCCA(AG.F.P.XtM(K1, K2), A).main(false) @ &m : res]
     - Pr[AG.F.P.XtMK.INDCCA(AG.F.P.XtM(K1, K2), A).main(true) @ &m : res] |
  <= 2%r * ( Pr[AG.F.P.KEM1.CorrectnessError(K1).main() @ &m : res]
           + Pr[AG.F.P.KEM2.CorrectnessError(K2).main() @ &m : res]
           + minr
               (maxr `| Pr[AG.F.P.KEM1.INDCCA(K1, AG.F.P.B1(K2, A)).main(false) @ &m : res]
                        - Pr[AG.F.P.KEM1.INDCCA(K1, AG.F.P.B1(K2, A)).main(true) @ &m : res] |
                     `| Pr[AG.F.P.KEM1.INDCCA(K1, AG.F.P.B1(K2, AG.F.P.RandK(A))).main(false) @ &m : res]
                        - Pr[AG.F.P.KEM1.INDCCA(K1, AG.F.P.B1(K2, AG.F.P.RandK(A))).main(true) @ &m : res] |)
               (maxr `| Pr[AG.F.P.KEM2.INDCCA(K2, AG.F.PM.B1(K1, AG.F.Swap(A))).main(false) @ &m : res]
                        - Pr[AG.F.P.KEM2.INDCCA(K2, AG.F.PM.B1(K1, AG.F.Swap(A))).main(true) @ &m : res] |
                     `| Pr[AG.F.P.KEM2.INDCCA(K2, AG.F.PM.B1(K1, AG.F.PM.RandK(AG.F.Swap(A)))).main(false) @ &m : res]
                        - Pr[AG.F.P.KEM2.INDCCA(K2, AG.F.PM.B1(K1, AG.F.PM.RandK(AG.F.Swap(A)))).main(true) @ &m : res] |)
           + maxr
               (maxr Pr[OTSUFCMAM(AG.F.P.B4(K1, K2, A)).main() @ &m : res]
                     Pr[OTSUFCMAM(AG.F.P.B4(K1, K2, AG.F.P.RandK(A))).main() @ &m : res])
               (maxr Pr[OTSUFCMAM(AG.F.PM.B4(K2, K1, AG.F.Swap(A))).main() @ &m : res]
                     Pr[OTSUFCMAM(AG.F.PM.B4(K2, K1, AG.F.PM.RandK(AG.F.Swap(A)))).main() @ &m : res]) ).
proof.
have := AG.F.theorem K1 K2 A K1_keygen_ll K1_encaps_ll K2_keygen_ll K2_encaps_ll A_ll &m.
by rewrite /minr /maxr /= /#.
qed.

end section THEOREM.
