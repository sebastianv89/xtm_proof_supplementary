(* ------------------------------------------------------------------------
   IND-CCA security of the XOR-then-MAC KEM combiner  XtM[KEM1, KEM2, MAC]

   Theorem 1 ("Hybrid IND-CCA security of XtM") of paper/main.tex, as an
   instance of the generic proof in Generic.ec: the tag component of a
   ciphertext c1 || c2 || t1 || t2 is the pair (t1, t2) of the two MACs of
   the message c1 || c2, which is `encode c1 c2' for an injective `encode'.
   ------------------------------------------------------------------------ *)
require import AllCore Real StdOrder.
(*---*) import RealOrder.
require Generic.

(* key material and the canonical MAC, all abstract *)
clone import Generic.XtMGen as X.

type pkey1, skey1, ctxt1.
type pkey2, skey2, ctxt2.

op decaps1 : skey1 -> ctxt1 -> (key * mkey) option.
op decaps2 : skey2 -> ctxt2 -> (key * mkey) option.

(* the MAC message c1 || c2 *)
op encode : ctxt1 -> ctxt2 -> msg.
axiom encode_inj (c1 c1' : ctxt1) (c2 c2' : ctxt2) :
  encode c1 c2 = encode c1' c2' => c1 = c1' /\ c2 = c2'.

(* XtM: tag component (t1, t2) = (MAC(k1^m, c1 || c2), MAC(k2^m, c1 || c2)).
   The MAC reduction submits c1 || c2, replaces t1 by the challenge tag,
   verifies t1 through its oracle and t2 itself. Its mirror image is the
   same with the roles of the two KEMs exchanged, so swtg swaps the pair.  *)
clone X.Full as F with
  type pkey1  <- pkey1,  type skey1 <- skey1, type ctxt1 <- ctxt1,
  type pkey2  <- pkey2,  type skey2 <- skey2, type ctxt2 <- ctxt2,
  op   decaps1 <- decaps1,
  op   decaps2 <- decaps2,
  type tg     <- tag * tag,
  op   mktag  <- (fun (km1 km2 : mkey) (c1 : ctxt1) (c2 : ctxt2) =>
                    (mac km1 (encode c1 c2), mac km2 (encode c1 c2))),
  op   swtg   <- (fun (t : tag * tag) => (t.`2, t.`1)),
  op   fix2A  <- true,
  op   mstarA <- (fun (_ : mkey) (c1 : ctxt1) (c2 : ctxt2) => encode c1 c2),
  op   buildA <- (fun (km2 : mkey) (c1 : ctxt1) (c2 : ctxt2) (t : tag) =>
                    (t, mac km2 (encode c1 c2))),
  op   qmsgA  <- (fun (_ : mkey) (c1 : ctxt1) (c2 : ctxt2) (_ : tag * tag) => encode c1 c2),
  op   qtagA  <- (fun (_ : mkey) (_ : ctxt1) (_ : ctxt2) (t : tag * tag) => t.`1),
  op   sideA  <- (fun (km2 : mkey) (c1 : ctxt1) (c2 : ctxt2) (t : tag * tag) =>
                    mac km2 (encode c1 c2) = t.`2),
  op   fix2B  <- true,
  op   mstarB <- (fun (_ : mkey) (c2 : ctxt2) (c1 : ctxt1) => encode c1 c2),
  op   buildB <- (fun (km1 : mkey) (c2 : ctxt2) (c1 : ctxt1) (t : tag) =>
                    (t, mac km1 (encode c1 c2))),
  op   qmsgB  <- (fun (_ : mkey) (c2 : ctxt2) (c1 : ctxt1) (_ : tag * tag) => encode c1 c2),
  op   qtagB  <- (fun (_ : mkey) (_ : ctxt2) (_ : ctxt1) (t : tag * tag) => t.`1),
  op   sideB  <- (fun (km1 : mkey) (c2 : ctxt2) (c1 : ctxt1) (t : tag * tag) =>
                    mac km1 (encode c1 c2) = t.`2)
  proof *.
realize swtgK by move=> [t1 t2].
realize mktag_buildA by done.
realize check_splitA by move=> km1 km2 c1 c2 [t1 t2] /#.
realize query_freshA by smt(encode_inj).
realize mktag_buildB by done.
realize check_splitB by move=> km2 km1 c2 c1 [t1 t2]; rewrite /F.mktagB /#.
realize query_freshB by rewrite /F.mktagB /=; smt(encode_inj).

(* the construction, its games and reductions, in the paper's notation:
   F.P.XtM (K1, K2)        XtM[KEM1, KEM2, MAC]
   F.P.B1 (K2, A)          B1' ;  F.P.B1 (K2, F.P.RandK(A))           B1''
   F.P.B4 (K1, K2, A)      B4' ;  F.P.B4 (K1, K2, F.P.RandK(A))       B4''
   F.PM.B1 (K1, F.Swap(A)) B2' ;  F.PM.B1 (K1, F.PM.RandK(F.Swap(A))) B2''
   F.PM.B4 (K2, K1, ...)   the MAC reductions of Lemma 2                *)

section THEOREM.

declare module K1 <: F.P.KEM1.Scheme{-F.P.V, -F.PM.V, -F.P.KEM1.OCCA, -F.P.KEM2.OCCA,
                                     -F.PM.KEM1.OCCA, -F.PM.KEM2.OCCA,
                                     -F.P.XtMK.OCCA, -F.PM.XtMK.OCCA, -OVer}.
declare module K2 <: F.P.KEM2.Scheme{-F.P.V, -F.PM.V, -F.P.KEM1.OCCA, -F.P.KEM2.OCCA,
                                     -F.PM.KEM1.OCCA, -F.PM.KEM2.OCCA,
                                     -F.P.XtMK.OCCA, -F.PM.XtMK.OCCA, -OVer, -K1}.
declare module A  <: F.P.XtMK.Adversary{-F.P.V, -F.PM.V, -F.P.KEM1.OCCA, -F.P.KEM2.OCCA,
                                        -F.PM.KEM1.OCCA, -F.PM.KEM2.OCCA,
                                        -F.P.XtMK.OCCA, -F.PM.XtMK.OCCA, -OVer, -K1, -K2}.

declare axiom K1_keygen_ll : islossless K1.keygen.
declare axiom K1_encaps_ll : islossless K1.encaps.
declare axiom K2_keygen_ll : islossless K2.keygen.
declare axiom K2_encaps_ll : islossless K2.encaps.
declare axiom A_ll : forall (O <: F.P.XtMK.CCA_Oracle{-A}),
  islossless O.dec => islossless A(O).guess.

(* Theorem 1 of the paper: B1 and B2 are the better of the two reductions
   to KEM1 (resp. KEM2), and B3 the best of the four reductions to the MAC *)
lemma theorem1 &m :
  `| Pr[F.P.XtMK.INDCCA(F.P.XtM(K1, K2), A).main(false) @ &m : res]
     - Pr[F.P.XtMK.INDCCA(F.P.XtM(K1, K2), A).main(true) @ &m : res] |
  <= 2%r * ( Pr[F.P.KEM1.CorrectnessError(K1).main() @ &m : res]
           + Pr[F.P.KEM2.CorrectnessError(K2).main() @ &m : res]
           + minr
               (maxr `| Pr[F.P.KEM1.INDCCA(K1, F.P.B1(K2, A)).main(false) @ &m : res]
                        - Pr[F.P.KEM1.INDCCA(K1, F.P.B1(K2, A)).main(true) @ &m : res] |
                     `| Pr[F.P.KEM1.INDCCA(K1, F.P.B1(K2, F.P.RandK(A))).main(false) @ &m : res]
                        - Pr[F.P.KEM1.INDCCA(K1, F.P.B1(K2, F.P.RandK(A))).main(true) @ &m : res] |)
               (maxr `| Pr[F.P.KEM2.INDCCA(K2, F.PM.B1(K1, F.Swap(A))).main(false) @ &m : res]
                        - Pr[F.P.KEM2.INDCCA(K2, F.PM.B1(K1, F.Swap(A))).main(true) @ &m : res] |
                     `| Pr[F.P.KEM2.INDCCA(K2, F.PM.B1(K1, F.PM.RandK(F.Swap(A)))).main(false) @ &m : res]
                        - Pr[F.P.KEM2.INDCCA(K2, F.PM.B1(K1, F.PM.RandK(F.Swap(A)))).main(true) @ &m : res] |)
           + maxr
               (maxr Pr[OTSUFCMAM(F.P.B4(K1, K2, A)).main() @ &m : res]
                     Pr[OTSUFCMAM(F.P.B4(K1, K2, F.P.RandK(A))).main() @ &m : res])
               (maxr Pr[OTSUFCMAM(F.PM.B4(K2, K1, F.Swap(A))).main() @ &m : res]
                     Pr[OTSUFCMAM(F.PM.B4(K2, K1, F.PM.RandK(F.Swap(A)))).main() @ &m : res]) ).
proof.
have := F.theorem K1 K2 A K1_keygen_ll K1_encaps_ll K2_keygen_ll K2_encaps_ll A_ll &m.
by rewrite /minr /maxr /= /#.
qed.

end section THEOREM.
