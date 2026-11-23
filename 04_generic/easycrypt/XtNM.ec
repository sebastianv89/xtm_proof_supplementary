(* ------------------------------------------------------------------------
   IND-CCA security of the XOR-then-Nested-MAC combiner  XtNM[KEM1, KEM2, MAC]

   Section 5 of paper/main.tex: as XtM, but the second tag authenticates
   the first one as well,
     t1 = MAC(k1^m, c1 || c2),   t2 = MAC(k2^m, c1 || c2 || t1).
   The messages c1 || c2 and c1 || c2 || t1 are `encode c1 c2' and
   `encode2 c1 c2 t1' for injective `encode' and `encode2'.

   Theorem (Hybrid IND-CCA security of XtNM):
     Adv(A) <= 2 ( delta_2 + min{ delta_1 + Adv_KEM1(B1), Adv_KEM2(B2) }
                   + Adv_MAC(B3) ).

   When relying on KEM1 the proof is the one of Lemma 1 for XtM: G1 patches
   the decapsulation of both c1* and c2*, hence delta_1 + delta_2.  When
   relying on KEM2, G1 only needs to patch c2*: a query (c1, c2*, t1, t2)
   that passes the check has t2 = MAC(k2^m*, c1 || c2* || t1), which is a
   forgery unless (c1, t1) = (c*_1, t*_1), i.e. unless the query is c*
   itself, whatever the decapsulation of c1 is.  Hence only delta_2.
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

(* the MAC messages c1 || c2 and c1 || c2 || t1 *)
op encode  : ctxt1 -> ctxt2 -> msg.
op encode2 : ctxt1 -> ctxt2 -> tag -> msg.
axiom encode_inj (c1 c1' : ctxt1) (c2 c2' : ctxt2) :
  encode c1 c2 = encode c1' c2' => c1 = c1' /\ c2 = c2'.
axiom encode2_inj (c1 c1' : ctxt1) (c2 c2' : ctxt2) (t t' : tag) :
  encode2 c1 c2 t = encode2 c1' c2' t' => c1 = c1' /\ c2 = c2' /\ t = t'.

(* XtNM: tag component (t1, t2) with t1 = MAC(k1^m, c1 || c2) and
   t2 = MAC(k2^m, c1 || c2 || t1).
   Relying on KEM1 (A): the MAC reduction submits c1 || c2, replaces t1 by
   the challenge tag, verifies t1 through its oracle and t2 itself; G1
   patches both challenge components (fix2A).
   Relying on KEM2 (B, the mirror image): the reduction submits
   c1* || c2* || t1*, replaces t2 by the challenge tag, verifies t2 through
   its oracle and t1 itself; G1 need not patch c1* (no fix2B). *)
clone X.Full as F with
  type pkey1  <- pkey1,  type skey1 <- skey1, type ctxt1 <- ctxt1,
  type pkey2  <- pkey2,  type skey2 <- skey2, type ctxt2 <- ctxt2,
  op   decaps1 <- decaps1,
  op   decaps2 <- decaps2,
  type tg     <- tag * tag,
  op   mktag  <- (fun (km1 km2 : mkey) (c1 : ctxt1) (c2 : ctxt2) =>
                    (mac km1 (encode c1 c2),
                     mac km2 (encode2 c1 c2 (mac km1 (encode c1 c2))))),
  op   swtg   <- idfun,
  op   fix2A  <- true,
  op   mstarA <- (fun (_ : mkey) (c1 : ctxt1) (c2 : ctxt2) => encode c1 c2),
  op   buildA <- (fun (km2 : mkey) (c1 : ctxt1) (c2 : ctxt2) (t : tag) =>
                    (t, mac km2 (encode2 c1 c2 t))),
  op   qmsgA  <- (fun (_ : mkey) (c1 : ctxt1) (c2 : ctxt2) (_ : tag * tag) => encode c1 c2),
  op   qtagA  <- (fun (_ : mkey) (_ : ctxt1) (_ : ctxt2) (t : tag * tag) => t.`1),
  op   sideA  <- (fun (km2 : mkey) (c1 : ctxt1) (c2 : ctxt2) (t : tag * tag) =>
                    mac km2 (encode2 c1 c2 t.`1) = t.`2),
  op   fix2B  <- false,
  op   mstarB <- (fun (km1 : mkey) (c2 : ctxt2) (c1 : ctxt1) =>
                    encode2 c1 c2 (mac km1 (encode c1 c2))),
  op   buildB <- (fun (km1 : mkey) (c2 : ctxt2) (c1 : ctxt1) (t : tag) =>
                    (mac km1 (encode c1 c2), t)),
  op   qmsgB  <- (fun (_ : mkey) (c2 : ctxt2) (c1 : ctxt1) (t : tag * tag) =>
                    encode2 c1 c2 t.`1),
  op   qtagB  <- (fun (_ : mkey) (_ : ctxt2) (_ : ctxt1) (t : tag * tag) => t.`2),
  op   sideB  <- (fun (km1 : mkey) (c2 : ctxt2) (c1 : ctxt1) (t : tag * tag) =>
                    mac km1 (encode c1 c2) = t.`1)
  proof *.
realize swtgK by done.
realize mktag_buildA by done.
realize check_splitA by move=> km1 km2 c1 c2 [t1 t2] /#.
realize query_freshA by smt(encode_inj).
realize mktag_buildB by move=> *; rewrite /F.mktagB /idfun.
realize check_splitB by move=> km2 km1 c2 c1 [t1 t2]; rewrite /F.mktagB /idfun /#.
realize query_freshB by rewrite /F.mktagB /idfun /=; smt(encode2_inj).

(* the construction, its games and reductions, in the paper's notation:
   F.P.XtM (K1, K2)        XtNM[KEM1, KEM2, MAC]
   F.P.B1 (K2, A)          B1' ;  F.P.B1 (K2, F.P.RandK(A))           B1''
   F.P.B4 (K1, K2, A)      B3' ;  F.P.B4 (K1, K2, F.P.RandK(A))       B3''
   F.PM.B1 (K1, F.Swap(A)) B2' ;  F.PM.B1 (K1, F.PM.RandK(F.Swap(A))) B2''
   F.PM.B4 (K2, K1, ...)   the MAC reductions when relying on KEM2      *)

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

(* Theorem 2 of the paper (Hybrid IND-CCA security of XtNM): the
   correctness error of KEM1 only matters when relying on KEM1 *)
lemma theorem_xtnm &m :
  `| Pr[F.P.XtMK.INDCCA(F.P.XtM(K1, K2), A).main(false) @ &m : res]
     - Pr[F.P.XtMK.INDCCA(F.P.XtM(K1, K2), A).main(true) @ &m : res] |
  <= 2%r * ( Pr[F.P.KEM2.CorrectnessError(K2).main() @ &m : res]
           + minr
               ( Pr[F.P.KEM1.CorrectnessError(K1).main() @ &m : res]
               + maxr `| Pr[F.P.KEM1.INDCCA(K1, F.P.B1(K2, A)).main(false) @ &m : res]
                         - Pr[F.P.KEM1.INDCCA(K1, F.P.B1(K2, A)).main(true) @ &m : res] |
                      `| Pr[F.P.KEM1.INDCCA(K1, F.P.B1(K2, F.P.RandK(A))).main(false) @ &m : res]
                         - Pr[F.P.KEM1.INDCCA(K1, F.P.B1(K2, F.P.RandK(A))).main(true) @ &m : res] | )
               ( maxr `| Pr[F.P.KEM2.INDCCA(K2, F.PM.B1(K1, F.Swap(A))).main(false) @ &m : res]
                         - Pr[F.P.KEM2.INDCCA(K2, F.PM.B1(K1, F.Swap(A))).main(true) @ &m : res] |
                      `| Pr[F.P.KEM2.INDCCA(K2, F.PM.B1(K1, F.PM.RandK(F.Swap(A)))).main(false) @ &m : res]
                         - Pr[F.P.KEM2.INDCCA(K2, F.PM.B1(K1, F.PM.RandK(F.Swap(A)))).main(true) @ &m : res] | )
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
