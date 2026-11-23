(* ------------------------------------------------------------------------
   IND-CCA security of the XtM variant with a Wegman-Carter MAC  (XtM'')

   Appendix A.2 of paper/main.tex: the MAC key is (a, b) in F^2 for a
   finite field F, the tag of a message m in F is a m + b, and the two
   keys are aggregated as (a1 + a2, b1 + b2), so that the ciphertext is
   c1 || c2 || t with t = (a1 + a2) m + b1 + b2 for m = c1 || c2.

   Since (a1 + a2) m + b1 + b2 = (a1 m + b1) + (a2 m + b2), this is the
   aggregated-tag theory of Generic.ec with field addition as the group
   operation on tags and the Wegman-Carter MAC as the canonical MAC.  The
   bound is that of Theorem 1, in terms of the OT-SUF-CMA-M advantage
   against the Wegman-Carter MAC itself (which is 1/|F| per verification
   query, a fact not formalised here).

   The field is abstract.  The paper's remark on the size of F relative
   to the ciphertexts is about the existence of an injective encoding of
   c1 || c2 into F, which is assumed here as `encode_inj'.
   ------------------------------------------------------------------------ *)
require import AllCore Distr Real StdOrder Ring.
(*---*) import RealOrder.
require Generic.

(* the finite field F and the uniform distribution on it *)
clone import Ring.Field as Fld.
type fe = Fld.t.

op dfe : fe distr.
axiom dfe_ll  : is_lossless dfe.
axiom dfe_uni : is_uniform dfe.
axiom dfe_fu  : is_full dfe.

(* key material with the Wegman-Carter MAC: key (a, b), tag a m + b *)
clone import Generic.XtMGen as X with
  type mkey  <- fe * fe,
  op   dmkey <- dfe `*` dfe,
  type msg   <- fe,
  type tag   <- fe,
  op   mac   <- (fun (k : fe * fe) (m : fe) => k.`1 * m + k.`2)
  proof dmkey_ll  by (rewrite dprod_ll dfe_ll),
        dmkey_uni by (apply dprod_uni; exact dfe_uni),
        dmkey_fu  by (rewrite dprod_fu dfe_fu).

type pkey1, skey1, ctxt1.
type pkey2, skey2, ctxt2.

op decaps1 : skey1 -> ctxt1 -> (key * (fe * fe)) option.
op decaps2 : skey2 -> ctxt2 -> (key * (fe * fe)) option.

(* the MAC message c1 || c2, as a field element *)
op encode : ctxt1 -> ctxt2 -> fe.
axiom encode_inj (c1 c1' : ctxt1) (c2 c2' : ctxt2) :
  encode c1 c2 = encode c1' c2' => c1 = c1' /\ c2 = c2'.

(* XtM'': tag component (a1 + a2) m + (b1 + b2) *)
clone X.Agg as AG with
  type pkey1  <- pkey1,  type skey1 <- skey1, type ctxt1 <- ctxt1,
  type pkey2  <- pkey2,  type skey2 <- skey2, type ctxt2 <- ctxt2,
  op   decaps1 <- decaps1,
  op   decaps2 <- decaps2,
  op   encode  <- encode,
  op   tadd    <- (fun (x y : fe) => x + y),
  op   tneg    <- (fun (x : fe) => -x),
  op   tzero   <- zeror,
  op   ctag    <- (fun (k1 k2 : fe * fe) (m : fe) => (k1.`1 + k2.`1) * m + (k1.`2 + k2.`2))
  proof *.
realize encode_inj by exact encode_inj.
realize taddC by move=> x y /=; ring.
realize taddA by move=> x y z /=; ring.
realize tadd0 by move=> x /=; ring.
realize taddN by move=> x; rewrite subrr.
realize ctag_mac by move=> k1 k2 m /=; ring.

(* the construction, its games and reductions, in the paper's notation:
   AG.F.P.XtM (K1, K2)        XtM''[KEM1, KEM2, MAC'']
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

(* Theorem 1 for XtM'' *)
lemma theorem_wc &m :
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
