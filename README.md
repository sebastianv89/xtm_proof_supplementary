# LLM generated proofs for the XtM combiner

A collection of EasyCrypt proofs for the XtM combiner.
Each directory contains a formalization by Claude, and includes the
conversation log (including which model/version was used).
See the paper for discussion of these works.

01_semiautomated
: The first EasyCrypt proofs without admits. Humans created an `.ec` file
  containing definitions of security, protocol, games, and (admitted) lemmas
  describing the gamehops. The LLM resolved the admits.

02_semiautomated_reproduced
: Reproduction of the first proof (since the original prompts were lost).
  EasyCrypt: r2026.09-86-gfb70253
  Claude: Opus 5

03_automated
: A fully automated proof, the full `.ec` file was generated from a `.tex` file
  containing our fixed proof.
  EasyCrypt: r2026.09-68-g26b6596
  Claude: Fable 5.1

04_generic
: A proof of the security of the XtM variants listed in the paper, building upon
  the proof of `03_automated`.
  EasyCrypt: r2026.09-68-g26b6596
  Claude: Fable 5.1

05_2018_903
: A proof of Theorem 1 of the original work [ia.cr/2018/903], generated
  from the `.pdf`.
  EasyCrypt: r2026.09-68-g26b6596
  Claude: Fable 5.1

06_2018_903_instantiated
: A proof of Theorem 1 with an explicit proof of the instantiations of the MACs,
  i.e. the variants.
  EasyCrypt: r2026.09-68-g26b6596
  Claude: Fable 5.1
