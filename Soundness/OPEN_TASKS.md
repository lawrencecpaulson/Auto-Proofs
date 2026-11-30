# Open investigations

- Investigate incompleteness in Isabelle's linear arithmetic decision procedures. Identify concrete missed proofs, locate the decision paths responsible, and assess possible fixes. Do this after the current review of unification patches 01–03.
- Amend patch 02 to revise the surrounding `rigid_occurs_term` comment in `unify.ML`: remove the obsolete claim that this check sacrifices completeness, and update its description of variable-headed applications to match the new rigid-head test. Keep the current upstream diff unchanged until the amendment is prepared and verified.
