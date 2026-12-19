import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13606 : Forces 14 118 10 [1,6,0,0,8,0,0,0,4,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step26200 : Forces 14 118 11 [1,6,9,0,8,0,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step26201 : Forces 14 118 11 [1,6,9,10,8,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step48425 : Forces 14 118 12 [1,6,9,0,8,10,0,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step48426 : Forces 14 118 12 [1,6,9,11,8,10,0,0,4,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step86585 : Forces 14 118 13 [1,6,9,0,8,10,11,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86586 : Forces 14 118 13 [1,6,9,12,8,10,11,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step86587 : Forces 14 118 13 [1,6,9,0,8,10,11,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86588 : Forces 14 118 13 [1,6,9,0,8,10,11,0,4,12,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step86589 : Forces 14 118 13 [1,6,9,0,8,10,11,0,4,0,12,2,3] [] Required := by
  refine priced 9998 [(588,p 0xd9aa495250712830941478c41862083102),(2353,p 0xa94a4894202108)] ?_
  decide +kernel

theorem step48427 : Forces 14 118 12 [1,6,9,0,8,10,11,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86587⟩, True.intro⟩, step86588⟩, step86589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48428 : Forces 14 118 12 [1,6,9,0,8,10,0,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step48429 : Forces 14 118 12 [1,6,9,0,8,10,0,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48430 : Forces 14 118 12 [1,6,9,0,8,10,0,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26202 : Forces 14 118 11 [1,6,9,0,8,10,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48426⟩, True.intro⟩, True.intro⟩, step48427⟩, step48428⟩, True.intro⟩, step48429⟩, step48430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48431 : Forces 14 118 12 [1,6,9,0,8,0,10,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step48432 : Forces 14 118 12 [1,6,9,11,8,0,10,0,4,0,0,2,3] [] Required := by
  refine priced 9999 [(377,p 0x1b6cd524b94839324c50e620630c3184),(189,p 0x6db35492e520e4c83143988),(189,p 0x6db35492a4a0e4c73143188),(188,p 0x6db31492a4a0e4c73143188),(189,p 0x36a94a49325071e318a),(189,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step86590 : Forces 14 118 13 [1,6,9,0,8,11,10,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86591 : Forces 14 118 13 [1,6,9,12,8,11,10,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step86592 : Forces 14 118 13 [1,6,9,0,8,11,10,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86593 : Forces 14 118 13 [1,6,9,0,8,11,10,0,4,12,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step86594 : Forces 14 118 13 [1,6,9,0,8,11,10,0,4,0,12,2,3] [] Required := by
  refine priced 9998 [(588,p 0xd9aa495250712830941478c41862083102),(2353,p 0xa94a4894202108)] ?_
  decide +kernel

theorem step48433 : Forces 14 118 12 [1,6,9,0,8,11,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86592⟩, True.intro⟩, step86593⟩, step86594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48434 : Forces 14 118 12 [1,6,9,0,8,0,10,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step48435 : Forces 14 118 12 [1,6,9,0,8,0,10,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48436 : Forces 14 118 12 [1,6,9,0,8,0,10,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26203 : Forces 14 118 11 [1,6,9,0,8,0,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48432⟩, True.intro⟩, step48433⟩, True.intro⟩, step48434⟩, True.intro⟩, step48435⟩, step48436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48437 : Forces 14 118 12 [1,6,9,0,8,0,0,10,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step48438 : Forces 14 118 12 [1,6,9,11,8,0,0,10,4,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6db294914a4134473143188)] ?_
  decide +kernel

theorem step48439 : Forces 14 118 12 [1,6,9,0,8,11,0,10,4,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa48d520a92730939478c41862083102),(333,p 0x36a94a4931ce6162106),(333,p 0xdaa52924473982108)] ?_
  decide +kernel

theorem step48440 : Forces 14 118 12 [1,6,9,0,8,0,11,10,4,0,0,2,3] [] Required := by
  refine priced 9999 [(476,p 0x36d9aa48d520528e4c931478c41852082902),(238,p 0x36d9aa48a520528e4c931478c41852082902),(715,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step48441 : Forces 14 118 12 [1,6,9,0,8,0,0,10,4,11,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48442 : Forces 14 118 12 [1,6,9,0,8,0,0,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26204 : Forces 14 118 11 [1,6,9,0,8,0,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48438⟩, True.intro⟩, step48439⟩, step48440⟩, True.intro⟩, True.intro⟩, step48441⟩, step48442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26205 : Forces 14 118 11 [1,6,9,0,8,0,0,0,4,10,0,2,3] [] Required := by
  refine priced 5001 [(121,p 0x6cd5a86ad26d554931478c41852082902),(282,p 0x6cd5a86ad25d54c831478c41852082902),(81,p 0x6cd5a86ad255344731468a41842082102),(242,p 0x1e318c)] ?_
  decide +kernel

theorem step26206 : Forces 14 118 11 [1,6,9,0,8,0,0,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13607 : Forces 14 118 10 [1,6,9,0,8,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26201⟩, True.intro⟩, step26202⟩, step26203⟩, step26204⟩, True.intro⟩, step26205⟩, step26206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26207 : Forces 14 118 11 [1,6,0,9,8,0,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step26208 : Forces 14 118 11 [1,6,10,9,8,0,0,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step26209 : Forces 14 118 11 [1,6,0,9,8,10,0,0,4,0,0,2,3] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step26210 : Forces 14 118 11 [1,6,0,9,8,0,10,0,4,0,0,2,3] [] Required := by
  refine priced 9999 [(233,p 0x6db35492e520e4c9314398834518828c2),(348,p 0x6db35492e520e4c8314398834518828c2),(349,p 0x6db35492a4a0e4c831439882c518828c2),(233,p 0x36a94a49325071e318a24318818c2),(116,p 0x356b12840631818c6)] ?_
  decide +kernel

theorem step26211 : Forces 14 118 11 [1,6,0,9,8,0,0,10,4,0,0,2,3] [] Required := by
  refine priced 40 [(1,p 0x6db35491aa4154c9314418834618830c2),(2,p 0x6db354918a4154c9314398834518828c2),(1,p 0x1b54a52499e318a24318818c2),(1,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step26212 : Forces 14 118 11 [1,6,0,9,8,0,0,0,4,10,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step26213 : Forces 14 118 11 [1,6,0,9,8,0,0,0,4,0,10,2,3] [] Required := by
  refine priced 9998 [(714,p 0x366a925d54c8314398834518828c2),(238,p 0x366a925534c8314398834518828c2),(477,p 0x133c631818c6)] ?_
  decide +kernel

theorem step13608 : Forces 14 118 10 [1,6,0,9,8,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26208⟩, True.intro⟩, True.intro⟩, step26209⟩, step26210⟩, step26211⟩, True.intro⟩, step26212⟩, step26213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26214 : Forces 14 118 11 [1,6,0,0,8,9,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step26215 : Forces 14 118 11 [1,6,10,0,8,9,0,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step26216 : Forces 14 118 11 [1,6,0,10,8,9,0,0,4,0,0,2,3] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step48443 : Forces 14 118 12 [1,6,0,0,8,9,10,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step48444 : Forces 14 118 12 [1,6,11,0,8,9,10,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step48445 : Forces 14 118 12 [1,6,0,11,8,9,10,0,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step48446 : Forces 14 118 12 [1,6,0,0,8,9,10,11,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step48447 : Forces 14 118 12 [1,6,0,0,8,9,10,0,4,11,0,2,3] [] Required := by
  refine priced 5001 [(121,p 0x366ad4356936520e290612828f34518828c2),(282,p 0x366ad435692e520e250610828f34518828c2),(81,p 0x1b356a1ab495250710830d2c418820c2)] ?_
  decide +kernel

theorem step86595 : Forces 14 118 13 [1,6,0,0,8,9,10,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step86596 : Forces 14 118 13 [1,6,12,0,8,9,10,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step86597 : Forces 14 118 13 [1,6,0,12,8,9,10,0,4,0,11,2,3] [] Required := by
  refine priced 10000 [(339,p 0x6cd524a9483894184a0a34518828c2),(339,p 0x6cd524a9483894184a0a2c518828c2),(339,p 0x6cd524a928389418420a2c518828c2),(169,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step86598 : Forces 14 118 13 [1,6,0,0,8,9,10,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86599 : Forces 14 118 13 [1,6,0,0,8,9,10,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48448 : Forces 14 118 12 [1,6,0,0,8,9,10,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86596⟩, step86597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86598⟩, True.intro⟩, step86599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26217 : Forces 14 118 11 [1,6,0,0,8,9,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48444⟩, step48445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48446⟩, True.intro⟩, step48447⟩, step48448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26218 : Forces 14 118 11 [1,6,0,0,8,9,0,10,4,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step26219 : Forces 14 118 11 [1,6,0,0,8,9,0,0,4,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x6cd5a86ad265524e610728f34518828c2)] ?_
  decide +kernel

theorem step48449 : Forces 14 118 12 [1,6,0,0,8,9,0,0,4,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step48450 : Forces 14 118 12 [1,6,11,0,8,9,0,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step48451 : Forces 14 118 12 [1,6,0,11,8,9,0,0,4,0,10,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b354932992730839439c834518828c2),(1,p 0x1b35492a992730739439c834518828c2),(3,p 0x2239ce)] ?_
  decide +kernel

theorem step132763 : Forces 14 118 14 [1,6,0,0,8,9,11,0,4,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step132764 : Forces 14 118 14 [1,6,13,0,8,9,11,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step160569 : Forces 14 118 15 [1,6,0,13,8,9,11,0,4,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160570 : Forces 14 118 15 [1,6,14,13,8,9,11,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step180699 : Forces 14 118 17 [1,6,0,13,8,9,11,14,4,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180700 : Forces 14 118 17 [1,6,16,13,8,9,11,14,4,0,10,2,3] [] Required := by
  refine collision 2 4 6 9 29 ?_
  decide +kernel

theorem step180701 : Forces 14 118 17 [1,6,0,13,8,9,11,14,4,16,10,2,3] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step173698 : Forces 14 118 16 [1,6,0,13,8,9,11,14,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step180699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160571 : Forces 14 118 15 [1,6,0,13,8,9,11,14,4,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173698
  decide +kernel

theorem step160572 : Forces 14 118 15 [1,6,0,13,8,9,11,0,4,14,10,2,3] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step132765 : Forces 14 118 14 [1,6,0,13,8,9,11,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step160569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160571⟩, True.intro⟩, step160572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132766 : Forces 14 118 14 [1,6,0,0,8,9,11,13,4,0,10,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step132767 : Forces 14 118 14 [1,6,0,0,8,9,11,0,4,13,10,2,3] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step86600 : Forces 14 118 13 [1,6,0,0,8,9,11,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step132763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132764⟩, step132765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132766⟩, True.intro⟩, step132767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48452 : Forces 14 118 12 [1,6,0,0,8,9,11,0,4,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86600
  decide +kernel

theorem step48453 : Forces 14 118 12 [1,6,0,0,8,9,0,11,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48454 : Forces 14 118 12 [1,6,0,0,8,9,0,0,4,11,10,2,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step26220 : Forces 14 118 11 [1,6,0,0,8,9,0,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step48449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48450⟩, step48451⟩, True.intro⟩, True.intro⟩, step48452⟩, step48453⟩, True.intro⟩, step48454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13609 : Forces 14 118 10 [1,6,0,0,8,9,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26215⟩, step26216⟩, True.intro⟩, True.intro⟩, step26217⟩, step26218⟩, True.intro⟩, step26219⟩, step26220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26221 : Forces 14 118 11 [1,6,0,0,8,0,9,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step48455 : Forces 14 118 12 [1,6,10,0,8,0,9,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step48456 : Forces 14 118 12 [1,6,10,11,8,0,9,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(76,p 0x36d9aa499290726498a1cc40c61863083182),(382,p 0xdb66a925ca41c99262873103186),(76,p 0xdb66a9254941c98e62873103186),(229,p 0x6db35492a4a0e4c73143188),(153,p 0x6db31492a4a0e4c73143188),(382,p 0x36a94a49325071e318a),(76,p 0xdaa529225081e318a),(76,p 0x318c)] ?_
  decide +kernel

theorem step86601 : Forces 14 118 13 [1,6,10,0,8,11,9,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86602 : Forces 14 118 13 [1,6,10,12,8,11,9,0,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step86603 : Forces 14 118 13 [1,6,10,0,8,11,9,12,4,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step86604 : Forces 14 118 13 [1,6,10,0,8,11,9,0,4,12,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step86605 : Forces 14 118 13 [1,6,10,0,8,11,9,0,4,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48457 : Forces 14 118 12 [1,6,10,0,8,11,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86603⟩, True.intro⟩, step86604⟩, step86605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48458 : Forces 14 118 12 [1,6,10,0,8,0,9,11,4,0,0,2,3] [] Required := by
  refine priced 9999 [(476,p 0x36d9aa48d520528e4c931478c41852082902),(238,p 0x36d9aa48a520528e4c931478c41852082902),(715,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step48459 : Forces 14 118 12 [1,6,10,0,8,0,9,0,4,11,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x366ad435692a520e4c831478a41852082902),(370,p 0x366ad435692a520e4c831468a41842082102)] ?_
  decide +kernel

theorem step48460 : Forces 14 118 12 [1,6,10,0,8,0,9,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26222 : Forces 14 118 11 [1,6,10,0,8,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48456⟩, True.intro⟩, step48457⟩, True.intro⟩, step48458⟩, True.intro⟩, step48459⟩, step48460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48461 : Forces 14 118 12 [1,6,0,10,8,0,9,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step48462 : Forces 14 118 12 [1,6,11,10,8,0,9,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step48463 : Forces 14 118 12 [1,6,0,10,8,11,9,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step48464 : Forces 14 118 12 [1,6,0,10,8,0,9,11,4,0,0,2,3] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48b520528e4c9314398834518828c2),(416,p 0x36d9aa48b520528e4c8314398834518828c2),(417,p 0x6d529491e318a24318818c2)] ?_
  decide +kernel

theorem step48465 : Forces 14 118 12 [1,6,0,10,8,0,9,0,4,11,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step86606 : Forces 14 118 13 [1,6,0,10,8,0,9,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step86607 : Forces 14 118 13 [1,6,12,10,8,0,9,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step86608 : Forces 14 118 13 [1,6,0,10,8,12,9,0,4,0,11,2,3] [] Required := by
  refine priced 10000 [(339,p 0x6cd524a9483894184a0a34518828c2),(339,p 0x6cd524a9483894184a0a2c518828c2),(339,p 0x6cd524a928389418420a2c518828c2),(169,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step86609 : Forces 14 118 13 [1,6,0,10,8,0,9,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86610 : Forces 14 118 13 [1,6,0,10,8,0,9,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48466 : Forces 14 118 12 [1,6,0,10,8,0,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86607⟩, True.intro⟩, True.intro⟩, step86608⟩, True.intro⟩, step86609⟩, True.intro⟩, step86610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26223 : Forces 14 118 11 [1,6,0,10,8,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48462⟩, True.intro⟩, True.intro⟩, step48463⟩, True.intro⟩, step48464⟩, True.intro⟩, step48465⟩, step48466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48467 : Forces 14 118 12 [1,6,0,0,8,10,9,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step48468 : Forces 14 118 12 [1,6,11,0,8,10,9,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step48469 : Forces 14 118 12 [1,6,0,11,8,10,9,0,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step48470 : Forces 14 118 12 [1,6,0,0,8,10,9,11,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step48471 : Forces 14 118 12 [1,6,0,0,8,10,9,0,4,11,0,2,3] [] Required := by
  refine priced 5001 [(121,p 0x366ad4356936520e290612828f34518828c2),(282,p 0x366ad435692e520e250610828f34518828c2),(81,p 0x1b356a1ab495250710830d2c418820c2)] ?_
  decide +kernel

theorem step86611 : Forces 14 118 13 [1,6,0,0,8,10,9,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step86612 : Forces 14 118 13 [1,6,12,0,8,10,9,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step86613 : Forces 14 118 13 [1,6,0,12,8,10,9,0,4,0,11,2,3] [] Required := by
  refine priced 10000 [(339,p 0x6cd524a9483894184a0a34518828c2),(339,p 0x6cd524a9483894184a0a2c518828c2),(339,p 0x6cd524a928389418420a2c518828c2),(169,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step86614 : Forces 14 118 13 [1,6,0,0,8,10,9,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86615 : Forces 14 118 13 [1,6,0,0,8,10,9,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48472 : Forces 14 118 12 [1,6,0,0,8,10,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86612⟩, step86613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86614⟩, True.intro⟩, step86615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26224 : Forces 14 118 11 [1,6,0,0,8,10,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48468⟩, step48469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48470⟩, True.intro⟩, step48471⟩, step48472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26225 : Forces 14 118 11 [1,6,0,0,8,0,9,10,4,0,0,2,3] [] Required := by
  refine priced 10000 [(370,p 0x6db35491aa40a51c992628f34518828c2),(371,p 0x6db354914a40a51c992628f2c518828c2),(740,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step26226 : Forces 14 118 11 [1,6,0,0,8,0,9,0,4,10,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad254a41c990628f2c518828c2),(555,p 0x6cd5a86ad254a41c990628f2c418820c2)] ?_
  decide +kernel

theorem step48473 : Forces 14 118 12 [1,6,0,0,8,0,9,0,4,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step48474 : Forces 14 118 12 [1,6,11,0,8,0,9,0,4,0,10,2,3] [] Required := by
  refine priced 10000 [(769,p 0x1b35492a4a0e4c731468a41852082902),(1539,p 0x15294926420e3c63142908)] ?_
  decide +kernel

theorem step132768 : Forces 14 118 14 [1,6,0,11,8,0,9,0,4,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step132769 : Forces 14 118 14 [1,6,13,11,8,0,9,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step132770 : Forces 14 118 14 [1,6,0,11,8,13,9,0,4,0,10,2,3] [] Required := by
  refine priced 9997 [(345,p 0x6cd524b9483894184a0a34518828c2),(689,p 0x6cd524a928389418420a2c518828c2),(345,p 0x942018c6)] ?_
  decide +kernel

theorem step160573 : Forces 14 118 15 [1,6,0,11,8,0,9,13,4,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160574 : Forces 14 118 15 [1,6,14,11,8,0,9,13,4,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c73143988),(1,p 0x318c)] ?_
  decide +kernel

theorem step160575 : Forces 14 118 15 [1,6,0,11,8,14,9,13,4,0,10,2,3] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step160576 : Forces 14 118 15 [1,6,0,11,8,0,9,13,4,14,10,2,3] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step132771 : Forces 14 118 14 [1,6,0,11,8,0,9,13,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step160573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160574⟩, True.intro⟩, True.intro⟩, step160575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132772 : Forces 14 118 14 [1,6,0,11,8,0,9,0,4,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step86616 : Forces 14 118 13 [1,6,0,11,8,0,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step132768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132769⟩, True.intro⟩, True.intro⟩, step132770⟩, True.intro⟩, step132771⟩, True.intro⟩, step132772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48475 : Forces 14 118 12 [1,6,0,11,8,0,9,0,4,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86616
  decide +kernel

theorem step132773 : Forces 14 118 14 [1,6,0,0,8,11,9,0,4,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step132774 : Forces 14 118 14 [1,6,13,0,8,11,9,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step160577 : Forces 14 118 15 [1,6,0,13,8,11,9,0,4,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160578 : Forces 14 118 15 [1,6,14,13,8,11,9,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step180702 : Forces 14 118 17 [1,6,0,13,8,11,9,14,4,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180703 : Forces 14 118 17 [1,6,16,13,8,11,9,14,4,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step180704 : Forces 14 118 17 [1,6,0,13,8,11,9,14,4,16,10,2,3] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step173699 : Forces 14 118 16 [1,6,0,13,8,11,9,14,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step180702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160579 : Forces 14 118 15 [1,6,0,13,8,11,9,14,4,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173699
  decide +kernel

theorem step160580 : Forces 14 118 15 [1,6,0,13,8,11,9,0,4,14,10,2,3] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step132775 : Forces 14 118 14 [1,6,0,13,8,11,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step160577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160579⟩, True.intro⟩, step160580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132776 : Forces 14 118 14 [1,6,0,0,8,11,9,13,4,0,10,2,3] [] Required := by
  refine priced 9999 [(714,p 0x366a92314814a38f34518828c2),(715,p 0xa94a48b1c318818c2),(714,p 0x1218c6)] ?_
  decide +kernel

theorem step132777 : Forces 14 118 14 [1,6,0,0,8,11,9,0,4,13,10,2,3] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step86617 : Forces 14 118 13 [1,6,0,0,8,11,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step132773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132774⟩, step132775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132776⟩, True.intro⟩, step132777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48476 : Forces 14 118 12 [1,6,0,0,8,11,9,0,4,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86617
  decide +kernel

theorem step48477 : Forces 14 118 12 [1,6,0,0,8,0,9,11,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48478 : Forces 14 118 12 [1,6,0,0,8,0,9,0,4,11,10,2,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step26227 : Forces 14 118 11 [1,6,0,0,8,0,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step48473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48474⟩, step48475⟩, True.intro⟩, step48476⟩, True.intro⟩, step48477⟩, True.intro⟩, step48478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13610 : Forces 14 118 10 [1,6,0,0,8,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26222⟩, step26223⟩, True.intro⟩, step26224⟩, True.intro⟩, step26225⟩, True.intro⟩, step26226⟩, step26227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13611 : Forces 14 118 10 [1,6,0,0,8,0,0,9,4,0,0,2,3] [] Required := by
  refine priced 10003 [(333,p 0xdb66a9235482a992628f34618830c2),(334,p 0xdb66a9235482a992628f34518828c2),(666,p 0x6d529492678c628b24318818c2)] ?_
  decide +kernel

theorem step13612 : Forces 14 118 10 [1,6,0,0,8,0,0,0,4,9,0,2,3] [] Required := by
  refine priced 10001 [(427,p 0xd9ab50d5a4caa992628f34518828c2),(257,p 0xd9ab50d5a4baa990628f34518828c2),(256,p 0xd9ab50d5a4aaa890628d2c518828c2),(86,p 0x6cc5a89a278e628b1c318818c2),(342,p 0x3c631818c6),(256,p 0x631818c6)] ?_
  decide +kernel

theorem step13613 : Forces 14 118 10 [1,6,0,0,8,0,0,0,4,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524aa698e628d2c418820c2),(2,p 0x44f18c61218c6)] ?_
  decide +kernel

theorem step6449 : Forces 14 118 9 [1,6,0,0,8,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step13606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13607⟩, step13608⟩, True.intro⟩, step13609⟩, step13610⟩, step13611⟩, True.intro⟩, step13612⟩, step13613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13614 : Forces 14 118 10 [1,6,0,0,0,8,0,0,4,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step26228 : Forces 14 118 11 [1,6,9,0,0,8,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step26229 : Forces 14 118 11 [1,6,9,10,0,8,0,0,4,0,0,2,3] [] Required := by
  refine priced 10002 [(741,p 0x6db35492aa92730f18a40c51852882942),(370,p 0xdaa52925531ce61a2948),(741,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step48479 : Forces 14 118 12 [1,6,9,0,10,8,0,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step48480 : Forces 14 118 12 [1,6,9,11,10,8,0,0,4,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step86618 : Forces 14 118 13 [1,6,9,0,10,8,11,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86619 : Forces 14 118 13 [1,6,9,12,10,8,11,0,4,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step86620 : Forces 14 118 13 [1,6,9,0,10,8,11,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86621 : Forces 14 118 13 [1,6,9,0,10,8,11,0,4,12,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step86622 : Forces 14 118 13 [1,6,9,0,10,8,11,0,4,0,12,2,3] [] Required := by
  refine priced 9998 [(588,p 0xd9aa495250712830941478c41862083102),(2353,p 0xa94a4894202108)] ?_
  decide +kernel

theorem step48481 : Forces 14 118 12 [1,6,9,0,10,8,11,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86620⟩, True.intro⟩, step86621⟩, step86622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48482 : Forces 14 118 12 [1,6,9,0,10,8,0,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step48483 : Forces 14 118 12 [1,6,9,0,10,8,0,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48484 : Forces 14 118 12 [1,6,9,0,10,8,0,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26230 : Forces 14 118 11 [1,6,9,0,10,8,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48480⟩, True.intro⟩, True.intro⟩, step48481⟩, step48482⟩, True.intro⟩, step48483⟩, step48484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48485 : Forces 14 118 12 [1,6,9,0,0,8,10,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step86623 : Forces 14 118 13 [1,6,9,11,0,8,10,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step86624 : Forces 14 118 13 [1,6,9,11,12,8,10,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step86625 : Forces 14 118 13 [1,6,9,11,0,8,10,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86626 : Forces 14 118 13 [1,6,9,11,0,8,10,0,4,12,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step86627 : Forces 14 118 13 [1,6,9,11,0,8,10,0,4,0,12,2,3] [] Required := by
  refine priced 2 [(1,p 0xa94a489420294a)] ?_
  decide +kernel

theorem step48486 : Forces 14 118 12 [1,6,9,11,0,8,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86624⟩, True.intro⟩, True.intro⟩, step86625⟩, True.intro⟩, step86626⟩, step86627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86628 : Forces 14 118 13 [1,6,9,0,11,8,10,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86629 : Forces 14 118 13 [1,6,9,12,11,8,10,0,4,0,0,2,3] [] Required := by
  refine priced 10002 [(80,p 0x1b6cd524d9483894184a0a),(16,p 0x1b6cd524b9483894184a0a),(605,p 0x1b6cd524b948389418420a),(127,p 0xdb6629254941c4a0c),(159,p 0xdb25a924c941c4a0c),(32,p 0x6d52949264a0e),(255,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step86630 : Forces 14 118 13 [1,6,9,0,11,8,10,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86631 : Forces 14 118 13 [1,6,9,0,11,8,10,0,4,12,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step86632 : Forces 14 118 13 [1,6,9,0,11,8,10,0,4,0,12,2,3] [] Required := by
  refine priced 9998 [(588,p 0xd9aa495250712830941478c41862083102),(2353,p 0xa94a4894202108)] ?_
  decide +kernel

theorem step48487 : Forces 14 118 12 [1,6,9,0,11,8,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86630⟩, True.intro⟩, step86631⟩, step86632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48488 : Forces 14 118 12 [1,6,9,0,0,8,10,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step48489 : Forces 14 118 12 [1,6,9,0,0,8,10,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48490 : Forces 14 118 12 [1,6,9,0,0,8,10,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26231 : Forces 14 118 11 [1,6,9,0,0,8,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48486⟩, step48487⟩, True.intro⟩, True.intro⟩, step48488⟩, True.intro⟩, step48489⟩, step48490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48491 : Forces 14 118 12 [1,6,9,0,0,8,0,10,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step48492 : Forces 14 118 12 [1,6,9,11,0,8,0,10,4,0,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x36d9aa48a520a92730f18a40c51852882942),(666,p 0x6d5294914a4131ce61a2948),(667,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step48493 : Forces 14 118 12 [1,6,9,0,11,8,0,10,4,0,0,2,3] [] Required := by
  refine priced 33 [(1,p 0x36d9aa48d520a94730939478c41862083102),(1,p 0x36d9aa48d520a92730939478c41862083102),(1,p 0x36a94a4931ce6162106),(2,p 0x36a94a4911ce6122106)] ?_
  decide +kernel

theorem step48494 : Forces 14 118 12 [1,6,9,0,0,8,11,10,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x36d9aa48d520528e29462678c41862083102),(1111,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step48495 : Forces 14 118 12 [1,6,9,0,0,8,0,10,4,11,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48496 : Forces 14 118 12 [1,6,9,0,0,8,0,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26232 : Forces 14 118 11 [1,6,9,0,0,8,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48492⟩, step48493⟩, True.intro⟩, step48494⟩, True.intro⟩, True.intro⟩, step48495⟩, step48496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26233 : Forces 14 118 11 [1,6,9,0,0,8,0,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(167,p 0x6cd5a86ad26d528e62678c41862083102),(500,p 0x6cd5a86ad25d524e62278c41852082902),(333,p 0x6cd5a86ad255524e61e68a41842082102)] ?_
  decide +kernel

theorem step26234 : Forces 14 118 11 [1,6,9,0,0,8,0,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13615 : Forces 14 118 10 [1,6,9,0,0,8,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26229⟩, step26230⟩, True.intro⟩, step26231⟩, step26232⟩, True.intro⟩, step26233⟩, step26234⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
