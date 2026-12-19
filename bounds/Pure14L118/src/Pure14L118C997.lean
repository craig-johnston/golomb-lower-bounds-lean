import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22415 : Forces 14 118 10 [3,1,0,0,6,0,0,0,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step22416 : Forces 14 118 10 [3,1,9,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5113c63182108)] ?_
  decide +kernel

theorem step22417 : Forces 14 118 10 [3,1,0,9,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0xdb66a925d54c8314398834518828c2),(172,p 0xdb65a9255344731439882c518828c2),(345,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step42128 : Forces 14 118 11 [3,1,0,0,6,9,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step42129 : Forces 14 118 11 [3,1,10,0,6,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492ea92730939478c41862082902),(1,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step42130 : Forces 14 118 11 [3,1,0,10,6,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0x6db35492ea92730939439c834618830c2),(313,p 0x6db35492ea92730839439c834518828c2),(312,p 0x6db35492e992730839439c834518828c2),(625,p 0xb5ac4210)] ?_
  decide +kernel

theorem step42131 : Forces 14 118 11 [3,1,0,0,6,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x6db35492e520e250612828f34618828c2),(715,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step42132 : Forces 14 118 11 [3,1,0,0,6,9,0,10,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step42133 : Forces 14 118 11 [3,1,0,0,6,9,0,0,8,10,0,5,2] [] Required := by
  refine priced 10000 [(147,p 0x6cd5a86ad26d528e612728f34618830c2),(588,p 0x6cd5a86ad25d524e612728f34618828c2),(294,p 0x365ad44d11ce60e728b1c318818c2),(147,p 0x1b2d6a2678e730b1c318818c2),(148,p 0x1b2d6a2678e73091c318818c2)] ?_
  decide +kernel

theorem step42134 : Forces 14 118 11 [3,1,0,0,6,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step22418 : Forces 14 118 10 [3,1,0,0,6,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42129⟩, step42130⟩, True.intro⟩, True.intro⟩, step42131⟩, step42132⟩, True.intro⟩, step42133⟩, step42134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42135 : Forces 14 118 11 [3,1,0,0,6,0,9,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step128592 : Forces 14 118 13 [3,1,10,0,6,0,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step128593 : Forces 14 118 13 [3,1,10,12,6,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step128594 : Forces 14 118 13 [3,1,10,0,6,12,9,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x36d9aa495290712830941478c41862083102),(715,p 0xc94a5084202108),(2142,p 0x5ca5284210)] ?_
  decide +kernel

theorem step158544 : Forces 14 118 14 [3,1,10,0,6,0,9,12,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step158545 : Forces 14 118 14 [3,1,10,13,6,0,9,12,8,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step158546 : Forces 14 118 14 [3,1,10,0,6,13,9,12,8,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x6db354916a40a51c78c41862083102),(666,p 0x1b54a5242908),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step158547 : Forces 14 118 14 [3,1,10,0,6,0,9,12,8,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step158548 : Forces 14 118 14 [3,1,10,0,6,0,9,12,8,0,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step128595 : Forces 14 118 13 [3,1,10,0,6,0,9,12,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step158544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158545⟩, True.intro⟩, step158546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158547⟩, step158548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128596 : Forces 14 118 13 [3,1,10,0,6,0,9,0,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step128597 : Forces 14 118 13 [3,1,10,0,6,0,9,0,8,0,12,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x1b2d492a4a0e44731468a41852082902),(526,p 0x294a26420e3c63142108),(2105,p 0x14a508420318c)] ?_
  decide +kernel

theorem step80534 : Forces 14 118 12 [3,1,10,0,6,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step128592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128593⟩, True.intro⟩, step128594⟩, True.intro⟩, step128595⟩, True.intro⟩, step128596⟩, step128597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42136 : Forces 14 118 11 [3,1,10,0,6,0,9,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step80534
  decide +kernel

theorem step42137 : Forces 14 118 11 [3,1,0,10,6,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6db35492e520e4c8314398834518828c2),(527,p 0x6db31492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step42138 : Forces 14 118 11 [3,1,0,0,6,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x6db35492e520e250612828f34618828c2),(715,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step80535 : Forces 14 118 12 [3,1,0,0,6,0,9,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step158549 : Forces 14 118 14 [3,1,11,0,6,0,9,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step158550 : Forces 14 118 14 [3,1,11,13,6,0,9,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step158551 : Forces 14 118 14 [3,1,11,0,6,13,9,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step158552 : Forces 14 118 14 [3,1,11,0,6,0,9,10,8,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902)] ?_
  decide +kernel

theorem step158553 : Forces 14 118 14 [3,1,11,0,6,0,9,10,8,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step128598 : Forces 14 118 13 [3,1,11,0,6,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step158549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158550⟩, True.intro⟩, step158551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158552⟩, step158553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80536 : Forces 14 118 12 [3,1,11,0,6,0,9,10,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step128598
  decide +kernel

theorem step80537 : Forces 14 118 12 [3,1,0,11,6,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x36d9aa48a520528e4c831439882c518828c2),(370,p 0x1b6cb52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step80538 : Forces 14 118 12 [3,1,0,0,6,11,9,10,8,0,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step80539 : Forces 14 118 12 [3,1,0,0,6,0,9,10,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step80540 : Forces 14 118 12 [3,1,0,0,6,0,9,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step42139 : Forces 14 118 11 [3,1,0,0,6,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80536⟩, step80537⟩, True.intro⟩, step80538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80539⟩, step80540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42140 : Forces 14 118 11 [3,1,0,0,6,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 9999 [(106,p 0x6cd5a86ad25ca41c992628f2c518828c2),(639,p 0x6cd5a86ad254a41c990628f2c518828c2),(212,p 0x6cd5a86ad254a41c990628d2c518828c2),(320,p 0x365ad44c841c78e628b1c318818c2),(212,p 0x421018c60e18c4)] ?_
  decide +kernel

theorem step80541 : Forces 14 118 12 [3,1,0,0,6,0,9,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step80542 : Forces 14 118 12 [3,1,11,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step80543 : Forces 14 118 12 [3,1,0,11,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step80544 : Forces 14 118 12 [3,1,0,0,6,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step128599 : Forces 14 118 13 [3,1,0,0,6,0,9,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128600 : Forces 14 118 13 [3,1,12,0,6,0,9,11,8,0,10,5,2] [] Required := by
  refine priced 9998 [(588,p 0xd9aa48b520528e4c831468a41852082902),(588,p 0x2e52923c63142908),(1765,p 0x52943463142908)] ?_
  decide +kernel

theorem step128601 : Forces 14 118 13 [3,1,0,12,6,0,9,11,8,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step128602 : Forces 14 118 13 [3,1,0,0,6,12,9,11,8,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x366a922d4814a38f2c518828c2),(834,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step128603 : Forces 14 118 13 [3,1,0,0,6,0,9,11,8,12,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step80545 : Forces 14 118 12 [3,1,0,0,6,0,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step128599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128600⟩, step128601⟩, True.intro⟩, step128602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80546 : Forces 14 118 12 [3,1,0,0,6,0,9,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42141 : Forces 14 118 11 [3,1,0,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step80541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80542⟩, step80543⟩, True.intro⟩, step80544⟩, True.intro⟩, step80545⟩, True.intro⟩, step80546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22419 : Forces 14 118 10 [3,1,0,0,6,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42136⟩, step42137⟩, True.intro⟩, step42138⟩, True.intro⟩, step42139⟩, True.intro⟩, step42140⟩, step42141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42142 : Forces 14 118 11 [3,1,0,0,6,0,0,9,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step42143 : Forces 14 118 11 [3,1,10,0,6,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step42144 : Forces 14 118 11 [3,1,0,10,6,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0x6db35491aa4154c9314418834618830c2),(85,p 0x6db354916a4154c831439882c518828c2),(342,p 0x6db2d4914a41344731431882c518828c2),(598,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step42145 : Forces 14 118 11 [3,1,0,0,6,10,0,9,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step80547 : Forces 14 118 12 [3,1,0,0,6,0,10,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step158554 : Forces 14 118 14 [3,1,11,0,6,0,10,9,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step158555 : Forces 14 118 14 [3,1,11,13,6,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step158556 : Forces 14 118 14 [3,1,11,0,6,13,10,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step158557 : Forces 14 118 14 [3,1,11,0,6,0,10,9,8,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902)] ?_
  decide +kernel

theorem step158558 : Forces 14 118 14 [3,1,11,0,6,0,10,9,8,0,13,5,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa48b520528e4c831468a41852082902),(1,p 0x2a52923463142908),(2,p 0x52943463142908),(1,p 0x52943463142108)] ?_
  decide +kernel

theorem step128604 : Forces 14 118 13 [3,1,11,0,6,0,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step158554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158555⟩, True.intro⟩, step158556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158557⟩, step158558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80548 : Forces 14 118 12 [3,1,11,0,6,0,10,9,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step128604
  decide +kernel

theorem step80549 : Forces 14 118 12 [3,1,0,11,6,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step80550 : Forces 14 118 12 [3,1,0,0,6,11,10,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step80551 : Forces 14 118 12 [3,1,0,0,6,0,10,9,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step80552 : Forces 14 118 12 [3,1,0,0,6,0,10,9,8,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step42146 : Forces 14 118 11 [3,1,0,0,6,0,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80548⟩, step80549⟩, True.intro⟩, step80550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80551⟩, step80552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42147 : Forces 14 118 11 [3,1,0,0,6,0,0,9,8,10,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34618830c2),(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a992628d2c518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step42148 : Forces 14 118 11 [3,1,0,0,6,0,0,9,8,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step22420 : Forces 14 118 10 [3,1,0,0,6,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42143⟩, step42144⟩, True.intro⟩, step42145⟩, step42146⟩, True.intro⟩, True.intro⟩, step42147⟩, step42148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22421 : Forces 14 118 10 [3,1,0,0,6,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4aaa990628d2c518828c2)] ?_
  decide +kernel

theorem step42149 : Forces 14 118 11 [3,1,0,0,6,0,0,0,8,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step42150 : Forces 14 118 11 [3,1,10,0,6,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step42151 : Forces 14 118 11 [3,1,0,10,6,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step42152 : Forces 14 118 11 [3,1,0,0,6,10,0,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step80553 : Forces 14 118 12 [3,1,0,0,6,0,10,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step80554 : Forces 14 118 12 [3,1,11,0,6,0,10,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(182,p 0x1b35492a4a0e44731478a41852082902),(545,p 0x1b2d49264a0e44731478a41852082902),(182,p 0x1b2d49264a0e44731458a41852082902),(1273,p 0xa52889083863182108),(2727,p 0x14a508420318c)] ?_
  decide +kernel

theorem step80555 : Forces 14 118 12 [3,1,0,11,6,0,10,0,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step128605 : Forces 14 118 13 [3,1,0,0,6,11,10,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step128606 : Forces 14 118 13 [3,1,12,0,6,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128607 : Forces 14 118 13 [3,1,0,12,6,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd524b9483894184a0a2c518828c2),(667,p 0x6cd524a928389418420a2c518828c2),(333,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158559 : Forces 14 118 14 [3,1,0,0,6,11,10,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step158560 : Forces 14 118 14 [3,1,13,0,6,11,10,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158561 : Forces 14 118 14 [3,1,0,13,6,11,10,12,8,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step158562 : Forces 14 118 14 [3,1,0,0,6,11,10,12,8,13,9,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step128608 : Forces 14 118 13 [3,1,0,0,6,11,10,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158560⟩, step158561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128609 : Forces 14 118 13 [3,1,0,0,6,11,10,0,8,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step80556 : Forces 14 118 12 [3,1,0,0,6,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step128605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128606⟩, step128607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128608⟩, True.intro⟩, step128609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128610 : Forces 14 118 13 [3,1,0,0,6,0,10,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128611 : Forces 14 118 13 [3,1,12,0,6,0,10,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128612 : Forces 14 118 13 [3,1,0,12,6,0,10,11,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step128613 : Forces 14 118 13 [3,1,0,0,6,12,10,11,8,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x366a922d4814a38f2c518828c2),(834,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step128614 : Forces 14 118 13 [3,1,0,0,6,0,10,11,8,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step80557 : Forces 14 118 12 [3,1,0,0,6,0,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step128610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128611⟩, step128612⟩, True.intro⟩, step128613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80558 : Forces 14 118 12 [3,1,0,0,6,0,10,0,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42153 : Forces 14 118 11 [3,1,0,0,6,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step80553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80554⟩, step80555⟩, True.intro⟩, step80556⟩, True.intro⟩, step80557⟩, True.intro⟩, step80558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80559 : Forces 14 118 12 [3,1,0,0,6,0,0,10,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step80560 : Forces 14 118 12 [3,1,11,0,6,0,0,10,8,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b2d4914a41344731468a41852082902),(3,p 0xb94a4913463142908),(1,p 0x52944463182908),(3,p 0x52944463182108)] ?_
  decide +kernel

theorem step80561 : Forces 14 118 12 [3,1,0,11,6,0,0,10,8,0,9,5,2] [] Required := by
  refine priced 10000 [(222,p 0x1b35491aa4154c9314418834618830c2),(667,p 0x1b354916a4134c831439882c518828c2),(444,p 0xa52889a318a1c318818c2)] ?_
  decide +kernel

theorem step80562 : Forces 14 118 12 [3,1,0,0,6,11,0,10,8,0,9,5,2] [] Required := by
  refine priced 9999 [(714,p 0x1b35491aa41524e612728f34618828c2),(715,p 0xa52888e730b1c318818c2)] ?_
  decide +kernel

theorem step128615 : Forces 14 118 13 [3,1,0,0,6,0,11,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128616 : Forces 14 118 13 [3,1,12,0,6,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128617 : Forces 14 118 13 [3,1,0,12,6,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step128618 : Forces 14 118 13 [3,1,0,0,6,12,11,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step128619 : Forces 14 118 13 [3,1,0,0,6,0,11,10,8,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step80563 : Forces 14 118 12 [3,1,0,0,6,0,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step128615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128616⟩, step128617⟩, True.intro⟩, step128618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80564 : Forces 14 118 12 [3,1,0,0,6,0,0,10,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step42154 : Forces 14 118 11 [3,1,0,0,6,0,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step80559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80560⟩, step80561⟩, True.intro⟩, step80562⟩, step80563⟩, True.intro⟩, True.intro⟩, step80564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42155 : Forces 14 118 11 [3,1,0,0,6,0,0,0,8,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step22422 : Forces 14 118 10 [3,1,0,0,6,0,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step42149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42150⟩, step42151⟩, True.intro⟩, step42152⟩, step42153⟩, step42154⟩, True.intro⟩, step42155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12128 : Forces 14 118 9 [3,1,0,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22416⟩, step22417⟩, True.intro⟩, step22418⟩, step22419⟩, step22420⟩, True.intro⟩, step22421⟩, step22422⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
