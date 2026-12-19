import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20641 : Forces 14 118 10 [1,7,0,0,4,0,0,0,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step38284 : Forces 14 118 11 [1,7,9,0,4,0,0,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step38285 : Forces 14 118 11 [1,7,9,10,4,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step72519 : Forces 14 118 12 [1,7,9,0,4,10,0,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step72520 : Forces 14 118 12 [1,7,9,11,4,10,0,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step119582 : Forces 14 118 13 [1,7,9,0,4,10,11,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step119583 : Forces 14 118 13 [1,7,9,12,4,10,11,0,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step119584 : Forces 14 118 13 [1,7,9,0,4,10,11,12,6,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x1b54a5242108)] ?_
  decide +kernel

theorem step153652 : Forces 14 118 14 [1,7,9,0,4,10,11,0,6,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153653 : Forces 14 118 14 [1,7,9,13,4,10,11,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step153654 : Forces 14 118 14 [1,7,9,0,4,10,11,13,6,12,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x1b356a1ab48b5a078c41852082902),(217,p 0xd5ac2108)] ?_
  decide +kernel

theorem step153655 : Forces 14 118 14 [1,7,9,0,4,10,11,0,6,12,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step119585 : Forces 14 118 13 [1,7,9,0,4,10,11,0,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step153652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153654⟩, True.intro⟩, True.intro⟩, step153655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119586 : Forces 14 118 13 [1,7,9,0,4,10,11,0,6,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72521 : Forces 14 118 12 [1,7,9,0,4,10,11,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step119582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119584⟩, True.intro⟩, step119585⟩, step119586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72522 : Forces 14 118 12 [1,7,9,0,4,10,0,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step72523 : Forces 14 118 12 [1,7,9,0,4,10,0,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step72524 : Forces 14 118 12 [1,7,9,0,4,10,0,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38286 : Forces 14 118 11 [1,7,9,0,4,10,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step72519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72520⟩, True.intro⟩, True.intro⟩, step72521⟩, step72522⟩, True.intro⟩, step72523⟩, step72524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72525 : Forces 14 118 12 [1,7,9,0,4,0,10,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72526 : Forces 14 118 12 [1,7,9,11,4,0,10,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step119587 : Forces 14 118 13 [1,7,9,0,4,11,10,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step119588 : Forces 14 118 13 [1,7,9,12,4,11,10,0,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step119589 : Forces 14 118 13 [1,7,9,0,4,11,10,12,6,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x1b54a5242108)] ?_
  decide +kernel

theorem step153656 : Forces 14 118 14 [1,7,9,0,4,11,10,0,6,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153657 : Forces 14 118 14 [1,7,9,13,4,11,10,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step153658 : Forces 14 118 14 [1,7,9,0,4,11,10,13,6,12,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x1b356a1ab48b5a078c41852082902),(217,p 0xd5ac2108)] ?_
  decide +kernel

theorem step153659 : Forces 14 118 14 [1,7,9,0,4,11,10,0,6,12,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step119590 : Forces 14 118 13 [1,7,9,0,4,11,10,0,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step153656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153658⟩, True.intro⟩, True.intro⟩, step153659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119591 : Forces 14 118 13 [1,7,9,0,4,11,10,0,6,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72527 : Forces 14 118 12 [1,7,9,0,4,11,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step119587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119589⟩, True.intro⟩, step119590⟩, step119591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72528 : Forces 14 118 12 [1,7,9,0,4,0,10,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step72529 : Forces 14 118 12 [1,7,9,0,4,0,10,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step72530 : Forces 14 118 12 [1,7,9,0,4,0,10,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38287 : Forces 14 118 11 [1,7,9,0,4,0,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step72525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72526⟩, True.intro⟩, step72527⟩, True.intro⟩, step72528⟩, True.intro⟩, step72529⟩, step72530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38288 : Forces 14 118 11 [1,7,9,0,4,0,0,10,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step38289 : Forces 14 118 11 [1,7,9,0,4,0,0,0,6,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step38290 : Forces 14 118 11 [1,7,9,0,4,0,0,0,6,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0x2a52924cf3463142908)] ?_
  decide +kernel

theorem step20642 : Forces 14 118 10 [1,7,9,0,4,0,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38285⟩, True.intro⟩, step38286⟩, step38287⟩, step38288⟩, True.intro⟩, step38289⟩, step38290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20643 : Forces 14 118 10 [1,7,0,9,4,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xdb66a926d54c9314418834618830c2),(1,p 0xdb66a925534c8314398834518828c2),(2,p 0xdb66a9255344831439882c518828c2),(1,p 0x2d6b2239ce),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step38291 : Forces 14 118 11 [1,7,0,0,4,9,0,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step72531 : Forces 14 118 12 [1,7,10,0,4,9,0,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step72532 : Forces 14 118 12 [1,7,10,11,4,9,0,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step72533 : Forces 14 118 12 [1,7,10,0,4,9,11,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(834,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step72534 : Forces 14 118 12 [1,7,10,0,4,9,0,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step72535 : Forces 14 118 12 [1,7,10,0,4,9,0,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step72536 : Forces 14 118 12 [1,7,10,0,4,9,0,0,6,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4933c73982908)] ?_
  decide +kernel

theorem step38292 : Forces 14 118 11 [1,7,10,0,4,9,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step72531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72532⟩, True.intro⟩, True.intro⟩, step72533⟩, step72534⟩, True.intro⟩, step72535⟩, step72536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38293 : Forces 14 118 11 [1,7,0,10,4,9,0,0,6,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step38294 : Forces 14 118 11 [1,7,0,0,4,9,10,0,6,0,0,3,2] [] Required := by
  refine priced 9997 [(658,p 0x6db35492e520e250612828f34518828c2),(131,p 0x6db35492a4a0e250610828f34518828c2),(264,p 0x1b5ca524990838b1c318818c2),(131,p 0x1b54a524990838b1c318818c2),(263,p 0x6d5294912840b1c318818c2)] ?_
  decide +kernel

theorem step38295 : Forces 14 118 11 [1,7,0,0,4,9,0,10,6,0,0,3,2] [] Required := by
  refine priced 10003 [(702,p 0x6db35491aa41524e612728f34618830c2),(351,p 0x36a94a4931ce60e728b1c318818c2),(175,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step38296 : Forces 14 118 11 [1,7,0,0,4,9,0,0,6,10,0,3,2] [] Required := by
  refine priced 10004 [(109,p 0x6cd5a86ad26d524e612728f34518828c2),(543,p 0x6cd5a86ad25d524e612728f34518828c2),(218,p 0x6cd5a86ad25d524e610728f34518828c2),(217,p 0x3662d44cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step38297 : Forces 14 118 11 [1,7,0,0,4,9,0,0,6,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20644 : Forces 14 118 10 [1,7,0,0,4,9,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38292⟩, step38293⟩, True.intro⟩, True.intro⟩, step38294⟩, step38295⟩, True.intro⟩, step38296⟩, step38297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38298 : Forces 14 118 11 [1,7,0,0,4,0,9,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step72537 : Forces 14 118 12 [1,7,10,0,4,0,9,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72538 : Forces 14 118 12 [1,7,10,11,4,0,9,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step119592 : Forces 14 118 13 [1,7,10,0,4,11,9,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step119593 : Forces 14 118 13 [1,7,10,12,4,11,9,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step119594 : Forces 14 118 13 [1,7,10,0,4,11,9,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step119595 : Forces 14 118 13 [1,7,10,0,4,11,9,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step119596 : Forces 14 118 13 [1,7,10,0,4,11,9,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72539 : Forces 14 118 12 [1,7,10,0,4,11,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step119592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119594⟩, True.intro⟩, step119595⟩, step119596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72540 : Forces 14 118 12 [1,7,10,0,4,0,9,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step72541 : Forces 14 118 12 [1,7,10,0,4,0,9,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step119597 : Forces 14 118 13 [1,7,10,0,4,0,9,0,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step119598 : Forces 14 118 13 [1,7,10,12,4,0,9,0,6,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step119599 : Forces 14 118 13 [1,7,10,0,4,12,9,0,6,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step119600 : Forces 14 118 13 [1,7,10,0,4,0,9,12,6,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step119601 : Forces 14 118 13 [1,7,10,0,4,0,9,0,6,12,11,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step72542 : Forces 14 118 12 [1,7,10,0,4,0,9,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step119597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119598⟩, True.intro⟩, step119599⟩, True.intro⟩, step119600⟩, True.intro⟩, step119601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38299 : Forces 14 118 11 [1,7,10,0,4,0,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step72537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72538⟩, True.intro⟩, step72539⟩, True.intro⟩, step72540⟩, True.intro⟩, step72541⟩, step72542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38300 : Forces 14 118 11 [1,7,0,10,4,0,9,0,6,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6db35492a520e4c8314398834518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step38301 : Forces 14 118 11 [1,7,0,0,4,10,9,0,6,0,0,3,2] [] Required := by
  refine priced 9997 [(658,p 0x6db35492e520e250612828f34518828c2),(131,p 0x6db35492a4a0e250610828f34518828c2),(264,p 0x1b5ca524990838b1c318818c2),(131,p 0x1b54a524990838b1c318818c2),(263,p 0x6d5294912840b1c318818c2)] ?_
  decide +kernel

theorem step72543 : Forces 14 118 12 [1,7,0,0,4,0,9,10,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step72544 : Forces 14 118 12 [1,7,11,0,4,0,9,10,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step72545 : Forces 14 118 12 [1,7,0,11,4,0,9,10,6,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x36d9aa48b520528e4c9314398834518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step72546 : Forces 14 118 12 [1,7,0,0,4,11,9,10,6,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x36d9aa48d5205a8e294614a2913c618830c2),(285,p 0xdb66a922d4814a39134518828c2),(1143,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step72547 : Forces 14 118 12 [1,7,0,0,4,0,9,10,6,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72548 : Forces 14 118 12 [1,7,0,0,4,0,9,10,6,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step38302 : Forces 14 118 11 [1,7,0,0,4,0,9,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step72543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72544⟩, step72545⟩, True.intro⟩, step72546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72547⟩, step72548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38303 : Forces 14 118 11 [1,7,0,0,4,0,9,0,6,10,0,3,2] [] Required := by
  refine priced 10001 [(412,p 0x6cd5a86ad25ca41c992628f34518828c2),(103,p 0x6cd5a86ad25ca41c990628f34518828c2),(413,p 0x6cd5a86ad25ca41c990628f2c518828c2),(103,p 0x6cd5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step72549 : Forces 14 118 12 [1,7,0,0,4,0,9,0,6,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step119602 : Forces 14 118 13 [1,7,11,0,4,0,9,0,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step119603 : Forces 14 118 13 [1,7,11,12,4,0,9,0,6,0,10,3,2] [] Required := by
  refine priced 10003 [(1053,p 0x1b35492a4a0e4483143988),(526,p 0x14a51321071e318a),(1053,p 0x4210)] ?_
  decide +kernel

theorem step170129 : Forces 14 118 15 [1,7,11,0,4,12,9,0,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step170130 : Forces 14 118 15 [1,7,11,14,4,12,9,0,6,0,10,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step170131 : Forces 14 118 15 [1,7,11,0,4,12,9,14,6,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step170132 : Forces 14 118 15 [1,7,11,0,4,12,9,0,6,14,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step153660 : Forces 14 118 14 [1,7,11,0,4,12,9,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step170129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170131⟩, True.intro⟩, step170132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119604 : Forces 14 118 13 [1,7,11,0,4,12,9,0,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step153660
  decide +kernel

theorem step119605 : Forces 14 118 13 [1,7,11,0,4,0,9,12,6,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step119606 : Forces 14 118 13 [1,7,11,0,4,0,9,0,6,12,10,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step72550 : Forces 14 118 12 [1,7,11,0,4,0,9,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step119602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119603⟩, True.intro⟩, step119604⟩, True.intro⟩, step119605⟩, True.intro⟩, step119606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72551 : Forces 14 118 12 [1,7,0,11,4,0,9,0,6,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step72552 : Forces 14 118 12 [1,7,0,0,4,11,9,0,6,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step119607 : Forces 14 118 13 [1,7,0,0,4,0,9,11,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step119608 : Forces 14 118 13 [1,7,12,0,4,0,9,11,6,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step170133 : Forces 14 118 15 [1,7,0,12,4,0,9,11,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step170134 : Forces 14 118 15 [1,7,14,12,4,0,9,11,6,0,10,3,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step170135 : Forces 14 118 15 [1,7,0,12,4,14,9,11,6,0,10,3,2] [] Required := by
  refine priced 20 [(1,p 0xd9aa48b520528e34518828c2),(1,p 0x6cd524529034518828c2)] ?_
  decide +kernel

theorem step170136 : Forces 14 118 15 [1,7,0,12,4,0,9,11,6,14,10,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step153661 : Forces 14 118 14 [1,7,0,12,4,0,9,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step170133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170134⟩, True.intro⟩, True.intro⟩, step170135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119609 : Forces 14 118 13 [1,7,0,12,4,0,9,11,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step153661
  decide +kernel

theorem step119610 : Forces 14 118 13 [1,7,0,0,4,12,9,11,6,0,10,3,2] [] Required := by
  refine priced 10000 [(625,p 0x366a92354814a39134518828c2),(156,p 0xd94a48b1c318818c2),(1094,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step119611 : Forces 14 118 13 [1,7,0,0,4,0,9,11,6,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step72553 : Forces 14 118 12 [1,7,0,0,4,0,9,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step119607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119608⟩, step119609⟩, True.intro⟩, step119610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72554 : Forces 14 118 12 [1,7,0,0,4,0,9,0,6,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step38304 : Forces 14 118 11 [1,7,0,0,4,0,9,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step72549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72550⟩, step72551⟩, True.intro⟩, step72552⟩, True.intro⟩, step72553⟩, True.intro⟩, step72554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20645 : Forces 14 118 10 [1,7,0,0,4,0,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38299⟩, step38300⟩, True.intro⟩, step38301⟩, True.intro⟩, step38302⟩, True.intro⟩, step38303⟩, step38304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38305 : Forces 14 118 11 [1,7,0,0,4,0,0,9,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step72555 : Forces 14 118 12 [1,7,10,0,4,0,0,9,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step72556 : Forces 14 118 12 [1,7,10,11,4,0,0,9,6,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step72557 : Forces 14 118 12 [1,7,10,0,4,11,0,9,6,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step119612 : Forces 14 118 13 [1,7,10,0,4,0,11,9,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119613 : Forces 14 118 13 [1,7,10,12,4,0,11,9,6,0,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step119614 : Forces 14 118 13 [1,7,10,0,4,12,11,9,6,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x6db354916a40a51c78c41852082902),(217,p 0x6ca5282108)] ?_
  decide +kernel

theorem step119615 : Forces 14 118 13 [1,7,10,0,4,0,11,9,6,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step119616 : Forces 14 118 13 [1,7,10,0,4,0,11,9,6,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72558 : Forces 14 118 12 [1,7,10,0,4,0,11,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step119612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119613⟩, True.intro⟩, step119614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119615⟩, step119616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72559 : Forces 14 118 12 [1,7,10,0,4,0,0,9,6,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step72560 : Forces 14 118 12 [1,7,10,0,4,0,0,9,6,0,11,3,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa4154c931478c41852082902),(1333,p 0x14a5113463142908)] ?_
  decide +kernel

theorem step38306 : Forces 14 118 11 [1,7,10,0,4,0,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step72555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72556⟩, True.intro⟩, step72557⟩, step72558⟩, True.intro⟩, True.intro⟩, step72559⟩, step72560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38307 : Forces 14 118 11 [1,7,0,10,4,0,0,9,6,0,0,3,2] [] Required := by
  refine priced 9998 [(241,p 0x6db35491aa4154c9314418834618830c2),(602,p 0x6db354916a4154c8314398834518828c2),(241,p 0x6ca52889a318a24318818c2),(121,p 0x6ad63c631818c6)] ?_
  decide +kernel

theorem step38308 : Forces 14 118 11 [1,7,0,0,4,10,0,9,6,0,0,3,2] [] Required := by
  refine priced 10003 [(702,p 0x6db35491aa41524e612728f34618830c2),(351,p 0x36a94a4931ce60e728b1c318818c2),(175,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step38309 : Forces 14 118 11 [1,7,0,0,4,0,10,9,6,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x6db354918a40a51c992628f34518828c2),(416,p 0x6db354916a40a51c992628f34518828c2),(417,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step38310 : Forces 14 118 11 [1,7,0,0,4,0,0,9,6,10,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682a992628f34518828c2),(454,p 0x6cd5a86ad22d682a992628f34518828c2)] ?_
  decide +kernel

theorem step38311 : Forces 14 118 11 [1,7,0,0,4,0,0,9,6,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step20646 : Forces 14 118 10 [1,7,0,0,4,0,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38306⟩, step38307⟩, True.intro⟩, step38308⟩, step38309⟩, True.intro⟩, True.intro⟩, step38310⟩, step38311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20647 : Forces 14 118 10 [1,7,0,0,4,0,0,0,6,9,0,3,2] [] Required := by
  refine priced 10004 [(366,p 0xd9ab50d5a4caa992628f34518828c2),(488,p 0xd9ab50d5a4baa990628f34518828c2),(122,p 0xd9ab50d5a4aa688e628d2c318818c2),(365,p 0x3c631818c6)] ?_
  decide +kernel

theorem step38312 : Forces 14 118 11 [1,7,0,0,4,0,0,0,6,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step38313 : Forces 14 118 11 [1,7,10,0,4,0,0,0,6,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x2a52924cf3463142908)] ?_
  decide +kernel

theorem step38314 : Forces 14 118 11 [1,7,0,10,4,0,0,0,6,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step38315 : Forces 14 118 11 [1,7,0,0,4,10,0,0,6,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step72561 : Forces 14 118 12 [1,7,0,0,4,0,10,0,6,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step153662 : Forces 14 118 14 [1,7,11,0,4,0,10,0,6,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step153663 : Forces 14 118 14 [1,7,11,13,4,0,10,0,6,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step178916 : Forces 14 118 16 [1,7,11,0,4,13,10,0,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step178917 : Forces 14 118 16 [1,7,11,15,4,13,10,0,6,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step183958 : Forces 14 118 17 [1,7,11,0,4,13,10,15,6,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c78c41852082902),(2,p 0xd94a48a52068841842082102),(2,p 0xa5282108)] ?_
  decide +kernel

theorem step183959 : Forces 14 118 17 [1,7,11,16,4,13,10,15,6,0,9,3,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step183960 : Forces 14 118 17 [1,7,11,0,4,13,10,15,6,16,9,3,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step178918 : Forces 14 118 16 [1,7,11,0,4,13,10,15,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step183958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178919 : Forces 14 118 16 [1,7,11,0,4,13,10,0,6,15,9,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step170137 : Forces 14 118 15 [1,7,11,0,4,13,10,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step178916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178918⟩, True.intro⟩, step178919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153664 : Forces 14 118 14 [1,7,11,0,4,13,10,0,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170137
  decide +kernel

theorem step153665 : Forces 14 118 14 [1,7,11,0,4,0,10,13,6,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step153666 : Forces 14 118 14 [1,7,11,0,4,0,10,0,6,13,9,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step119617 : Forces 14 118 13 [1,7,11,0,4,0,10,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step153662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153663⟩, True.intro⟩, step153664⟩, True.intro⟩, step153665⟩, True.intro⟩, step153666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72562 : Forces 14 118 12 [1,7,11,0,4,0,10,0,6,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step119617
  decide +kernel

theorem step72563 : Forces 14 118 12 [1,7,0,11,4,0,10,0,6,0,9,3,2] [] Required := by
  refine priced 9997 [(238,p 0x1b35492e520e4c9314398834518828c2),(476,p 0x1b35492e520e4c8314398834518828c2),(238,p 0x1b35492a4a0e4c8314398834518828c2),(238,p 0x10840631818c6),(239,p 0x842018c6),(238,p 0x4210)] ?_
  decide +kernel

theorem step153667 : Forces 14 118 14 [1,7,0,0,4,11,10,0,6,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step153668 : Forces 14 118 14 [1,7,13,0,4,11,10,0,6,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step153669 : Forces 14 118 14 [1,7,0,13,4,11,10,0,6,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524b948389418420a34518828c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step153670 : Forces 14 118 14 [1,7,0,0,4,11,10,13,6,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x366a922d4814a38f34518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step153671 : Forces 14 118 14 [1,7,0,0,4,11,10,0,6,13,9,3,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step119618 : Forces 14 118 13 [1,7,0,0,4,11,10,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step153667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153668⟩, step153669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153670⟩, True.intro⟩, step153671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72564 : Forces 14 118 12 [1,7,0,0,4,11,10,0,6,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step119618
  decide +kernel

theorem step72565 : Forces 14 118 12 [1,7,0,0,4,0,10,11,6,0,9,3,2] [] Required := by
  refine priced 5002 [(349,p 0x1b35491aa40a51c992628f34518828c2),(465,p 0xa52868c628b1c318818c2),(116,p 0xd18c51618c6)] ?_
  decide +kernel

theorem step72566 : Forces 14 118 12 [1,7,0,0,4,0,10,0,6,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step38316 : Forces 14 118 11 [1,7,0,0,4,0,10,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step72561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72562⟩, step72563⟩, True.intro⟩, step72564⟩, True.intro⟩, step72565⟩, True.intro⟩, step72566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38317 : Forces 14 118 11 [1,7,0,0,4,0,0,10,6,0,9,3,2] [] Required := by
  refine priced 10004 [(667,p 0x366a9235482a992628f34518828c2),(1000,p 0x294a2268c628b1c318818c2),(333,p 0x529444d18c51618c6)] ?_
  decide +kernel

theorem step38318 : Forces 14 118 11 [1,7,0,0,4,0,0,0,6,10,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step20648 : Forces 14 118 10 [1,7,0,0,4,0,0,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step38312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38313⟩, step38314⟩, True.intro⟩, step38315⟩, step38316⟩, step38317⟩, True.intro⟩, step38318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10985 : Forces 14 118 9 [1,7,0,0,4,0,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step20641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20642⟩, step20643⟩, True.intro⟩, step20644⟩, step20645⟩, step20646⟩, True.intro⟩, step20647⟩, step20648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4674 : Forces 14 118 8 [1,7,0,0,4,0,0,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step10985
  decide +kernel

end Pure14L118
