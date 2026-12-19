import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13365 : Forces 14 118 10 [1,6,8,0,0,0,4,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a278c41852082902),(2,p 0x1b6d554941c89e68841842082102),(2,p 0x1b5534c841c79a2108)] ?_
  decide +kernel

theorem step13366 : Forces 14 118 10 [1,6,8,9,0,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0xdb6daa520e4d11ca40a51852882942),(715,p 0x1b6554c941c89e2948)] ?_
  decide +kernel

theorem step25402 : Forces 14 118 11 [1,6,8,0,9,0,4,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step25403 : Forces 14 118 11 [1,6,8,10,9,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step25404 : Forces 14 118 11 [1,6,8,0,9,10,4,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step25405 : Forces 14 118 11 [1,6,8,0,9,0,4,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step47109 : Forces 14 118 12 [1,6,8,0,9,0,4,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step47110 : Forces 14 118 12 [1,6,8,11,9,0,4,0,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step47111 : Forces 14 118 12 [1,6,8,0,9,11,4,0,10,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step47112 : Forces 14 118 12 [1,6,8,0,9,0,4,11,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step85601 : Forces 14 118 13 [1,6,8,0,9,0,4,0,10,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85602 : Forces 14 118 13 [1,6,8,12,9,0,4,0,10,11,0,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step85603 : Forces 14 118 13 [1,6,8,0,9,12,4,0,10,11,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step132319 : Forces 14 118 14 [1,6,8,0,9,0,4,12,10,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132320 : Forces 14 118 14 [1,6,8,13,9,0,4,12,10,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step132321 : Forces 14 118 14 [1,6,8,0,9,13,4,12,10,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step132322 : Forces 14 118 14 [1,6,8,0,9,0,4,12,10,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step85604 : Forces 14 118 13 [1,6,8,0,9,0,4,12,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step132319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132320⟩, True.intro⟩, step132321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85605 : Forces 14 118 13 [1,6,8,0,9,0,4,0,10,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47113 : Forces 14 118 12 [1,6,8,0,9,0,4,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step85601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85602⟩, True.intro⟩, step85603⟩, True.intro⟩, step85604⟩, True.intro⟩, True.intro⟩, step85605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47114 : Forces 14 118 12 [1,6,8,0,9,0,4,0,10,0,11,2,3] [] Required := by
  refine priced 25 [(1,p 0x1b35492a4a0e44731478a41852082902),(1,p 0x1b3149264a0e44731458a41842082102),(4,p 0xa52889083873182108),(1,p 0xa52889083863182108),(4,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step25406 : Forces 14 118 11 [1,6,8,0,9,0,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47110⟩, True.intro⟩, step47111⟩, True.intro⟩, step47112⟩, True.intro⟩, step47113⟩, step47114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47115 : Forces 14 118 12 [1,6,8,0,9,0,4,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step47116 : Forces 14 118 12 [1,6,8,11,9,0,4,0,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step47117 : Forces 14 118 12 [1,6,8,0,9,11,4,0,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step47118 : Forces 14 118 12 [1,6,8,0,9,0,4,11,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step85606 : Forces 14 118 13 [1,6,8,0,9,0,4,0,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85607 : Forces 14 118 13 [1,6,8,12,9,0,4,0,11,10,0,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step85608 : Forces 14 118 13 [1,6,8,0,9,12,4,0,11,10,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step132323 : Forces 14 118 14 [1,6,8,0,9,0,4,12,11,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132324 : Forces 14 118 14 [1,6,8,13,9,0,4,12,11,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step186388 : Forces 14 118 19 [1,6,8,0,9,13,4,12,11,10,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186389 : Forces 14 118 19 [1,6,8,18,9,13,4,12,11,10,0,2,3] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step186390 : Forces 14 118 19 [1,6,8,0,9,13,4,12,11,10,18,2,3] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step184872 : Forces 14 118 18 [1,6,8,0,9,13,4,12,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step186388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180623 : Forces 14 118 17 [1,6,8,0,9,13,4,12,11,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step184872
  decide +kernel

theorem step173563 : Forces 14 118 16 [1,6,8,0,9,13,4,12,11,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step180623
  decide +kernel

theorem step160421 : Forces 14 118 15 [1,6,8,0,9,13,4,12,11,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173563
  decide +kernel

theorem step132325 : Forces 14 118 14 [1,6,8,0,9,13,4,12,11,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160421
  decide +kernel

theorem step132326 : Forces 14 118 14 [1,6,8,0,9,0,4,12,11,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step85609 : Forces 14 118 13 [1,6,8,0,9,0,4,12,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step132323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132324⟩, True.intro⟩, step132325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85610 : Forces 14 118 13 [1,6,8,0,9,0,4,0,11,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47119 : Forces 14 118 12 [1,6,8,0,9,0,4,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step85606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85607⟩, True.intro⟩, step85608⟩, True.intro⟩, step85609⟩, True.intro⟩, True.intro⟩, step85610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47120 : Forces 14 118 12 [1,6,8,0,9,0,4,0,0,10,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x2a990838f18c5162106)] ?_
  decide +kernel

theorem step25407 : Forces 14 118 11 [1,6,8,0,9,0,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47116⟩, True.intro⟩, step47117⟩, True.intro⟩, step47118⟩, step47119⟩, True.intro⟩, step47120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25408 : Forces 14 118 11 [1,6,8,0,9,0,4,0,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13367 : Forces 14 118 10 [1,6,8,0,9,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25403⟩, True.intro⟩, step25404⟩, True.intro⟩, step25405⟩, step25406⟩, step25407⟩, step25408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25409 : Forces 14 118 11 [1,6,8,0,0,9,4,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step25410 : Forces 14 118 11 [1,6,8,10,0,9,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6d529071283111ca40a51852882942),(715,p 0xdb2aa64a0e21061e2948)] ?_
  decide +kernel

theorem step25411 : Forces 14 118 11 [1,6,8,0,10,9,4,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x6db6d5290712830841478c41852082902),(769,p 0x1b55544841c2108),(770,p 0x1755344841c2108)] ?_
  decide +kernel

theorem step25412 : Forces 14 118 11 [1,6,8,0,0,9,4,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step47121 : Forces 14 118 12 [1,6,8,0,0,9,4,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step47122 : Forces 14 118 12 [1,6,8,11,0,9,4,0,10,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x6d92949264a0e21061e3148)] ?_
  decide +kernel

theorem step85611 : Forces 14 118 13 [1,6,8,0,11,9,4,0,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step85612 : Forces 14 118 13 [1,6,8,12,11,9,4,0,10,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step85613 : Forces 14 118 13 [1,6,8,0,11,9,4,12,10,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6db354916a40a51c78c41862083102),(1,p 0x6d52949162106),(3,p 0x2e5294)] ?_
  decide +kernel

theorem step180624 : Forces 14 118 17 [1,6,8,0,11,9,4,0,10,12,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step180625 : Forces 14 118 17 [1,6,8,16,11,9,4,0,10,12,0,2,3] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step180626 : Forces 14 118 17 [1,6,8,0,11,9,4,16,10,12,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step180627 : Forces 14 118 17 [1,6,8,0,11,9,4,0,10,12,16,2,3] [] Required := by
  refine priced 2 [(1,p 0x44841c2108)] ?_
  decide +kernel

theorem step173564 : Forces 14 118 16 [1,6,8,0,11,9,4,0,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step180624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180626⟩, True.intro⟩, True.intro⟩, step180627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160422 : Forces 14 118 15 [1,6,8,0,11,9,4,0,10,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173564
  decide +kernel

theorem step132327 : Forces 14 118 14 [1,6,8,0,11,9,4,0,10,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160422
  decide +kernel

theorem step85614 : Forces 14 118 13 [1,6,8,0,11,9,4,0,10,12,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132327
  decide +kernel

theorem step85615 : Forces 14 118 13 [1,6,8,0,11,9,4,0,10,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47123 : Forces 14 118 12 [1,6,8,0,11,9,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step85611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85613⟩, True.intro⟩, step85614⟩, step85615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47124 : Forces 14 118 12 [1,6,8,0,0,9,4,11,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step85616 : Forces 14 118 13 [1,6,8,0,0,9,4,0,10,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step85617 : Forces 14 118 13 [1,6,8,12,0,9,4,0,10,11,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b356a1ab49529071283111ca40a51852882942),(715,p 0x1b316a264a0e21061e2948)] ?_
  decide +kernel

theorem step85618 : Forces 14 118 13 [1,6,8,0,12,9,4,0,10,11,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step85619 : Forces 14 118 13 [1,6,8,0,0,9,4,12,10,11,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xd5ac6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step85620 : Forces 14 118 13 [1,6,8,0,0,9,4,0,10,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47125 : Forces 14 118 12 [1,6,8,0,0,9,4,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step85616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85617⟩, step85618⟩, True.intro⟩, True.intro⟩, step85619⟩, True.intro⟩, True.intro⟩, step85620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47126 : Forces 14 118 12 [1,6,8,0,0,9,4,0,10,0,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25413 : Forces 14 118 11 [1,6,8,0,0,9,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47122⟩, step47123⟩, True.intro⟩, True.intro⟩, step47124⟩, True.intro⟩, step47125⟩, step47126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47127 : Forces 14 118 12 [1,6,8,0,0,9,4,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step47128 : Forces 14 118 12 [1,6,8,11,0,9,4,0,0,10,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x366ad46d529071283111ca40a51852882942),(715,p 0x6cc5a8aa64a0e21061e2948)] ?_
  decide +kernel

theorem step85621 : Forces 14 118 13 [1,6,8,0,11,9,4,0,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step85622 : Forces 14 118 13 [1,6,8,12,11,9,4,0,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step85623 : Forces 14 118 13 [1,6,8,0,11,9,4,12,0,10,0,2,3] [] Required := by
  refine priced 10002 [(1333,p 0x6cd5a8a94940949c68a41842082102),(334,p 0xd9ab5152928122106),(2000,p 0x4a52)] ?_
  decide +kernel

theorem step180628 : Forces 14 118 17 [1,6,8,0,11,9,4,0,12,10,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step180629 : Forces 14 118 17 [1,6,8,16,11,9,4,0,12,10,0,2,3] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step180630 : Forces 14 118 17 [1,6,8,0,11,9,4,16,12,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step180631 : Forces 14 118 17 [1,6,8,0,11,9,4,0,12,10,16,2,3] [] Required := by
  refine priced 2 [(1,p 0x44841c2108)] ?_
  decide +kernel

theorem step173565 : Forces 14 118 16 [1,6,8,0,11,9,4,0,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step180628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180630⟩, True.intro⟩, True.intro⟩, step180631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160423 : Forces 14 118 15 [1,6,8,0,11,9,4,0,12,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173565
  decide +kernel

theorem step132328 : Forces 14 118 14 [1,6,8,0,11,9,4,0,12,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160423
  decide +kernel

theorem step85624 : Forces 14 118 13 [1,6,8,0,11,9,4,0,12,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132328
  decide +kernel

theorem step85625 : Forces 14 118 13 [1,6,8,0,11,9,4,0,0,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47129 : Forces 14 118 12 [1,6,8,0,11,9,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step85621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85623⟩, step85624⟩, True.intro⟩, step85625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47130 : Forces 14 118 12 [1,6,8,0,0,9,4,11,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step85626 : Forces 14 118 13 [1,6,8,0,0,9,4,0,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step85627 : Forces 14 118 13 [1,6,8,12,0,9,4,0,11,10,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b356a1ab49529071283111ca40a51852882942),(715,p 0x1b316a264a0e21061e2948)] ?_
  decide +kernel

theorem step85628 : Forces 14 118 13 [1,6,8,0,12,9,4,0,11,10,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step85629 : Forces 14 118 13 [1,6,8,0,0,9,4,12,11,10,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xd5ac6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step85630 : Forces 14 118 13 [1,6,8,0,0,9,4,0,11,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47131 : Forces 14 118 12 [1,6,8,0,0,9,4,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step85626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85627⟩, step85628⟩, True.intro⟩, True.intro⟩, step85629⟩, True.intro⟩, True.intro⟩, step85630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47132 : Forces 14 118 12 [1,6,8,0,0,9,4,0,0,10,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25414 : Forces 14 118 11 [1,6,8,0,0,9,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47128⟩, step47129⟩, True.intro⟩, True.intro⟩, step47130⟩, step47131⟩, True.intro⟩, step47132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25415 : Forces 14 118 11 [1,6,8,0,0,9,4,0,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13368 : Forces 14 118 10 [1,6,8,0,0,9,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25410⟩, step25411⟩, True.intro⟩, True.intro⟩, step25412⟩, step25413⟩, step25414⟩, step25415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13369 : Forces 14 118 10 [1,6,8,0,0,0,4,9,0,0,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0xdb6a94940949c89e58a41842082102),(769,p 0xdb2a94940949c89e58a41842082102),(770,p 0x6554c94a07962108),(769,p 0x1525291a294a)] ?_
  decide +kernel

theorem step25416 : Forces 14 118 11 [1,6,8,0,0,0,4,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step25417 : Forces 14 118 11 [1,6,8,10,0,0,4,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x6db31492a520e4cf1ca40c51852882942),(1429,p 0xdaa52924c841c7962948)] ?_
  decide +kernel

theorem step47133 : Forces 14 118 12 [1,6,8,0,10,0,4,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step47134 : Forces 14 118 12 [1,6,8,11,10,0,4,0,9,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step47135 : Forces 14 118 12 [1,6,8,0,10,11,4,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step47136 : Forces 14 118 12 [1,6,8,0,10,0,4,11,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step85631 : Forces 14 118 13 [1,6,8,0,10,0,4,0,9,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85632 : Forces 14 118 13 [1,6,8,12,10,0,4,0,9,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step132329 : Forces 14 118 14 [1,6,8,0,10,12,4,0,9,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132330 : Forces 14 118 14 [1,6,8,13,10,12,4,0,9,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step132331 : Forces 14 118 14 [1,6,8,0,10,12,4,13,9,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step132332 : Forces 14 118 14 [1,6,8,0,10,12,4,0,9,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step85633 : Forces 14 118 13 [1,6,8,0,10,12,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step132329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132331⟩, True.intro⟩, True.intro⟩, step132332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132333 : Forces 14 118 14 [1,6,8,0,10,0,4,12,9,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132334 : Forces 14 118 14 [1,6,8,13,10,0,4,12,9,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186391 : Forces 14 118 19 [1,6,8,0,10,13,4,12,9,11,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186392 : Forces 14 118 19 [1,6,8,18,10,13,4,12,9,11,0,2,3] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step186393 : Forces 14 118 19 [1,6,8,0,10,13,4,12,9,11,18,2,3] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step184873 : Forces 14 118 18 [1,6,8,0,10,13,4,12,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step186391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180632 : Forces 14 118 17 [1,6,8,0,10,13,4,12,9,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step184873
  decide +kernel

theorem step173566 : Forces 14 118 16 [1,6,8,0,10,13,4,12,9,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step180632
  decide +kernel

theorem step160424 : Forces 14 118 15 [1,6,8,0,10,13,4,12,9,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173566
  decide +kernel

theorem step132335 : Forces 14 118 14 [1,6,8,0,10,13,4,12,9,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160424
  decide +kernel

theorem step132336 : Forces 14 118 14 [1,6,8,0,10,0,4,12,9,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step85634 : Forces 14 118 13 [1,6,8,0,10,0,4,12,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step132333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132334⟩, True.intro⟩, step132335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85635 : Forces 14 118 13 [1,6,8,0,10,0,4,0,9,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47137 : Forces 14 118 12 [1,6,8,0,10,0,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step85631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85632⟩, True.intro⟩, step85633⟩, True.intro⟩, step85634⟩, True.intro⟩, True.intro⟩, step85635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47138 : Forces 14 118 12 [1,6,8,0,10,0,4,0,9,0,11,2,3] [] Required := by
  refine priced 25 [(1,p 0x1b35492a4a0e44731478a41852082902),(1,p 0x1b3149264a0e44731458a41842082102),(4,p 0xa52889083873182108),(1,p 0xa52889083863182108),(4,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step25418 : Forces 14 118 11 [1,6,8,0,10,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47134⟩, True.intro⟩, step47135⟩, True.intro⟩, step47136⟩, True.intro⟩, step47137⟩, step47138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25419 : Forces 14 118 11 [1,6,8,0,0,10,4,0,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step25420 : Forces 14 118 11 [1,6,8,0,0,0,4,10,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step47139 : Forces 14 118 12 [1,6,8,0,0,0,4,0,9,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step47140 : Forces 14 118 12 [1,6,8,11,0,0,4,0,9,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step85636 : Forces 14 118 13 [1,6,8,0,11,0,4,0,9,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85637 : Forces 14 118 13 [1,6,8,12,11,0,4,0,9,10,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4c83143988),(715,p 0xd98b513250722398a)] ?_
  decide +kernel

theorem step132337 : Forces 14 118 14 [1,6,8,0,11,12,4,0,9,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132338 : Forces 14 118 14 [1,6,8,13,11,12,4,0,9,10,0,2,3] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step186394 : Forces 14 118 19 [1,6,8,0,11,12,4,13,9,10,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186395 : Forces 14 118 19 [1,6,8,18,11,12,4,13,9,10,0,2,3] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step186396 : Forces 14 118 19 [1,6,8,0,11,12,4,13,9,10,18,2,3] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step184874 : Forces 14 118 18 [1,6,8,0,11,12,4,13,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step186394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180633 : Forces 14 118 17 [1,6,8,0,11,12,4,13,9,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step184874
  decide +kernel

theorem step173567 : Forces 14 118 16 [1,6,8,0,11,12,4,13,9,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step180633
  decide +kernel

theorem step160425 : Forces 14 118 15 [1,6,8,0,11,12,4,13,9,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173567
  decide +kernel

theorem step132339 : Forces 14 118 14 [1,6,8,0,11,12,4,13,9,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160425
  decide +kernel

theorem step132340 : Forces 14 118 14 [1,6,8,0,11,12,4,0,9,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step85638 : Forces 14 118 13 [1,6,8,0,11,12,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step132337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132339⟩, True.intro⟩, True.intro⟩, step132340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132341 : Forces 14 118 14 [1,6,8,0,11,0,4,12,9,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132342 : Forces 14 118 14 [1,6,8,13,11,0,4,12,9,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186397 : Forces 14 118 19 [1,6,8,0,11,13,4,12,9,10,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186398 : Forces 14 118 19 [1,6,8,18,11,13,4,12,9,10,0,2,3] [] Required := by
  refine collision 3 5 5 8 29 ?_
  decide +kernel

theorem step186399 : Forces 14 118 19 [1,6,8,0,11,13,4,12,9,10,18,2,3] [] Required := by
  refine collision 4 7 9 11 28 ?_
  decide +kernel

theorem step184875 : Forces 14 118 18 [1,6,8,0,11,13,4,12,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step186397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180634 : Forces 14 118 17 [1,6,8,0,11,13,4,12,9,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step184875
  decide +kernel

theorem step173568 : Forces 14 118 16 [1,6,8,0,11,13,4,12,9,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step180634
  decide +kernel

theorem step160426 : Forces 14 118 15 [1,6,8,0,11,13,4,12,9,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173568
  decide +kernel

theorem step132343 : Forces 14 118 14 [1,6,8,0,11,13,4,12,9,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160426
  decide +kernel

theorem step132344 : Forces 14 118 14 [1,6,8,0,11,0,4,12,9,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step85639 : Forces 14 118 13 [1,6,8,0,11,0,4,12,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step132341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132342⟩, True.intro⟩, step132343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85640 : Forces 14 118 13 [1,6,8,0,11,0,4,0,9,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47141 : Forces 14 118 12 [1,6,8,0,11,0,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step85636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85637⟩, True.intro⟩, step85638⟩, True.intro⟩, step85639⟩, True.intro⟩, True.intro⟩, step85640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47142 : Forces 14 118 12 [1,6,8,0,0,11,4,0,9,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step47143 : Forces 14 118 12 [1,6,8,0,0,0,4,11,9,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step47144 : Forces 14 118 12 [1,6,8,0,0,0,4,0,9,10,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a278c41852082902),(2,p 0x54941c89e68841842082102),(2,p 0x4c841c79a2108)] ?_
  decide +kernel

theorem step25421 : Forces 14 118 11 [1,6,8,0,0,0,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step47139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47140⟩, step47141⟩, step47142⟩, True.intro⟩, step47143⟩, True.intro⟩, True.intro⟩, step47144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25422 : Forces 14 118 11 [1,6,8,0,0,0,4,0,9,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13370 : Forces 14 118 10 [1,6,8,0,0,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25417⟩, step25418⟩, step25419⟩, True.intro⟩, step25420⟩, True.intro⟩, step25421⟩, step25422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25423 : Forces 14 118 11 [1,6,8,0,0,0,4,0,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step25424 : Forces 14 118 11 [1,6,8,10,0,0,4,0,0,9,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4d11ca40a51852882942),(715,p 0xd98b5154c941c89e2948)] ?_
  decide +kernel

theorem step47145 : Forces 14 118 12 [1,6,8,0,10,0,4,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step47146 : Forces 14 118 12 [1,6,8,11,10,0,4,0,0,9,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step47147 : Forces 14 118 12 [1,6,8,0,10,11,4,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step47148 : Forces 14 118 12 [1,6,8,0,10,0,4,11,0,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step85641 : Forces 14 118 13 [1,6,8,0,10,0,4,0,11,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85642 : Forces 14 118 13 [1,6,8,12,10,0,4,0,11,9,0,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step132345 : Forces 14 118 14 [1,6,8,0,10,12,4,0,11,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132346 : Forces 14 118 14 [1,6,8,13,10,12,4,0,11,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step186400 : Forces 14 118 19 [1,6,8,0,10,12,4,13,11,9,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186401 : Forces 14 118 19 [1,6,8,18,10,12,4,13,11,9,0,2,3] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step186402 : Forces 14 118 19 [1,6,8,0,10,12,4,13,11,9,18,2,3] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step184876 : Forces 14 118 18 [1,6,8,0,10,12,4,13,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step186400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180635 : Forces 14 118 17 [1,6,8,0,10,12,4,13,11,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step184876
  decide +kernel

theorem step173569 : Forces 14 118 16 [1,6,8,0,10,12,4,13,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step180635
  decide +kernel

theorem step160427 : Forces 14 118 15 [1,6,8,0,10,12,4,13,11,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173569
  decide +kernel

theorem step132347 : Forces 14 118 14 [1,6,8,0,10,12,4,13,11,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160427
  decide +kernel

theorem step132348 : Forces 14 118 14 [1,6,8,0,10,12,4,0,11,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step85643 : Forces 14 118 13 [1,6,8,0,10,12,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step132345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132347⟩, True.intro⟩, True.intro⟩, step132348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132349 : Forces 14 118 14 [1,6,8,0,10,0,4,12,11,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132350 : Forces 14 118 14 [1,6,8,13,10,0,4,12,11,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step132351 : Forces 14 118 14 [1,6,8,0,10,13,4,12,11,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step132352 : Forces 14 118 14 [1,6,8,0,10,0,4,12,11,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step85644 : Forces 14 118 13 [1,6,8,0,10,0,4,12,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step132349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132350⟩, True.intro⟩, step132351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85645 : Forces 14 118 13 [1,6,8,0,10,0,4,0,11,9,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47149 : Forces 14 118 12 [1,6,8,0,10,0,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step85641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85642⟩, True.intro⟩, step85643⟩, True.intro⟩, step85644⟩, True.intro⟩, True.intro⟩, step85645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47150 : Forces 14 118 12 [1,6,8,0,10,0,4,0,0,9,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x2a990838f18c5162106)] ?_
  decide +kernel

theorem step25425 : Forces 14 118 11 [1,6,8,0,10,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47146⟩, True.intro⟩, step47147⟩, True.intro⟩, step47148⟩, step47149⟩, True.intro⟩, step47150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25426 : Forces 14 118 11 [1,6,8,0,0,10,4,0,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step25427 : Forces 14 118 11 [1,6,8,0,0,0,4,10,0,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step47151 : Forces 14 118 12 [1,6,8,0,0,0,4,0,10,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step47152 : Forces 14 118 12 [1,6,8,11,0,0,4,0,10,9,0,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step85646 : Forces 14 118 13 [1,6,8,0,11,0,4,0,10,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85647 : Forces 14 118 13 [1,6,8,12,11,0,4,0,10,9,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4c83143988),(715,p 0xd98b513250722398a)] ?_
  decide +kernel

theorem step132353 : Forces 14 118 14 [1,6,8,0,11,12,4,0,10,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132354 : Forces 14 118 14 [1,6,8,13,11,12,4,0,10,9,0,2,3] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step132355 : Forces 14 118 14 [1,6,8,0,11,12,4,13,10,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step132356 : Forces 14 118 14 [1,6,8,0,11,12,4,0,10,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step85648 : Forces 14 118 13 [1,6,8,0,11,12,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step132353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132355⟩, True.intro⟩, True.intro⟩, step132356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132357 : Forces 14 118 14 [1,6,8,0,11,0,4,12,10,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132358 : Forces 14 118 14 [1,6,8,13,11,0,4,12,10,9,0,2,3] [] Required := by
  refine priced 10000 [(376,p 0xd9ab50d5a45ad04c83143988),(422,p 0x6cd5a862d24c83143988),(94,p 0x6cd5a85ad24473143188),(235,p 0x1b316a22398a),(141,p 0x1b2d6a22398a),(47,p 0x356b1e318a),(93,p 0xd5ac398c),(47,p 0xb5ac318c)] ?_
  decide +kernel

theorem step186403 : Forces 14 118 19 [1,6,8,0,11,13,4,12,10,9,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186404 : Forces 14 118 19 [1,6,8,18,11,13,4,12,10,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step186405 : Forces 14 118 19 [1,6,8,0,11,13,4,12,10,9,18,2,3] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step184877 : Forces 14 118 18 [1,6,8,0,11,13,4,12,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step186403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180636 : Forces 14 118 17 [1,6,8,0,11,13,4,12,10,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step184877
  decide +kernel

theorem step173570 : Forces 14 118 16 [1,6,8,0,11,13,4,12,10,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step180636
  decide +kernel

theorem step160428 : Forces 14 118 15 [1,6,8,0,11,13,4,12,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173570
  decide +kernel

theorem step132359 : Forces 14 118 14 [1,6,8,0,11,13,4,12,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160428
  decide +kernel

theorem step132360 : Forces 14 118 14 [1,6,8,0,11,0,4,12,10,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step85649 : Forces 14 118 13 [1,6,8,0,11,0,4,12,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step132357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132358⟩, True.intro⟩, step132359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85650 : Forces 14 118 13 [1,6,8,0,11,0,4,0,10,9,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47153 : Forces 14 118 12 [1,6,8,0,11,0,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step85646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85647⟩, True.intro⟩, step85648⟩, True.intro⟩, step85649⟩, True.intro⟩, True.intro⟩, step85650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47154 : Forces 14 118 12 [1,6,8,0,0,11,4,0,10,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step47155 : Forces 14 118 12 [1,6,8,0,0,0,4,11,10,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step47156 : Forces 14 118 12 [1,6,8,0,0,0,4,0,10,9,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a278c41852082902),(2,p 0x54941c89e68841842082102),(2,p 0x4c841c79a2108)] ?_
  decide +kernel

theorem step25428 : Forces 14 118 11 [1,6,8,0,0,0,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step47151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47152⟩, step47153⟩, step47154⟩, True.intro⟩, step47155⟩, True.intro⟩, True.intro⟩, step47156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25429 : Forces 14 118 11 [1,6,8,0,0,0,4,0,0,9,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13371 : Forces 14 118 10 [1,6,8,0,0,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25424⟩, step25425⟩, step25426⟩, True.intro⟩, step25427⟩, step25428⟩, True.intro⟩, step25429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13372 : Forces 14 118 10 [1,6,8,0,0,0,4,0,0,0,9,2,3] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step6344 : Forces 14 118 9 [1,6,8,0,0,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13366⟩, step13367⟩, step13368⟩, True.intro⟩, step13369⟩, step13370⟩, step13371⟩, step13372⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
