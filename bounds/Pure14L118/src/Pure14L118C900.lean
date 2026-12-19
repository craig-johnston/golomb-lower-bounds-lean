import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11421 : Forces 14 118 9 [1,0,6,0,7,0,0,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39917 : Forces 14 118 11 [1,8,6,0,7,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step39918 : Forces 14 118 11 [1,8,6,10,7,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step76461 : Forces 14 118 12 [1,8,6,0,7,10,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step76462 : Forces 14 118 12 [1,8,6,11,7,10,0,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step76463 : Forces 14 118 12 [1,8,6,0,7,10,11,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step76464 : Forces 14 118 12 [1,8,6,0,7,10,0,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step124394 : Forces 14 118 13 [1,8,6,0,7,10,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124395 : Forces 14 118 13 [1,8,6,12,7,10,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step156512 : Forces 14 118 14 [1,8,6,0,7,10,12,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156513 : Forces 14 118 14 [1,8,6,13,7,10,12,4,0,11,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step156514 : Forces 14 118 14 [1,8,6,0,7,10,12,4,13,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step156515 : Forces 14 118 14 [1,8,6,0,7,10,12,4,0,11,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step124396 : Forces 14 118 13 [1,8,6,0,7,10,12,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step156512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156514⟩, True.intro⟩, step156515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156516 : Forces 14 118 14 [1,8,6,0,7,10,0,4,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step156517 : Forces 14 118 14 [1,8,6,13,7,10,0,4,12,11,0,3,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step156518 : Forces 14 118 14 [1,8,6,0,7,10,13,4,12,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156519 : Forces 14 118 14 [1,8,6,0,7,10,0,4,12,11,13,3,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step124397 : Forces 14 118 13 [1,8,6,0,7,10,0,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step156516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156517⟩, True.intro⟩, True.intro⟩, step156518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124398 : Forces 14 118 13 [1,8,6,0,7,10,0,4,0,11,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step76465 : Forces 14 118 12 [1,8,6,0,7,10,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124395⟩, True.intro⟩, True.intro⟩, step124396⟩, True.intro⟩, step124397⟩, True.intro⟩, step124398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76466 : Forces 14 118 12 [1,8,6,0,7,10,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39919 : Forces 14 118 11 [1,8,6,0,7,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76462⟩, True.intro⟩, True.intro⟩, step76463⟩, True.intro⟩, step76464⟩, step76465⟩, step76466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39920 : Forces 14 118 11 [1,8,6,0,7,0,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step39921 : Forces 14 118 11 [1,8,6,0,7,0,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step76467 : Forces 14 118 12 [1,8,6,0,7,0,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76468 : Forces 14 118 12 [1,8,6,11,7,0,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step124399 : Forces 14 118 13 [1,8,6,0,7,11,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124400 : Forces 14 118 13 [1,8,6,12,7,11,0,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step156520 : Forces 14 118 14 [1,8,6,0,7,11,12,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156521 : Forces 14 118 14 [1,8,6,13,7,11,12,4,0,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step156522 : Forces 14 118 14 [1,8,6,0,7,11,12,4,13,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156523 : Forces 14 118 14 [1,8,6,0,7,11,12,4,0,10,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step124401 : Forces 14 118 13 [1,8,6,0,7,11,12,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step156520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156522⟩, True.intro⟩, step156523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156524 : Forces 14 118 14 [1,8,6,0,7,11,0,4,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step156525 : Forces 14 118 14 [1,8,6,13,7,11,0,4,12,10,0,3,2] [] Required := by
  refine collision 2 5 7 10 26 ?_
  decide +kernel

theorem step186825 : Forces 14 118 20 [1,8,6,0,7,11,13,4,12,10,0,3,2] [19] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186826 : Forces 14 118 20 [1,8,6,19,7,11,13,4,12,10,0,3,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step186827 : Forces 14 118 20 [1,8,6,0,7,11,13,4,12,10,19,3,2] [] Required := by
  refine collision 5 7 10 13 24 ?_
  decide +kernel

theorem step186734 : Forces 14 118 19 [1,8,6,0,7,11,13,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step186825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186214 : Forces 14 118 18 [1,8,6,0,7,11,13,4,12,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step186734
  decide +kernel

theorem step184363 : Forces 14 118 17 [1,8,6,0,7,11,13,4,12,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step186214
  decide +kernel

theorem step179890 : Forces 14 118 16 [1,8,6,0,7,11,13,4,12,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step184363
  decide +kernel

theorem step171764 : Forces 14 118 15 [1,8,6,0,7,11,13,4,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179890
  decide +kernel

theorem step156526 : Forces 14 118 14 [1,8,6,0,7,11,13,4,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171764
  decide +kernel

theorem step156527 : Forces 14 118 14 [1,8,6,0,7,11,0,4,12,10,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step124402 : Forces 14 118 13 [1,8,6,0,7,11,0,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step156524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156525⟩, True.intro⟩, True.intro⟩, step156526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124403 : Forces 14 118 13 [1,8,6,0,7,11,0,4,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step76469 : Forces 14 118 12 [1,8,6,0,7,11,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step124399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124400⟩, True.intro⟩, True.intro⟩, step124401⟩, True.intro⟩, step124402⟩, True.intro⟩, step124403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76470 : Forces 14 118 12 [1,8,6,0,7,0,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step76471 : Forces 14 118 12 [1,8,6,0,7,0,0,4,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step76472 : Forces 14 118 12 [1,8,6,0,7,0,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39922 : Forces 14 118 11 [1,8,6,0,7,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76468⟩, True.intro⟩, step76469⟩, step76470⟩, True.intro⟩, step76471⟩, True.intro⟩, step76472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39923 : Forces 14 118 11 [1,8,6,0,7,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21366 : Forces 14 118 10 [1,8,6,0,7,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39918⟩, True.intro⟩, step39919⟩, step39920⟩, True.intro⟩, step39921⟩, step39922⟩, step39923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11422 : Forces 14 118 9 [1,8,6,0,7,0,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21366
  decide +kernel

theorem step11423 : Forces 14 118 9 [1,0,6,8,7,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21367 : Forces 14 118 10 [1,0,6,0,7,8,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21368 : Forces 14 118 10 [1,9,6,0,7,8,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step21369 : Forces 14 118 10 [1,0,6,9,7,8,0,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step21370 : Forces 14 118 10 [1,0,6,0,7,8,9,4,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step21371 : Forces 14 118 10 [1,0,6,0,7,8,0,4,9,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step39924 : Forces 14 118 11 [1,0,6,0,7,8,0,4,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step124404 : Forces 14 118 13 [1,10,6,0,7,8,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124405 : Forces 14 118 13 [1,10,6,12,7,8,0,4,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step124406 : Forces 14 118 13 [1,10,6,0,7,8,12,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124407 : Forces 14 118 13 [1,10,6,0,7,8,0,4,12,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124408 : Forces 14 118 13 [1,10,6,0,7,8,0,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76473 : Forces 14 118 12 [1,10,6,0,7,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124405⟩, True.intro⟩, True.intro⟩, step124406⟩, True.intro⟩, step124407⟩, True.intro⟩, step124408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39925 : Forces 14 118 11 [1,10,6,0,7,8,0,4,0,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step76473
  decide +kernel

theorem step39926 : Forces 14 118 11 [1,0,6,10,7,8,0,4,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39927 : Forces 14 118 11 [1,0,6,0,7,8,10,4,0,9,0,3,2] [] Required := by
  refine priced 10006 [(233,p 0x366ad46cd4a06a4e292614929120831a3082),(77,p 0x1b356a2a5250292712930d1083122082),(930,p 0xd9ab515292812938d1083122082),(78,p 0xd9ab515292812938b10830e1882)] ?_
  decide +kernel

theorem step39928 : Forces 14 118 11 [1,0,6,0,7,8,0,4,10,9,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x366ad435691ab41728e61472911c831a3082),(1,p 0x366ad435691ab41524e610728d1883162882)] ?_
  decide +kernel

theorem step39929 : Forces 14 118 11 [1,0,6,0,7,8,0,4,0,9,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step21372 : Forces 14 118 10 [1,0,6,0,7,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39925⟩, True.intro⟩, step39926⟩, True.intro⟩, True.intro⟩, step39927⟩, True.intro⟩, step39928⟩, True.intro⟩, step39929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21373 : Forces 14 118 10 [1,0,6,0,7,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 10003 [(270,p 0x36d9a941524e61272911c831a3082),(271,p 0x36d98941324e610728d1883162882),(135,p 0x36a94941320e610728d1483122082),(405,p 0x36a92941120e60e728b14830e1882),(676,p 0x154c94a041ce10840e1882)] ?_
  decide +kernel

theorem step11424 : Forces 14 118 9 [1,0,6,0,7,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21368⟩, True.intro⟩, step21369⟩, True.intro⟩, True.intro⟩, step21370⟩, True.intro⟩, step21371⟩, step21372⟩, step21373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21374 : Forces 14 118 10 [1,0,6,0,7,0,8,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21375 : Forces 14 118 10 [1,9,6,0,7,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x6db54a4a0524e44831458a41842082102),(666,p 0x6db54a4a04a4e44831458a41842082102),(667,p 0x1b555252812938f18c5162106)] ?_
  decide +kernel

theorem step21376 : Forces 14 118 10 [1,0,6,9,7,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21377 : Forces 14 118 10 [1,0,6,0,7,9,8,4,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step21378 : Forces 14 118 10 [1,0,6,0,7,0,8,4,9,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21379 : Forces 14 118 10 [1,0,6,0,7,0,8,4,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step21380 : Forces 14 118 10 [1,0,6,0,7,0,8,4,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step11425 : Forces 14 118 9 [1,0,6,0,7,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21375⟩, True.intro⟩, step21376⟩, True.intro⟩, step21377⟩, True.intro⟩, True.intro⟩, step21378⟩, step21379⟩, step21380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11426 : Forces 14 118 9 [1,0,6,0,7,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(203,p 0xdb66a9235482aa9262911c831a3082),(67,p 0xdb66a9235482a992629118831a3082),(406,p 0xdb66a9231482a992628d1883162882),(540,p 0x6d529492668c628b10830e1882),(338,p 0x64a52889a318a10840e1882)] ?_
  decide +kernel

theorem step21381 : Forces 14 118 10 [1,0,6,0,7,0,0,4,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76474 : Forces 14 118 12 [1,9,6,0,7,0,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76475 : Forces 14 118 12 [1,9,6,11,7,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step124409 : Forces 14 118 13 [1,9,6,0,7,11,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124410 : Forces 14 118 13 [1,9,6,12,7,11,0,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step124411 : Forces 14 118 13 [1,9,6,0,7,11,12,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step124412 : Forces 14 118 13 [1,9,6,0,7,11,0,4,12,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step124413 : Forces 14 118 13 [1,9,6,0,7,11,0,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76476 : Forces 14 118 12 [1,9,6,0,7,11,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124410⟩, True.intro⟩, True.intro⟩, step124411⟩, True.intro⟩, step124412⟩, True.intro⟩, step124413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76477 : Forces 14 118 12 [1,9,6,0,7,0,11,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76478 : Forces 14 118 12 [1,9,6,0,7,0,0,4,11,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step76479 : Forces 14 118 12 [1,9,6,0,7,0,0,4,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39930 : Forces 14 118 11 [1,9,6,0,7,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76475⟩, True.intro⟩, step76476⟩, step76477⟩, True.intro⟩, step76478⟩, True.intro⟩, step76479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21382 : Forces 14 118 10 [1,9,6,0,7,0,0,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39930
  decide +kernel

theorem step21383 : Forces 14 118 10 [1,0,6,9,7,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21384 : Forces 14 118 10 [1,0,6,0,7,9,0,4,0,8,0,3,2] [] Required := by
  refine priced 1000003 [(26515,p 0x6cd5a8d9a941528e612729118831a3082),(18940,p 0x6cd5a8d9a941524e610728d1883162882),(53030,p 0x6cd5a8a94941320e610728d1483122082),(22727,p 0x6cd5a8a94941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step21385 : Forces 14 118 10 [1,0,6,0,7,0,9,4,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step21386 : Forces 14 118 10 [1,0,6,0,7,0,0,4,9,8,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step21387 : Forces 14 118 10 [1,0,6,0,7,0,0,4,0,8,9,3,2] [] Required := by
  refine priced 9999 [(784,p 0x1b2d282a990628f1883162882),(196,p 0x1325282278c628b14830e1882),(393,p 0x4c94a089e318a10840e1882),(196,p 0x94a489a318a10840e1882)] ?_
  decide +kernel

theorem step11427 : Forces 14 118 9 [1,0,6,0,7,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step21381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21382⟩, True.intro⟩, step21383⟩, True.intro⟩, step21384⟩, step21385⟩, True.intro⟩, step21386⟩, True.intro⟩, step21387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11428 : Forces 14 118 9 [1,0,6,0,7,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 10001 [(458,p 0x6db35282a992628f1883162882),(35,p 0x6db2d2826890628d1483162882),(246,p 0x6d525282278e628b14830e1882),(1198,p 0x5d325282278c628b10830e1882),(70,p 0x154c94a089a318a10840e1882)] ?_
  decide +kernel

theorem step4832 : Forces 14 118 8 [1,0,6,0,7,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11422⟩, True.intro⟩, step11423⟩, True.intro⟩, step11424⟩, step11425⟩, True.intro⟩, step11426⟩, step11427⟩, step11428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11429 : Forces 14 118 9 [1,0,6,0,0,7,0,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39931 : Forces 14 118 11 [1,8,6,0,0,7,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step39932 : Forces 14 118 11 [1,8,6,10,0,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b65529282641cc3462902946)] ?_
  decide +kernel

theorem step76480 : Forces 14 118 12 [1,8,6,0,10,7,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step76481 : Forces 14 118 12 [1,8,6,11,10,7,0,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step76482 : Forces 14 118 12 [1,8,6,0,10,7,11,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step76483 : Forces 14 118 12 [1,8,6,0,10,7,0,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step124414 : Forces 14 118 13 [1,8,6,0,10,7,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124415 : Forces 14 118 13 [1,8,6,12,10,7,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step124416 : Forces 14 118 13 [1,8,6,0,10,7,12,4,0,11,0,3,2] [] Required := by
  refine priced 16 [(2,p 0xd9ab515292812938949868a41842082102),(1,p 0x6ad64c94a02108),(1,p 0x5ad64c94a02108)] ?_
  decide +kernel

theorem step124417 : Forces 14 118 13 [1,8,6,0,10,7,0,4,12,11,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step124418 : Forces 14 118 13 [1,8,6,0,10,7,0,4,0,11,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step76484 : Forces 14 118 12 [1,8,6,0,10,7,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124415⟩, True.intro⟩, True.intro⟩, step124416⟩, True.intro⟩, step124417⟩, True.intro⟩, step124418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76485 : Forces 14 118 12 [1,8,6,0,10,7,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39933 : Forces 14 118 11 [1,8,6,0,10,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76481⟩, True.intro⟩, True.intro⟩, step76482⟩, True.intro⟩, step76483⟩, step76484⟩, step76485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39934 : Forces 14 118 11 [1,8,6,0,0,7,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step39935 : Forces 14 118 11 [1,8,6,0,0,7,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step76486 : Forces 14 118 12 [1,8,6,0,0,7,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step76487 : Forces 14 118 12 [1,8,6,11,0,7,0,4,0,10,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x366ad46cd4a0a94731320a40c51862883142),(2,p 0xd9ab51529282641cc3c62902946),(2,p 0xd9ab51529282641cc3462902946),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step124419 : Forces 14 118 13 [1,8,6,0,11,7,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124420 : Forces 14 118 13 [1,8,6,12,11,7,0,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step124421 : Forces 14 118 13 [1,8,6,0,11,7,12,4,0,10,0,3,2] [] Required := by
  refine priced 16 [(2,p 0xd9ab515292812938949868a41842082102),(1,p 0x6ad64c94a02108),(1,p 0x5ad64c94a02108)] ?_
  decide +kernel

theorem step124422 : Forces 14 118 13 [1,8,6,0,11,7,0,4,12,10,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step124423 : Forces 14 118 13 [1,8,6,0,11,7,0,4,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step76488 : Forces 14 118 12 [1,8,6,0,11,7,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step124419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124420⟩, True.intro⟩, True.intro⟩, step124421⟩, True.intro⟩, step124422⟩, True.intro⟩, step124423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76489 : Forces 14 118 12 [1,8,6,0,0,7,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step76490 : Forces 14 118 12 [1,8,6,0,0,7,0,4,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step76491 : Forces 14 118 12 [1,8,6,0,0,7,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39936 : Forces 14 118 11 [1,8,6,0,0,7,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76487⟩, step76488⟩, True.intro⟩, step76489⟩, True.intro⟩, step76490⟩, True.intro⟩, step76491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39937 : Forces 14 118 11 [1,8,6,0,0,7,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21388 : Forces 14 118 10 [1,8,6,0,0,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39932⟩, step39933⟩, True.intro⟩, step39934⟩, True.intro⟩, step39935⟩, step39936⟩, step39937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11430 : Forces 14 118 9 [1,8,6,0,0,7,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21388
  decide +kernel

theorem step11431 : Forces 14 118 9 [1,0,6,8,0,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(287,p 0xdb6d9a941528e62641481ca31a3082),(230,p 0xdb6a94941320e61e314814a3122082),(460,p 0xdb6a94941320e61a314814a3122082),(230,p 0x6db54a4a0990730d18a4122082),(115,p 0x6d55494a0890730d14a4122082),(230,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step21389 : Forces 14 118 10 [1,0,6,0,8,7,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21390 : Forces 14 118 10 [1,9,6,0,8,7,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step21391 : Forces 14 118 10 [1,0,6,9,8,7,0,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step21392 : Forces 14 118 10 [1,0,6,0,8,7,9,4,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step21393 : Forces 14 118 10 [1,0,6,0,8,7,0,4,9,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step21394 : Forces 14 118 10 [1,0,6,0,8,7,0,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21395 : Forces 14 118 10 [1,0,6,0,8,7,0,4,0,0,9,3,2] [] Required := by
  refine priced 10003 [(270,p 0x36d9a941524e61272911c831a3082),(271,p 0x36d98941324e610728d1883162882),(135,p 0x36a94941320e610728d1483122082),(405,p 0x36a92941120e60e728b14830e1882),(676,p 0x154c94a041ce10840e1882)] ?_
  decide +kernel

theorem step11432 : Forces 14 118 9 [1,0,6,0,8,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21390⟩, True.intro⟩, step21391⟩, True.intro⟩, True.intro⟩, step21392⟩, True.intro⟩, step21393⟩, step21394⟩, step21395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11433 : Forces 14 118 9 [1,0,6,0,0,7,8,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1071,p 0xdb6a94940a49c4a4c44d1483122082),(358,p 0x6db54a4a04a4e3cd1083122082),(357,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step11434 : Forces 14 118 9 [1,0,6,0,0,7,0,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(238,p 0xdb66a9235482a51cc4d118831a3082),(238,p 0xdb66a9235482a51cc4cf18831a3082),(238,p 0xdb6529229482641cc34d1483122082),(953,p 0x6d529492239cc34910830e1882)] ?_
  decide +kernel

theorem step21396 : Forces 14 118 10 [1,0,6,0,0,7,0,4,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76492 : Forces 14 118 12 [1,9,6,0,0,7,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step76493 : Forces 14 118 12 [1,9,6,11,0,7,0,4,0,8,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x366ad46cd4a0a94731320a40c51862883142),(2,p 0xd9ab51529282641cc3c62902946),(2,p 0xd9ab51529282641cc3462902946),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step124424 : Forces 14 118 13 [1,9,6,0,11,7,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124425 : Forces 14 118 13 [1,9,6,12,11,7,0,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step124426 : Forces 14 118 13 [1,9,6,0,11,7,12,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step124427 : Forces 14 118 13 [1,9,6,0,11,7,0,4,12,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step124428 : Forces 14 118 13 [1,9,6,0,11,7,0,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76494 : Forces 14 118 12 [1,9,6,0,11,7,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124425⟩, True.intro⟩, True.intro⟩, step124426⟩, True.intro⟩, step124427⟩, True.intro⟩, step124428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76495 : Forces 14 118 12 [1,9,6,0,0,7,11,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76496 : Forces 14 118 12 [1,9,6,0,0,7,0,4,11,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step76497 : Forces 14 118 12 [1,9,6,0,0,7,0,4,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39938 : Forces 14 118 11 [1,9,6,0,0,7,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76493⟩, step76494⟩, True.intro⟩, step76495⟩, True.intro⟩, step76496⟩, True.intro⟩, step76497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21397 : Forces 14 118 10 [1,9,6,0,0,7,0,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39938
  decide +kernel

theorem step21398 : Forces 14 118 10 [1,0,6,9,0,7,0,4,0,8,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414818a31a3082),(833,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step21399 : Forces 14 118 10 [1,0,6,0,9,7,0,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21400 : Forces 14 118 10 [1,0,6,0,0,7,9,4,0,8,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21401 : Forces 14 118 10 [1,0,6,0,0,7,0,4,9,8,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step21402 : Forces 14 118 10 [1,0,6,0,0,7,0,4,0,8,9,3,2] [] Required := by
  refine priced 10001 [(455,p 0x1b2d282a49cc44f1883162882),(272,p 0x1929282641cc3cd1883122082),(91,p 0x1529282641cc3cd1083122082),(273,p 0x1529282241cc3cd1083122082),(636,p 0x4c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step11435 : Forces 14 118 9 [1,0,6,0,0,7,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step21396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21397⟩, True.intro⟩, step21398⟩, step21399⟩, True.intro⟩, step21400⟩, True.intro⟩, step21401⟩, True.intro⟩, step21402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11436 : Forces 14 118 9 [1,0,6,0,0,7,0,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(244,p 0x6db35282649cc44f18831a3082),(122,p 0x6db2d282649cc44d1883122082),(488,p 0x6d929282649cc44d1883122082),(975,p 0x5d325282239cc34910830e1882)] ?_
  decide +kernel

theorem step4833 : Forces 14 118 8 [1,0,6,0,0,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11430⟩, True.intro⟩, step11431⟩, step11432⟩, True.intro⟩, step11433⟩, True.intro⟩, step11434⟩, step11435⟩, step11436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4834 : Forces 14 118 8 [1,0,6,0,0,0,7,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(102,p 0x1b6db31281493934cf1883162882),(102,p 0x1b6d7292814939344d1483162882),(204,p 0x1b6d7292814939344b1483122082),(816,p 0x1b6d5292812939144b1483122082),(103,p 0x1b6d529281293913cb1483122082),(408,p 0x1b555252812938f34b10830e1882)] ?_
  decide +kernel

theorem step4835 : Forces 14 118 8 [1,0,6,0,0,0,0,4,7,0,0,3,2] [] Required := by
  refine priced 10000 [(244,p 0x1b6cd5246a905554cf18831a3082),(81,p 0x1b6cd5246a905534cf18831a3082),(244,p 0x1b6cd5246a905534cd1883162882),(285,p 0x1b54a52452904d134b1083122082),(40,p 0x1b54a52452904d134b10830e1882),(326,p 0x1b54a52452904cf34b10830e1882),(406,p 0x36529444d34910830e1882)] ?_
  decide +kernel

end Pure14L118
