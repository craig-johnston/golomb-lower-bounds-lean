import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7514 : Forces 14 118 9 [1,3,0,0,6,0,0,5,0,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a990628f34518828c2),(2,p 0x366b166d529282688e628d24418820c2),(2,p 0x366b1655325282278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7515 : Forces 14 118 9 [1,3,8,0,6,0,0,5,0,0,7,0,2] [] Required := by
  refine priced 10002 [(161,p 0x1b358b36d9a94174c931478c41862083102),(160,p 0x1b358b36d9694154c831468a41852082902),(663,p 0x1b358b36b94941344831468a41852082902),(281,p 0x1b358b2ea9294113c63142108),(141,p 0x1b358b2a99294113c63142108),(80,p 0x1b358b2a99294113463142108),(281,p 0xd9ac5954c94a089a318a)] ?_
  decide +kernel

theorem step7516 : Forces 14 118 9 [1,3,0,8,6,0,0,5,0,0,7,0,2] [] Required := by
  refine priced 9999 [(690,p 0x1b358b36d9694154c8314398834518828c2),(344,p 0x1b358b36b94941344831439882c518828c2),(345,p 0x6b1825291e318c)] ?_
  decide +kernel

theorem step15520 : Forces 14 118 10 [1,3,0,0,6,8,0,5,0,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e610728f34518828c2),(2,p 0x1b358b36a94941320e60e728d24418820c2),(2,p 0xd9ac5954c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15521 : Forces 14 118 10 [1,3,9,0,6,8,0,5,0,0,7,0,2] [] Required := by
  refine priced 10001 [(49,p 0xd9ac59b6cd4a0b94730939488c41862083102),(194,p 0xd9ac59b6cd4a0a92730939468c41862083102),(679,p 0xd9ac59b5cb4a0990730839468a41852082902),(437,p 0x6cd62cba64a504473982108),(437,p 0x6cd62caa64a504473982108)] ?_
  decide +kernel

theorem step15522 : Forces 14 118 10 [1,3,0,9,6,8,0,5,0,0,7,0,2] [] Required := by
  refine priced 23 [(1,p 0xd9ac59b6cb4a0a92730939441c83c618830c2),(1,p 0xd9ac59b6cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step15523 : Forces 14 118 10 [1,3,0,0,6,8,9,5,0,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step15524 : Forces 14 118 10 [1,3,0,0,6,8,0,5,9,0,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step15525 : Forces 14 118 10 [1,3,0,0,6,8,0,5,0,9,7,0,2] [] Required := by
  refine priced 10000 [(192,p 0xd9ac58d628d9a941728e612729134618830c2),(577,p 0xd9ac58d628c96941320e610728d2c518828c2),(193,p 0xd9ac58d628b94941320e610728d2c418820c2),(384,p 0xd9ac58d628a92941120e60e728b1c318818c2)] ?_
  decide +kernel

theorem step29115 : Forces 14 118 11 [1,3,0,0,6,8,0,5,0,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step29116 : Forces 14 118 11 [1,3,10,0,6,8,0,5,0,0,7,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step29117 : Forces 14 118 11 [1,3,0,10,6,8,0,5,0,0,7,9,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step29118 : Forces 14 118 11 [1,3,0,0,6,8,10,5,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step29119 : Forces 14 118 11 [1,3,0,0,6,8,0,5,10,0,7,9,2] [] Required := by
  refine priced 25 [(1,p 0x1b35491aa41524e612728f34618830c2),(1,p 0x1b354916a41524e612728f34518828c2),(1,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step93419 : Forces 14 118 13 [1,3,0,0,6,8,0,5,0,10,7,9,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93420 : Forces 14 118 13 [1,3,12,0,6,8,0,5,0,10,7,9,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step93421 : Forces 14 118 13 [1,3,0,12,6,8,0,5,0,10,7,9,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step93422 : Forces 14 118 13 [1,3,0,0,6,8,12,5,0,10,7,9,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step93423 : Forces 14 118 13 [1,3,0,0,6,8,0,5,12,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step53797 : Forces 14 118 12 [1,3,0,0,6,8,0,5,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step93419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93420⟩, step93421⟩, True.intro⟩, True.intro⟩, step93422⟩, True.intro⟩, step93423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29120 : Forces 14 118 11 [1,3,0,0,6,8,0,5,0,10,7,9,2] [] Required := by
  refine advance 11 13 ?_ step53797
  decide +kernel

theorem step15526 : Forces 14 118 10 [1,3,0,0,6,8,0,5,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step29115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29116⟩, step29117⟩, True.intro⟩, True.intro⟩, step29118⟩, True.intro⟩, step29119⟩, step29120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7517 : Forces 14 118 9 [1,3,0,0,6,8,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step15520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15521⟩, step15522⟩, True.intro⟩, True.intro⟩, step15523⟩, True.intro⟩, step15524⟩, step15525⟩, True.intro⟩, step15526⟩, True.intro⟩
  decide +kernel

theorem step15527 : Forces 14 118 10 [1,3,0,0,6,0,8,5,0,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c990628f34518828c2),(2,p 0x1b358b36a94940949c88e628d24418820c2),(2,p 0xd9ac5954c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15528 : Forces 14 118 10 [1,3,9,0,6,0,8,5,0,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step15529 : Forces 14 118 10 [1,3,0,9,6,0,8,5,0,0,7,0,2] [] Required := by
  refine priced 9 [(1,p 0xd9ac59b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step15530 : Forces 14 118 10 [1,3,0,0,6,9,8,5,0,0,7,0,2] [] Required := by
  refine priced 10004 [(365,p 0xd9ac59b6cd4a05a4e292612929134618830c2),(156,p 0xd9ac59b5ca4a04a4e252612929134618830c2),(208,p 0x366b166d5252812938d1c318818c2),(1042,p 0x1b358b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step15531 : Forces 14 118 10 [1,3,0,0,6,0,8,5,9,0,7,0,2] [] Required := by
  refine priced 10000 [(845,p 0xd9ac59b354916a40a51c992628f2c518828c2),(282,p 0xd9ac58a52878c628b24318818c2),(141,p 0xd9ac58a52878c628b1c318818c2),(140,p 0x366b16294a0c630b1c318818c2),(141,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step15532 : Forces 14 118 10 [1,3,0,0,6,0,8,5,0,9,7,0,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ac58d628d96940a49c990628f2c518828c2),(371,p 0xd9ac58d628c96940a49c890628f2c518828c2),(370,p 0xd9ac58d628b96940a49c890628d2c518828c2),(555,p 0x6cd62c6b145494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step29121 : Forces 14 118 11 [1,3,0,0,6,0,8,5,0,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step29122 : Forces 14 118 11 [1,3,10,0,6,0,8,5,0,0,7,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step29123 : Forces 14 118 11 [1,3,0,10,6,0,8,5,0,0,7,9,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step29124 : Forces 14 118 11 [1,3,0,0,6,10,8,5,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step29125 : Forces 14 118 11 [1,3,0,0,6,0,8,5,10,0,7,9,2] [] Required := by
  refine priced 10004 [(667,p 0x1b354918a40b51c992628f2c518828c2),(1000,p 0xa52878c628b1c318818c2),(333,p 0x294a0c630b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step29126 : Forces 14 118 11 [1,3,0,0,6,0,8,5,0,10,7,9,2] [] Required := by
  refine priced 10001 [(238,p 0xd96940a49c990628f2c518828c2),(476,p 0xb96940a49c890628d2c518828c2),(476,p 0xb94940949c890628d24418820c2),(239,p 0x5494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step15533 : Forces 14 118 10 [1,3,0,0,6,0,8,5,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step29121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29122⟩, step29123⟩, True.intro⟩, step29124⟩, True.intro⟩, True.intro⟩, step29125⟩, step29126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7518 : Forces 14 118 9 [1,3,0,0,6,0,8,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step15527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15528⟩, step15529⟩, True.intro⟩, step15530⟩, True.intro⟩, True.intro⟩, step15531⟩, step15532⟩, True.intro⟩, step15533⟩, True.intro⟩
  decide +kernel

theorem step7519 : Forces 14 118 9 [1,3,0,0,6,0,0,5,8,0,7,0,2] [] Required := by
  refine priced 10001 [(370,p 0x1b358b366a9235482e992628f34618830c2),(371,p 0x1b358b366a922d482a992628f2c518828c2),(740,p 0x366b16294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step7520 : Forces 14 118 9 [1,3,0,0,6,0,0,5,0,8,7,0,2] [] Required := by
  refine priced 10001 [(150,p 0x1b358b1ac51b35282ea92629134618830c2),(226,p 0x1b358b1ac51b2d282a890628d2c518828c2),(677,p 0x1b358b1ac517292826890628d2c418820c2),(75,p 0x1b358b1ac517292822890628d2c418820c2),(301,p 0x1b358b1ac51525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step15534 : Forces 14 118 10 [1,3,0,0,6,0,0,5,0,0,7,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step15535 : Forces 14 118 10 [1,3,9,0,6,0,0,5,0,0,7,8,2] [] Required := by
  refine priced 10 [(1,p 0x36c96941344831468a41852082902),(1,p 0x2a99294113c63142108)] ?_
  decide +kernel

theorem step15536 : Forces 14 118 10 [1,3,0,9,6,0,0,5,0,0,7,8,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step15537 : Forces 14 118 10 [1,3,0,0,6,9,0,5,0,0,7,8,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step53798 : Forces 14 118 12 [1,3,0,0,6,0,9,5,0,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53799 : Forces 14 118 12 [1,3,11,0,6,0,9,5,0,0,7,8,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step53800 : Forces 14 118 12 [1,3,0,11,6,0,9,5,0,0,7,8,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step53801 : Forces 14 118 12 [1,3,0,0,6,11,9,5,0,0,7,8,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step53802 : Forces 14 118 12 [1,3,0,0,6,0,9,5,11,0,7,8,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa40b51c992629134518828c2),(2,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step93424 : Forces 14 118 13 [1,3,0,0,6,0,9,5,0,11,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step93425 : Forces 14 118 13 [1,3,12,0,6,0,9,5,0,11,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step93426 : Forces 14 118 13 [1,3,0,12,6,0,9,5,0,11,7,8,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step93427 : Forces 14 118 13 [1,3,0,0,6,12,9,5,0,11,7,8,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step93428 : Forces 14 118 13 [1,3,0,0,6,0,9,5,12,11,7,8,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step53803 : Forces 14 118 12 [1,3,0,0,6,0,9,5,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step93424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93425⟩, step93426⟩, True.intro⟩, step93427⟩, True.intro⟩, True.intro⟩, step93428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29127 : Forces 14 118 11 [1,3,0,0,6,0,9,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step53798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53799⟩, step53800⟩, True.intro⟩, step53801⟩, True.intro⟩, True.intro⟩, step53802⟩, step53803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15538 : Forces 14 118 10 [1,3,0,0,6,0,9,5,0,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step29127
  decide +kernel

theorem step15539 : Forces 14 118 10 [1,3,0,0,6,0,0,5,9,0,7,8,2] [] Required := by
  refine priced 10002 [(417,p 0x366a9235482e992629134618830c2),(208,p 0x366a9235482e992628f2c518828c2),(104,p 0x1729492268c628b1c318818c2),(938,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step53804 : Forces 14 118 12 [1,3,0,0,6,0,0,5,0,9,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step53805 : Forces 14 118 12 [1,3,11,0,6,0,0,5,0,9,7,8,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step53806 : Forces 14 118 12 [1,3,0,11,6,0,0,5,0,9,7,8,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step53807 : Forces 14 118 12 [1,3,0,0,6,11,0,5,0,9,7,8,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step53808 : Forces 14 118 12 [1,3,0,0,6,0,11,5,0,9,7,8,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step53809 : Forces 14 118 12 [1,3,0,0,6,0,0,5,11,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step29128 : Forces 14 118 11 [1,3,0,0,6,0,0,5,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step53804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53805⟩, step53806⟩, True.intro⟩, step53807⟩, step53808⟩, True.intro⟩, step53809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15540 : Forces 14 118 10 [1,3,0,0,6,0,0,5,0,9,7,8,2] [] Required := by
  refine advance 11 13 ?_ step29128
  decide +kernel

theorem step7521 : Forces 14 118 9 [1,3,0,0,6,0,0,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step15534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15535⟩, step15536⟩, True.intro⟩, step15537⟩, step15538⟩, True.intro⟩, step15539⟩, step15540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3235 : Forces 14 118 8 [1,3,0,0,6,0,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step7514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7515⟩, step7516⟩, True.intro⟩, step7517⟩, step7518⟩, True.intro⟩, step7519⟩, step7520⟩, True.intro⟩, step7521⟩, True.intro⟩
  decide +kernel

theorem step7522 : Forces 14 118 9 [1,3,0,0,6,0,0,5,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step7523 : Forces 14 118 9 [1,3,8,0,6,0,0,5,0,0,0,7,2] [] Required := by
  refine priced 10000 [(1111,p 0xdb6b94941344831468a41852082902),(370,p 0x5d54c94a079a318a),(1112,p 0x1755325281e318c),(370,p 0x5d525291e318c),(370,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step7524 : Forces 14 118 9 [1,3,0,8,6,0,0,5,0,0,0,7,2] [] Required := by
  refine priced 80 [(2,p 0xdb6d9a94174c9314418834618830c2),(2,p 0xdb6d9894154c8314418834518828c2),(3,p 0xdb6b94941344831439882c518828c2),(1,p 0xdb6b94941344731431882c518828c2),(2,p 0x16b5894a439ce),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step29129 : Forces 14 118 11 [1,3,0,0,6,8,0,5,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step29130 : Forces 14 118 11 [1,3,10,0,6,8,0,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step29131 : Forces 14 118 11 [1,3,0,10,6,8,0,5,0,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x6db6cb4a0a92730939441c834618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step29132 : Forces 14 118 11 [1,3,0,0,6,8,10,5,0,0,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6db6cb4a0524e292612929134618830c2),(416,p 0x1b6d5292812938d24418820c2),(834,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step29133 : Forces 14 118 11 [1,3,0,0,6,8,0,5,10,0,0,7,2] [] Required := by
  refine priced 5002 [(115,p 0x6db35491aa41728e612729134618830c2),(230,p 0x6db35491aa41524e612729134618830c2),(172,p 0x6ca52888e73091c318818c2),(115,p 0x64a52839ce1c318818c2)] ?_
  decide +kernel

theorem step53810 : Forces 14 118 12 [1,3,0,0,6,8,0,5,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step53811 : Forces 14 118 12 [1,3,11,0,6,8,0,5,0,10,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step53812 : Forces 14 118 12 [1,3,0,11,6,8,0,5,0,10,0,7,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46cd4a0a94730939441c834618830c2),(192,p 0x366ad46cb4a0a92730839441c834618830c2),(385,p 0x1b356a2a525044839839ca24418820c2),(192,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step93429 : Forces 14 118 13 [1,3,0,0,6,8,11,5,0,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step93430 : Forces 14 118 13 [1,3,12,0,6,8,11,5,0,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step93431 : Forces 14 118 13 [1,3,0,12,6,8,11,5,0,10,0,7,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(445,p 0x6cd5a8b94940a49c4a4c2c518828c2),(222,p 0x366ad45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step93432 : Forces 14 118 13 [1,3,0,0,6,8,11,5,12,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step93433 : Forces 14 118 13 [1,3,0,0,6,8,11,5,0,10,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step53813 : Forces 14 118 12 [1,3,0,0,6,8,11,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step93429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93430⟩, step93431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93432⟩, True.intro⟩, step93433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53814 : Forces 14 118 12 [1,3,0,0,6,8,0,5,11,10,0,7,2] [] Required := by
  refine priced 10004 [(753,p 0x366ad435691ab41528e612728f34618830c2),(215,p 0x6cb5a888e73091c318818c2),(107,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step93434 : Forces 14 118 13 [1,3,0,0,6,8,0,5,0,10,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step136293 : Forces 14 118 14 [1,3,12,0,6,8,0,5,0,10,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step136294 : Forces 14 118 14 [1,3,12,13,6,8,0,5,0,10,11,7,2] [] Required := by
  refine collision 1 4 9 12 28 ?_
  decide +kernel

theorem step136295 : Forces 14 118 14 [1,3,12,0,6,8,13,5,0,10,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step136296 : Forces 14 118 14 [1,3,12,0,6,8,0,5,13,10,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step93435 : Forces 14 118 13 [1,3,12,0,6,8,0,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step136293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136294⟩, True.intro⟩, True.intro⟩, step136295⟩, True.intro⟩, step136296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93436 : Forces 14 118 13 [1,3,0,12,6,8,0,5,0,10,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step93437 : Forces 14 118 13 [1,3,0,0,6,8,12,5,0,10,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step93438 : Forces 14 118 13 [1,3,0,0,6,8,0,5,12,10,11,7,2] [] Required := by
  refine priced 10003 [(741,p 0x1528e612728f34618830c2),(370,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step53815 : Forces 14 118 12 [1,3,0,0,6,8,0,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step93434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93435⟩, step93436⟩, True.intro⟩, True.intro⟩, step93437⟩, True.intro⟩, step93438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29134 : Forces 14 118 11 [1,3,0,0,6,8,0,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step53810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53811⟩, step53812⟩, True.intro⟩, True.intro⟩, step53813⟩, True.intro⟩, step53814⟩, True.intro⟩, step53815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53816 : Forces 14 118 12 [1,3,0,0,6,8,0,5,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step53817 : Forces 14 118 12 [1,3,11,0,6,8,0,5,0,0,10,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step53818 : Forces 14 118 12 [1,3,0,11,6,8,0,5,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step53819 : Forces 14 118 12 [1,3,0,0,6,8,11,5,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step53820 : Forces 14 118 12 [1,3,0,0,6,8,0,5,11,0,10,7,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41528e612729134618830c2),(666,p 0x294a1073891c318818c2)] ?_
  decide +kernel

theorem step93439 : Forces 14 118 13 [1,3,0,0,6,8,0,5,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step136297 : Forces 14 118 14 [1,3,12,0,6,8,0,5,0,11,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step136298 : Forces 14 118 14 [1,3,12,13,6,8,0,5,0,11,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step136299 : Forces 14 118 14 [1,3,12,0,6,8,13,5,0,11,10,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step136300 : Forces 14 118 14 [1,3,12,0,6,8,0,5,13,11,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step93440 : Forces 14 118 13 [1,3,12,0,6,8,0,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step136297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136298⟩, True.intro⟩, True.intro⟩, step136299⟩, True.intro⟩, step136300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93441 : Forces 14 118 13 [1,3,0,12,6,8,0,5,0,11,10,7,2] [] Required := by
  refine priced 12 [(1,p 0x6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step93442 : Forces 14 118 13 [1,3,0,0,6,8,12,5,0,11,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93443 : Forces 14 118 13 [1,3,0,0,6,8,0,5,12,11,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step53821 : Forces 14 118 12 [1,3,0,0,6,8,0,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step93439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93440⟩, step93441⟩, True.intro⟩, True.intro⟩, step93442⟩, True.intro⟩, step93443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29135 : Forces 14 118 11 [1,3,0,0,6,8,0,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step53816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53817⟩, step53818⟩, True.intro⟩, True.intro⟩, step53819⟩, True.intro⟩, step53820⟩, step53821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15541 : Forces 14 118 10 [1,3,0,0,6,8,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step29129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29130⟩, step29131⟩, True.intro⟩, True.intro⟩, step29132⟩, True.intro⟩, step29133⟩, step29134⟩, step29135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7525 : Forces 14 118 9 [1,3,0,0,6,8,0,5,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15541
  decide +kernel

theorem step29136 : Forces 14 118 11 [1,3,0,0,6,0,8,5,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step29137 : Forces 14 118 11 [1,3,10,0,6,0,8,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step29138 : Forces 14 118 11 [1,3,0,10,6,0,8,5,0,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831441882c518828c2),(556,p 0x6db5ca4a0524e4c831439882c518828c2),(185,p 0x6db5ca4a0524e44731439882c518828c2),(185,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step29139 : Forces 14 118 11 [1,3,0,0,6,10,8,5,0,0,0,7,2] [] Required := by
  refine priced 9997 [(190,p 0x6db6cd4a06a4e2d2614929344818840c2),(858,p 0x1b6d5292812938d24418820c2),(381,p 0x1b5d5252812938b1c318818c2),(95,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step53822 : Forces 14 118 12 [1,3,0,0,6,0,8,5,10,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step53823 : Forces 14 118 12 [1,3,11,0,6,0,8,5,10,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step53824 : Forces 14 118 12 [1,3,0,11,6,0,8,5,10,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x36d96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step53825 : Forces 14 118 12 [1,3,0,0,6,11,8,5,10,0,0,7,2] [] Required := by
  refine priced 10006 [(417,p 0x36d9aa48d520628e294614a2933c718838c2),(1250,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step53826 : Forces 14 118 12 [1,3,0,0,6,0,8,5,10,11,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356918b40b59ca92628f2c518828c2),(527,p 0xd9ab50b5a4990628d2c518828c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step93444 : Forces 14 118 13 [1,3,0,0,6,0,8,5,10,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step93445 : Forces 14 118 13 [1,3,12,0,6,0,8,5,10,0,11,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step93446 : Forces 14 118 13 [1,3,0,12,6,0,8,5,10,0,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step93447 : Forces 14 118 13 [1,3,0,0,6,12,8,5,10,0,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step93448 : Forces 14 118 13 [1,3,0,0,6,0,8,5,10,12,11,7,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step53827 : Forces 14 118 12 [1,3,0,0,6,0,8,5,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step93444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93445⟩, step93446⟩, True.intro⟩, step93447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29140 : Forces 14 118 11 [1,3,0,0,6,0,8,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step53822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53823⟩, step53824⟩, True.intro⟩, step53825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53826⟩, step53827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53828 : Forces 14 118 12 [1,3,0,0,6,0,8,5,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53829 : Forces 14 118 12 [1,3,11,0,6,0,8,5,0,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step53830 : Forces 14 118 12 [1,3,0,11,6,0,8,5,0,10,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad46cb4a0524e4c831441882c518828c2),(278,p 0x366ad464a4a0524e4c831441882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step93449 : Forces 14 118 13 [1,3,0,0,6,11,8,5,0,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step162735 : Forces 14 118 15 [1,3,12,0,6,11,8,5,0,10,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step162736 : Forces 14 118 15 [1,3,12,14,6,11,8,5,0,10,0,7,2] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step162737 : Forces 14 118 15 [1,3,12,0,6,11,8,5,14,10,0,7,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step162738 : Forces 14 118 15 [1,3,12,0,6,11,8,5,0,10,14,7,2] [] Required := by
  refine collision 5 8 9 11 24 ?_
  decide +kernel

theorem step136301 : Forces 14 118 14 [1,3,12,0,6,11,8,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step162735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162737⟩, True.intro⟩, step162738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93450 : Forces 14 118 13 [1,3,12,0,6,11,8,5,0,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step136301
  decide +kernel

theorem step93451 : Forces 14 118 13 [1,3,0,12,6,11,8,5,0,10,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step93452 : Forces 14 118 13 [1,3,0,0,6,11,8,5,12,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step93453 : Forces 14 118 13 [1,3,0,0,6,11,8,5,0,10,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step53831 : Forces 14 118 12 [1,3,0,0,6,11,8,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step93449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93450⟩, step93451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93452⟩, True.intro⟩, step93453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53832 : Forces 14 118 12 [1,3,0,0,6,0,8,5,11,10,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356918b40b59ca92628f2c518828c2),(527,p 0xd9ab50b5a4990628d2c518828c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step93454 : Forces 14 118 13 [1,3,0,0,6,0,8,5,0,10,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step162739 : Forces 14 118 15 [1,3,12,0,6,0,8,5,0,10,11,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step162740 : Forces 14 118 15 [1,3,12,14,6,0,8,5,0,10,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step162741 : Forces 14 118 15 [1,3,12,0,6,14,8,5,0,10,11,7,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step162742 : Forces 14 118 15 [1,3,12,0,6,0,8,5,14,10,11,7,2] [] Required := by
  refine priced 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] ?_
  decide +kernel

theorem step136302 : Forces 14 118 14 [1,3,12,0,6,0,8,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step162739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162740⟩, True.intro⟩, step162741⟩, True.intro⟩, True.intro⟩, step162742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93455 : Forces 14 118 13 [1,3,12,0,6,0,8,5,0,10,11,7,2] [] Required := by
  refine advance 6 8 ?_ step136302
  decide +kernel

theorem step93456 : Forces 14 118 13 [1,3,0,12,6,0,8,5,0,10,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step93457 : Forces 14 118 13 [1,3,0,0,6,12,8,5,0,10,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step93458 : Forces 14 118 13 [1,3,0,0,6,0,8,5,12,10,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step53833 : Forces 14 118 12 [1,3,0,0,6,0,8,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step93454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93455⟩, step93456⟩, True.intro⟩, step93457⟩, True.intro⟩, True.intro⟩, step93458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29141 : Forces 14 118 11 [1,3,0,0,6,0,8,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step53828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53829⟩, step53830⟩, True.intro⟩, step53831⟩, True.intro⟩, True.intro⟩, step53832⟩, True.intro⟩, step53833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53834 : Forces 14 118 12 [1,3,0,0,6,0,8,5,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53835 : Forces 14 118 12 [1,3,11,0,6,0,8,5,0,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step53836 : Forces 14 118 12 [1,3,0,11,6,0,8,5,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step53837 : Forces 14 118 12 [1,3,0,0,6,11,8,5,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step93459 : Forces 14 118 13 [1,3,0,0,6,0,8,5,11,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step93460 : Forces 14 118 13 [1,3,12,0,6,0,8,5,11,0,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step162743 : Forces 14 118 15 [1,3,0,12,6,0,8,5,11,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162744 : Forces 14 118 15 [1,3,14,12,6,0,8,5,11,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162745 : Forces 14 118 15 [1,3,0,12,6,14,8,5,11,0,10,7,2] [] Required := by
  refine priced 10001 [(893,p 0xd9aa48b520528e34518828c2),(178,p 0x529424418820c2)] ?_
  decide +kernel

theorem step162746 : Forces 14 118 15 [1,3,0,12,6,0,8,5,11,14,10,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step136303 : Forces 14 118 14 [1,3,0,12,6,0,8,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step162743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162744⟩, True.intro⟩, True.intro⟩, step162745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93461 : Forces 14 118 13 [1,3,0,12,6,0,8,5,11,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step136303
  decide +kernel

theorem step93462 : Forces 14 118 13 [1,3,0,0,6,12,8,5,11,0,10,7,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step93463 : Forces 14 118 13 [1,3,0,0,6,0,8,5,11,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step53838 : Forces 14 118 12 [1,3,0,0,6,0,8,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step93459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93460⟩, step93461⟩, True.intro⟩, step93462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93464 : Forces 14 118 13 [1,3,0,0,6,0,8,5,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step162747 : Forces 14 118 15 [1,3,12,0,6,0,8,5,0,11,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step162748 : Forces 14 118 15 [1,3,12,14,6,0,8,5,0,11,10,7,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step162749 : Forces 14 118 15 [1,3,12,0,6,14,8,5,0,11,10,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step162750 : Forces 14 118 15 [1,3,12,0,6,0,8,5,14,11,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step136304 : Forces 14 118 14 [1,3,12,0,6,0,8,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step162747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162748⟩, True.intro⟩, step162749⟩, True.intro⟩, True.intro⟩, step162750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93465 : Forces 14 118 13 [1,3,12,0,6,0,8,5,0,11,10,7,2] [] Required := by
  refine advance 6 8 ?_ step136304
  decide +kernel

theorem step162751 : Forces 14 118 15 [1,3,0,12,6,0,8,5,0,11,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162752 : Forces 14 118 15 [1,3,14,12,6,0,8,5,0,11,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162753 : Forces 14 118 15 [1,3,0,12,6,14,8,5,0,11,10,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step162754 : Forces 14 118 15 [1,3,0,12,6,0,8,5,14,11,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step136305 : Forces 14 118 14 [1,3,0,12,6,0,8,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step162751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162752⟩, True.intro⟩, True.intro⟩, step162753⟩, True.intro⟩, True.intro⟩, step162754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93466 : Forces 14 118 13 [1,3,0,12,6,0,8,5,0,11,10,7,2] [] Required := by
  refine advance 6 8 ?_ step136305
  decide +kernel

theorem step93467 : Forces 14 118 13 [1,3,0,0,6,12,8,5,0,11,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x15292812938d24418820c2),(1,p 0x15292812938d24318818c2)] ?_
  decide +kernel

theorem step93468 : Forces 14 118 13 [1,3,0,0,6,0,8,5,12,11,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step53839 : Forces 14 118 12 [1,3,0,0,6,0,8,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step93464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93465⟩, step93466⟩, True.intro⟩, step93467⟩, True.intro⟩, True.intro⟩, step93468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29142 : Forces 14 118 11 [1,3,0,0,6,0,8,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step53834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53835⟩, step53836⟩, True.intro⟩, step53837⟩, True.intro⟩, True.intro⟩, step53838⟩, step53839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15542 : Forces 14 118 10 [1,3,0,0,6,0,8,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step29136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29137⟩, step29138⟩, True.intro⟩, step29139⟩, True.intro⟩, True.intro⟩, step29140⟩, step29141⟩, step29142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7526 : Forces 14 118 9 [1,3,0,0,6,0,8,5,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15542
  decide +kernel

theorem step29143 : Forces 14 118 11 [1,3,0,0,6,0,0,5,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step29144 : Forces 14 118 11 [1,3,10,0,6,0,0,5,8,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step29145 : Forces 14 118 11 [1,3,0,10,6,0,0,5,8,0,0,7,2] [] Required := by
  refine priced 196 [(10,p 0x6db35491aa4174c9314418834618830c2),(1,p 0x6db354916a4154c8314398834518828c2),(3,p 0x6db314916a4154c831439882c518828c2),(2,p 0x6d7294914a41344731431882c518828c2),(7,p 0x1b294a22318c1c318818c2)] ?_
  decide +kernel

theorem step29146 : Forces 14 118 11 [1,3,0,0,6,10,0,5,8,0,0,7,2] [] Required := by
  refine priced 5002 [(115,p 0x6db35491aa41728e612729134618830c2),(230,p 0x6db35491aa41524e612729134618830c2),(172,p 0x6ca52888e73091c318818c2),(115,p 0x64a52839ce1c318818c2)] ?_
  decide +kernel

theorem step53840 : Forces 14 118 12 [1,3,0,0,6,0,10,5,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step53841 : Forces 14 118 12 [1,3,11,0,6,0,10,5,8,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step53842 : Forces 14 118 12 [1,3,0,11,6,0,10,5,8,0,0,7,2] [] Required := by
  refine priced 9999 [(476,p 0x36d9aa48b520528e4c931439882c518828c2),(238,p 0x36d98a48b520528e4c931439882c518828c2),(238,p 0x36d96a48a520528e4c831431882c518828c2),(477,p 0x1b294a1a318a1c318818c2)] ?_
  decide +kernel

theorem step53843 : Forces 14 118 12 [1,3,0,0,6,11,10,5,8,0,0,7,2] [] Required := by
  refine priced 10006 [(417,p 0x36d9aa48d520628e294614a2933c718838c2),(1250,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step53844 : Forces 14 118 12 [1,3,0,0,6,0,10,5,8,11,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356918b40b59ca92628f2c518828c2),(527,p 0xd9ab50b5a4990628d2c518828c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step53845 : Forces 14 118 12 [1,3,0,0,6,0,10,5,8,0,11,7,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa40b51c992629134518828c2),(2,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step29147 : Forces 14 118 11 [1,3,0,0,6,0,10,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step53840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53841⟩, step53842⟩, True.intro⟩, step53843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53844⟩, step53845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29148 : Forces 14 118 11 [1,3,0,0,6,0,0,5,8,10,0,7,2] [] Required := by
  refine priced 10002 [(455,p 0x6cd5a86ad235682aa92628f34618830c2),(454,p 0x6cd5a86ad22d682a990628d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step29149 : Forces 14 118 11 [1,3,0,0,6,0,0,5,8,0,10,7,2] [] Required := by
  refine priced 10004 [(345,p 0x366a9235482a992629134518828c2),(345,p 0x366a9235482a992628f34518828c2),(1034,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step15543 : Forces 14 118 10 [1,3,0,0,6,0,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step29143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29144⟩, step29145⟩, True.intro⟩, step29146⟩, step29147⟩, True.intro⟩, True.intro⟩, step29148⟩, step29149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7527 : Forces 14 118 9 [1,3,0,0,6,0,0,5,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15543
  decide +kernel

end Pure14L118
