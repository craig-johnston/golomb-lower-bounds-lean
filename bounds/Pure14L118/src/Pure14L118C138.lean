import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6417 : Forces 14 118 9 [1,0,6,0,0,7,0,4,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step26009 : Forces 14 118 11 [1,8,6,0,0,7,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step26010 : Forces 14 118 11 [1,8,6,10,0,7,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step48122 : Forces 14 118 12 [1,8,6,0,10,7,0,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step48123 : Forces 14 118 12 [1,8,6,11,10,7,0,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step48124 : Forces 14 118 12 [1,8,6,0,10,7,11,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step48125 : Forces 14 118 12 [1,8,6,0,10,7,0,4,11,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step86367 : Forces 14 118 13 [1,8,6,0,10,7,0,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86368 : Forces 14 118 13 [1,8,6,12,10,7,0,4,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86369 : Forces 14 118 13 [1,8,6,0,10,7,12,4,0,11,0,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x6cd5a8a94940949c68a41842082102),(1428,p 0x2d6b264a50)] ?_
  decide +kernel

theorem step86370 : Forces 14 118 13 [1,8,6,0,10,7,0,4,12,11,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x1b356a1ab48d5a0a94730939488c41862083102),(185,p 0x1b356a1ab48d5a0a92730839468c41852082902),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step86371 : Forces 14 118 13 [1,8,6,0,10,7,0,4,0,11,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step48126 : Forces 14 118 12 [1,8,6,0,10,7,0,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86368⟩, True.intro⟩, True.intro⟩, step86369⟩, True.intro⟩, step86370⟩, True.intro⟩, step86371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48127 : Forces 14 118 12 [1,8,6,0,10,7,0,4,0,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0xdaa525044839858a41842082102),(1,p 0xaa64a504473982108),(1,p 0x2a992940739c2108)] ?_
  decide +kernel

theorem step26011 : Forces 14 118 11 [1,8,6,0,10,7,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step48122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48123⟩, True.intro⟩, True.intro⟩, step48124⟩, True.intro⟩, step48125⟩, step48126⟩, step48127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26012 : Forces 14 118 11 [1,8,6,0,0,7,10,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step26013 : Forces 14 118 11 [1,8,6,0,0,7,0,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step48128 : Forces 14 118 12 [1,8,6,0,0,7,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step48129 : Forces 14 118 12 [1,8,6,11,0,7,0,4,0,10,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94731120a40c51862883142),(833,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step86372 : Forces 14 118 13 [1,8,6,0,11,7,0,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86373 : Forces 14 118 13 [1,8,6,12,11,7,0,4,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step86374 : Forces 14 118 13 [1,8,6,0,11,7,12,4,0,10,0,2,3] [] Required := by
  refine priced 10000 [(690,p 0xd9ab515292814938949868a41842082102),(689,p 0x6cd5a8a94940949c58a41842082102),(345,p 0x1b316a2a52502527162106)] ?_
  decide +kernel

theorem step86375 : Forces 14 118 13 [1,8,6,0,11,7,0,4,12,10,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0x1b356a1ab48d5a0a94730939478c41862083102),(435,p 0x1b356a1ab48c5a0a92730839468c41852082902),(869,p 0x39ce)] ?_
  decide +kernel

theorem step86376 : Forces 14 118 13 [1,8,6,0,11,7,0,4,0,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48130 : Forces 14 118 12 [1,8,6,0,11,7,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86373⟩, True.intro⟩, True.intro⟩, step86374⟩, True.intro⟩, step86375⟩, True.intro⟩, step86376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48131 : Forces 14 118 12 [1,8,6,0,0,7,11,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step48132 : Forces 14 118 12 [1,8,6,0,0,7,0,4,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step48133 : Forces 14 118 12 [1,8,6,0,0,7,0,4,0,10,11,2,3] [] Required := by
  refine priced 10001 [(1667,p 0xa9494111ce61a58841842082102),(1666,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step26014 : Forces 14 118 11 [1,8,6,0,0,7,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step48128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48129⟩, step48130⟩, True.intro⟩, step48131⟩, True.intro⟩, step48132⟩, True.intro⟩, step48133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26015 : Forces 14 118 11 [1,8,6,0,0,7,0,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13547 : Forces 14 118 10 [1,8,6,0,0,7,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step26009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26010⟩, step26011⟩, True.intro⟩, step26012⟩, True.intro⟩, step26013⟩, step26014⟩, step26015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6418 : Forces 14 118 9 [1,8,6,0,0,7,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13547
  decide +kernel

theorem step6419 : Forces 14 118 9 [1,0,6,8,0,7,0,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0xdb6a94941320e61e314818a3122082),(834,p 0x6db54a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step6420 : Forces 14 118 9 [1,0,6,0,8,7,0,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(23,p 0xdb6d9a941528e61272911c831a3082),(452,p 0xdb6d9a941524e612728f18831a3082),(458,p 0xdb6a94941320e610728d1483122082),(53,p 0xdb6a94941120e60e728b10830e1882),(411,p 0x1b55325282239cc10840e1882),(322,p 0x294a0a1082)] ?_
  decide +kernel

theorem step6421 : Forces 14 118 9 [1,0,6,0,0,7,8,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(263,p 0xdb6c94940a49c524c44d1883122082),(790,p 0xdb6a94940949c4a4c44d1483122082),(263,p 0x6db54a4a04a4e3cd1083122082),(263,p 0x36aaa4a5034910830e1882),(263,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step6422 : Forces 14 118 9 [1,0,6,0,0,7,0,4,8,0,0,2,3] [] Required := by
  refine priced 10002 [(531,p 0xdb66a9235482a51cc4cf18831a3082),(133,p 0xdb6629229482649cc34d1883122082),(29,p 0x6d529492641cc34d1083122082),(620,p 0x6d529492241cc34910830e1882),(206,p 0x6ca52839ce34910830e1882),(207,p 0x10840a1082)] ?_
  decide +kernel

theorem step6423 : Forces 14 118 9 [1,0,6,0,0,7,0,4,0,8,0,2,3] [] Required := by
  refine priced 10001 [(341,p 0xd9ab51b35282a51cc4cf18831a3082),(114,p 0xd9ab51529282641cc44b1483122082),(772,p 0xd9ab51529282641cc3cb1483122082),(23,p 0xd9ab51529282241cc3cb10830e1882),(91,p 0xd98b51529282241cc34910830e1882),(409,p 0x14a50a1082)] ?_
  decide +kernel

theorem step6424 : Forces 14 118 9 [1,0,6,0,0,7,0,4,0,0,8,2,3] [] Required := by
  refine priced 10000 [(313,p 0x6db2d282649cc44d1883162882),(244,p 0x6d929282649cc44d1883122082),(190,p 0x6d929282649cc3cd1883122082),(245,p 0x6d729282641cc3cd1883122082),(81,p 0x6d525282641cc34d1483122082),(136,p 0x6d525282241cc34910830e1882),(598,p 0x154c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step2816 : Forces 14 118 8 [1,0,6,0,0,7,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6418⟩, True.intro⟩, step6419⟩, step6420⟩, True.intro⟩, step6421⟩, True.intro⟩, step6422⟩, step6423⟩, step6424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2817 : Forces 14 118 8 [1,0,6,0,0,0,7,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(146,p 0x1b6db2d2814939344f1883162882),(97,p 0x1b6d9292814939344d1483162882),(437,p 0x1b6d5292814939344d1483122082),(97,p 0x1b6d5292814939344b1483122082),(485,p 0x1b6d529281293913cb1483122082),(194,p 0x1b5d5252812938f34910830e1882),(292,p 0xdaa992940f2c910830e1882)] ?_
  decide +kernel

theorem step2818 : Forces 14 118 8 [1,0,6,0,0,0,0,4,7,0,0,2,3] [] Required := by
  refine priced 10000 [(477,p 0x1b6cd5246a905554cf18831a3082),(126,p 0x1b6cd52462905534cd1883162882),(201,p 0x1b5ca52452904d134b1483122082),(251,p 0xdaa52924cf34910830e1882),(327,p 0x36529444d2c910830e1882),(176,p 0xc94a51134b10840e1882)] ?_
  decide +kernel

theorem step2819 : Forces 14 118 8 [1,0,6,0,0,0,0,4,0,7,0,2,3] [] Required := by
  refine priced 10001 [(157,p 0x1b356a366a505554d118831a3082),(49,p 0x1b356a366a5055544d1883162882),(127,p 0x1b356a36625055544d1883162882),(49,p 0x1b356a36625055344d1883162882),(108,p 0x1b356a2a525055144d1483122082),(775,p 0x1b356a2a52504d13cb1483122082),(49,p 0x1b356a2a52504513cb10830e1882),(568,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step2820 : Forces 14 118 8 [1,0,6,0,0,0,0,4,0,0,7,2,3] [] Required := by
  refine priced 9999 [(395,p 0xdb66a505534511883162882),(131,p 0xdb66a504d344f1883162882),(527,p 0xda64a5045134b10830e1882),(394,p 0xba64a5044f34b10830e1882),(395,p 0x2a992941134b10840a1082),(395,p 0x12948f34b10840a1082),(263,p 0x4a5234b10840a1082)] ?_
  decide +kernel

theorem step2821 : Forces 14 118 8 [1,0,0,6,0,0,0,4,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db65a505534472906962882),(2,p 0x36daa52504d13c62904922082),(2,p 0xdaa99294113c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13548 : Forces 14 118 10 [1,7,0,6,0,0,0,4,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step13549 : Forces 14 118 10 [1,7,9,6,0,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(175,p 0xdb6a9494154d11ca40c51852882942),(1053,p 0x36daa52504d13462902946),(176,p 0x36aaa52504d13452902946),(526,p 0x1b55529282279a2948),(175,p 0x1b55525282279a2948)] ?_
  decide +kernel

theorem step13550 : Forces 14 118 10 [1,7,0,6,9,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 10003 [(90,p 0xdb6d9a94154c9314418834618830c2),(451,p 0xdb6d9a94154c8314418834518828c2),(90,p 0xdb6a949413448314398834518828c2),(270,p 0xdb6a94941344831439882c518828c2),(90,p 0xdb6a94941344731431882c518828c2),(270,p 0x36aa64a5044631818c6)] ?_
  decide +kernel

theorem step26016 : Forces 14 118 11 [1,7,0,6,0,9,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26017 : Forces 14 118 11 [1,7,10,6,0,9,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step26018 : Forces 14 118 11 [1,7,0,6,10,9,0,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(263,p 0x6db54a4a0990730839439c82c418820c2),(264,p 0x36daa52504c839839ca2c418820c2)] ?_
  decide +kernel

theorem step26019 : Forces 14 118 11 [1,7,0,6,0,9,10,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step48134 : Forces 14 118 12 [1,7,0,6,0,9,0,4,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step48135 : Forces 14 118 12 [1,7,11,6,0,9,0,4,10,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229482641cc3462902946),(667,p 0xdaa529229482641cc3462902946)] ?_
  decide +kernel

theorem step48136 : Forces 14 118 12 [1,7,0,6,11,9,0,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step48137 : Forces 14 118 12 [1,7,0,6,0,9,11,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36d9aa48d520528e294626414834518828c2),(416,p 0xdb6529229481e314824418820c2),(834,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step48138 : Forces 14 118 12 [1,7,0,6,0,9,0,4,10,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step86377 : Forces 14 118 13 [1,7,0,6,0,9,0,4,10,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step86378 : Forces 14 118 13 [1,7,12,6,0,9,0,4,10,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step86379 : Forces 14 118 13 [1,7,0,6,12,9,0,4,10,0,11,2,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step86380 : Forces 14 118 13 [1,7,0,6,0,9,12,4,10,0,11,2,3] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step86381 : Forces 14 118 13 [1,7,0,6,0,9,0,4,10,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step48139 : Forces 14 118 12 [1,7,0,6,0,9,0,4,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step86377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86378⟩, True.intro⟩, step86379⟩, True.intro⟩, step86380⟩, True.intro⟩, True.intro⟩, step86381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26020 : Forces 14 118 11 [1,7,0,6,0,9,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step48134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48135⟩, True.intro⟩, step48136⟩, True.intro⟩, step48137⟩, True.intro⟩, True.intro⟩, step48138⟩, step48139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26021 : Forces 14 118 11 [1,7,0,6,0,9,0,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step48140 : Forces 14 118 12 [1,7,0,6,0,9,0,4,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step48141 : Forces 14 118 12 [1,7,11,6,0,9,0,4,0,0,10,2,3] [] Required := by
  refine priced 10001 [(588,p 0x6d529282641cc3c62902946),(588,p 0x6d525282241cc3462902946),(589,p 0x36a92941120e61a3148),(588,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step48142 : Forces 14 118 12 [1,7,0,6,11,9,0,4,0,0,10,2,3] [] Required := by
  refine priced 50 [(2,p 0x1b6cd4a0a92730939441c834618830c2),(1,p 0x1b6cd4a0992730839441c834618830c2),(2,p 0x1b54a4a0990730839439c82c418820c2)] ?_
  decide +kernel

theorem step48143 : Forces 14 118 12 [1,7,0,6,0,9,11,4,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step48144 : Forces 14 118 12 [1,7,0,6,0,9,0,4,11,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48145 : Forces 14 118 12 [1,7,0,6,0,9,0,4,0,11,10,2,3] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2),(2,p 0x294a)] ?_
  decide +kernel

theorem step26022 : Forces 14 118 11 [1,7,0,6,0,9,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step48140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48141⟩, True.intro⟩, step48142⟩, True.intro⟩, step48143⟩, True.intro⟩, step48144⟩, step48145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13551 : Forces 14 118 10 [1,7,0,6,0,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step26016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26017⟩, True.intro⟩, step26018⟩, True.intro⟩, step26019⟩, True.intro⟩, step26020⟩, step26021⟩, step26022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26023 : Forces 14 118 11 [1,7,0,6,0,0,9,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step26024 : Forces 14 118 11 [1,7,10,6,0,0,9,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(488,p 0x6db54a4a0524e4cf18a40a51852882942),(162,p 0x6db54a4a04a4e44f18a40a51852882942),(570,p 0xdb6a94940949c89e3148),(162,p 0xdb6a94940949c89a2948),(325,p 0xdaaa94940949c89a2948),(244,p 0x6d54c94a06962948)] ?_
  decide +kernel

theorem step26025 : Forces 14 118 11 [1,7,0,6,10,0,9,4,0,0,0,2,3] [] Required := by
  refine priced 10005 [(583,p 0x6db6cc4a0524e4c8314418834518828c2),(161,p 0x6db54a4a04a4e4c831439882c518828c2),(97,p 0x6db54a4a04a4e44831431882c518828c2),(98,p 0x6db54a4a04a4e44731431882c518828c2),(97,p 0x6db54a4a04a4e44731431882c418820c2),(291,p 0xdaa992940631818c6)] ?_
  decide +kernel

theorem step26026 : Forces 14 118 11 [1,7,0,6,0,10,9,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step26027 : Forces 14 118 11 [1,7,0,6,0,0,9,4,10,0,0,2,3] [] Required := by
  refine priced 10000 [(312,p 0x6db35491aa40a51caa6414834518828c2),(313,p 0x6db35491aa40a51c9a6414834518828c2),(78,p 0x36c94a48a52089a294824418820c2),(235,p 0x36a94a48a52089a294824418820c2),(468,p 0x6ca528796294824318818c2)] ?_
  decide +kernel

theorem step26028 : Forces 14 118 11 [1,7,0,6,0,0,9,4,0,10,0,2,3] [] Required := by
  refine priced 9999 [(345,p 0x6cd5a8d98940a49c9a241482c518828c2),(345,p 0x6cd5a8a94940a49c8a231482c418820c2),(344,p 0x6cd5a8a94940a49c89e31482c418820c2),(345,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step26029 : Forces 14 118 11 [1,7,0,6,0,0,9,4,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step13552 : Forces 14 118 10 [1,7,0,6,0,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step26023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26024⟩, True.intro⟩, step26025⟩, step26026⟩, True.intro⟩, True.intro⟩, step26027⟩, step26028⟩, step26029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26030 : Forces 14 118 11 [1,7,0,6,0,0,0,4,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step26031 : Forces 14 118 11 [1,7,10,6,0,0,0,4,9,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xdaa529229482689a2948),(2,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step26032 : Forces 14 118 11 [1,7,0,6,10,0,0,4,9,0,0,2,3] [] Required := by
  refine priced 9997 [(298,p 0x6db35491aa4154c9314418834618830c2),(416,p 0x6db35491aa4154c9314418834518828c2),(119,p 0x36a94a48a5209a2318a2c418820c2),(119,p 0x1b294a26318c24318818c2),(238,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step48146 : Forces 14 118 12 [1,7,0,6,0,10,0,4,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step48147 : Forces 14 118 12 [1,7,11,6,0,10,0,4,9,0,0,2,3] [] Required := by
  refine priced 10001 [(513,p 0x36d9aa48d520a9273131ca40c51862883142),(769,p 0x6d7294914a41320e61a2948),(256,p 0xd94a50839c314a)] ?_
  decide +kernel

theorem step48148 : Forces 14 118 12 [1,7,0,6,11,10,0,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step48149 : Forces 14 118 12 [1,7,0,6,0,10,11,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36d9aa48d520528e294626414834518828c2),(416,p 0xdb6529229481e314824418820c2),(834,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step48150 : Forces 14 118 12 [1,7,0,6,0,10,0,4,9,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48151 : Forces 14 118 12 [1,7,0,6,0,10,0,4,9,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step26033 : Forces 14 118 11 [1,7,0,6,0,10,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step48146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48147⟩, True.intro⟩, step48148⟩, True.intro⟩, step48149⟩, True.intro⟩, True.intro⟩, step48150⟩, step48151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26034 : Forces 14 118 11 [1,7,0,6,0,0,10,4,9,0,0,2,3] [] Required := by
  refine priced 10000 [(312,p 0x6db35491aa40a51caa6414834518828c2),(313,p 0x6db35491aa40a51c9a6414834518828c2),(78,p 0x36c94a48a52089a294824418820c2),(235,p 0x36a94a48a52089a294824418820c2),(468,p 0x6ca528796294824318818c2)] ?_
  decide +kernel

theorem step26035 : Forces 14 118 11 [1,7,0,6,0,0,0,4,9,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x6cd5a86ad231682aaa2394834518828c2)] ?_
  decide +kernel

theorem step26036 : Forces 14 118 11 [1,7,0,6,0,0,0,4,9,0,10,2,3] [] Required := by
  refine priced 9998 [(735,p 0x366a9235482a9a2394834518828c2),(441,p 0x294a22696294824318818c2),(883,p 0x1134529418c6)] ?_
  decide +kernel

theorem step13553 : Forces 14 118 10 [1,7,0,6,0,0,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step26030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26031⟩, True.intro⟩, step26032⟩, step26033⟩, step26034⟩, True.intro⟩, True.intro⟩, step26035⟩, step26036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13554 : Forces 14 118 10 [1,7,0,6,0,0,0,4,0,9,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35282aaa2414834518828c2),(833,p 0xd9ab51529282689e31482c418820c2)] ?_
  decide +kernel

theorem step13555 : Forces 14 118 10 [1,7,0,6,0,0,0,4,0,0,9,2,3] [] Required := by
  refine priced 33 [(1,p 0x6db35282a9a2414834518828c2),(1,p 0x6d529282689e31482c418820c2),(1,p 0x6d529282689a31482c418820c2),(1,p 0x6d525282689a314824418820c2),(3,p 0xaa64a5044d2c529018c6)] ?_
  decide +kernel

theorem step6425 : Forces 14 118 9 [1,7,0,6,0,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13549⟩, True.intro⟩, step13550⟩, step13551⟩, step13552⟩, True.intro⟩, step13553⟩, step13554⟩, step13555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2822 : Forces 14 118 8 [1,7,0,6,0,0,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6425
  decide +kernel

theorem step2823 : Forces 14 118 8 [1,0,7,6,0,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(481,p 0x1b6db2d282a9a2394818a3162882),(288,p 0x1b6d529282689e314814a3122082),(385,p 0xdb6a94941344f18a4122082),(288,p 0xdaaa9294113cd14a4122082),(96,p 0x36aa64a5044f18a50e1882)] ?_
  decide +kernel

theorem step2824 : Forces 14 118 8 [1,0,0,6,7,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 10003 [(44,p 0x1b6db35282a992628831079a3082),(233,p 0x1b6db2d282a99062883106962882),(407,p 0x1b6db2d282a99062873106962882),(73,p 0x1b6db29282689062873106962882),(160,p 0x1b6d729282689062873105962882),(73,p 0x1b6d729282688e62873105962882),(102,p 0x36aa64a5044631848a1082),(58,p 0x356b12949118c60a1082),(102,p 0x356b12948f18c60a1082)] ?_
  decide +kernel

theorem step2825 : Forces 14 118 8 [1,0,0,6,0,7,0,4,0,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x1b6db35282a49cc4c829069a3082),(416,p 0x1b6d529282649cc3c62904922082),(417,p 0x1b6d525282641cc3462904922082)] ?_
  decide +kernel

theorem step2826 : Forces 14 118 8 [1,0,0,6,0,0,7,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(571,p 0x1b6db2d281493934482905962882),(286,p 0x1b6d529281293913c62905922082),(286,p 0x1b6d529281293913c62904922082),(286,p 0x1b55325281293912c529048e1882)] ?_
  decide +kernel

theorem step2827 : Forces 14 118 8 [1,0,0,6,0,0,0,4,7,0,0,2,3] [] Required := by
  refine priced 10000 [(310,p 0x1b6cd5246a905534c82906962882),(310,p 0x1b6cd5246a905534472906962882),(233,p 0x1b64a52452904d13462904922082),(387,p 0xdaa52924d13462904922082),(78,p 0x1ab58f34529438a1082)] ?_
  decide +kernel

theorem step2828 : Forces 14 118 8 [1,0,0,6,0,0,0,4,0,7,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a365a505534472906962882),(1,p 0x1b356a2a52504d13c62904922082)] ?_
  decide +kernel

theorem step2829 : Forces 14 118 8 [1,0,0,6,0,0,0,4,0,0,7,2,3] [] Required := by
  refine priced 9999 [(395,p 0xdb66a505534482906962882),(131,p 0xdb66a504d34472906962882),(527,p 0xda64a5045134529048e1882),(394,p 0xba64a5044f34529048e1882),(395,p 0x2a992941134529438a1082),(395,p 0x12948f34529438a1082),(263,p 0x4a5234529438a1082)] ?_
  decide +kernel

theorem step1423 : Forces 14 118 7 [1,0,0,6,0,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step2821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2822⟩, step2823⟩, True.intro⟩, step2824⟩, step2825⟩, step2826⟩, True.intro⟩, step2827⟩, step2828⟩, step2829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2830 : Forces 14 118 8 [1,0,0,0,6,0,0,4,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5055320c51e6962882),(2,p 0x36daa52504d11cc51a4922082),(2,p 0x36aa64a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
