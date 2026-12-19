import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38681 : Forces 14 118 11 [1,7,6,0,0,4,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step38682 : Forces 14 118 11 [1,7,6,10,0,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xdb2a94941120e61a3148),(1,p 0xdaaa92941120e61a3148),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step38683 : Forces 14 118 11 [1,7,6,0,10,4,0,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step38684 : Forces 14 118 11 [1,7,6,0,0,4,10,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step73575 : Forces 14 118 12 [1,7,6,0,0,4,0,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step73576 : Forces 14 118 12 [1,7,6,11,0,4,0,9,10,0,0,3,2] [] Required := by
  refine priced 10002 [(323,p 0x36d9aa48b520992730f18a40c51862883142),(322,p 0xdb6529229482241cc3462902946),(1613,p 0x36a94a49120e61a2948)] ?_
  decide +kernel

theorem step120923 : Forces 14 118 13 [1,7,6,0,11,4,0,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step120924 : Forces 14 118 13 [1,7,6,12,11,4,0,9,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step120925 : Forces 14 118 13 [1,7,6,0,11,4,12,9,10,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xdb66a922d4814a38a51878e41862083102),(2,p 0x1b54a5242108)] ?_
  decide +kernel

theorem step184095 : Forces 14 118 17 [1,7,6,0,11,4,0,9,10,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step184096 : Forces 14 118 17 [1,7,6,16,11,4,0,9,10,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step184097 : Forces 14 118 17 [1,7,6,0,11,4,16,9,10,12,0,3,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step184098 : Forces 14 118 17 [1,7,6,0,11,4,0,9,10,12,16,3,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step179176 : Forces 14 118 16 [1,7,6,0,11,4,0,9,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step184095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184096⟩, True.intro⟩, True.intro⟩, step184097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170612 : Forces 14 118 15 [1,7,6,0,11,4,0,9,10,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step179176
  decide +kernel

theorem step154556 : Forces 14 118 14 [1,7,6,0,11,4,0,9,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170612
  decide +kernel

theorem step120926 : Forces 14 118 13 [1,7,6,0,11,4,0,9,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154556
  decide +kernel

theorem step120927 : Forces 14 118 13 [1,7,6,0,11,4,0,9,10,0,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step73577 : Forces 14 118 12 [1,7,6,0,11,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step120923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120924⟩, True.intro⟩, True.intro⟩, step120925⟩, True.intro⟩, True.intro⟩, step120926⟩, step120927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73578 : Forces 14 118 12 [1,7,6,0,0,4,11,9,10,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdae529229481e68841842082102),(1,p 0x1b54a5247922106),(1,p 0x1b54a5246922106),(2,p 0x5294)] ?_
  decide +kernel

theorem step120928 : Forces 14 118 13 [1,7,6,0,0,4,0,9,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step179177 : Forces 14 118 16 [1,7,6,12,0,4,0,9,10,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step179178 : Forces 14 118 16 [1,7,6,12,15,4,0,9,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step179179 : Forces 14 118 16 [1,7,6,12,0,4,15,9,10,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179180 : Forces 14 118 16 [1,7,6,12,0,4,0,9,10,11,15,3,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step170613 : Forces 14 118 15 [1,7,6,12,0,4,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step179177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179178⟩, True.intro⟩, step179179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154557 : Forces 14 118 14 [1,7,6,12,0,4,0,9,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170613
  decide +kernel

theorem step120929 : Forces 14 118 13 [1,7,6,12,0,4,0,9,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154557
  decide +kernel

theorem step179181 : Forces 14 118 16 [1,7,6,0,12,4,0,9,10,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step179182 : Forces 14 118 16 [1,7,6,15,12,4,0,9,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step179183 : Forces 14 118 16 [1,7,6,0,12,4,15,9,10,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179184 : Forces 14 118 16 [1,7,6,0,12,4,0,9,10,11,15,3,2] [] Required := by
  refine priced 10004 [(667,p 0xa94730839478c41862083102),(1333,p 0x3c73982108)] ?_
  decide +kernel

theorem step170614 : Forces 14 118 15 [1,7,6,0,12,4,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step179181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179182⟩, True.intro⟩, True.intro⟩, step179183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154558 : Forces 14 118 14 [1,7,6,0,12,4,0,9,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170614
  decide +kernel

theorem step120930 : Forces 14 118 13 [1,7,6,0,12,4,0,9,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154558
  decide +kernel

theorem step120931 : Forces 14 118 13 [1,7,6,0,0,4,12,9,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step120932 : Forces 14 118 13 [1,7,6,0,0,4,0,9,10,11,12,3,2] [] Required := by
  refine priced 10002 [(61,p 0x1528e62678e41862083102),(427,p 0x1524e62268c41852082902),(183,p 0x1324e62268c41852082902),(183,p 0x1320e62258a41842082102),(122,p 0x1320e61e58a41842082102),(609,p 0x4473986922106),(61,p 0x739c294a)] ?_
  decide +kernel

theorem step73579 : Forces 14 118 12 [1,7,6,0,0,4,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step120928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120929⟩, step120930⟩, True.intro⟩, step120931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73580 : Forces 14 118 12 [1,7,6,0,0,4,0,9,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38685 : Forces 14 118 11 [1,7,6,0,0,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step73575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73576⟩, step73577⟩, True.intro⟩, step73578⟩, True.intro⟩, True.intro⟩, step73579⟩, step73580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73581 : Forces 14 118 12 [1,7,6,0,0,4,0,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step73582 : Forces 14 118 12 [1,7,6,11,0,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51529282641cc3c62902946)] ?_
  decide +kernel

theorem step120933 : Forces 14 118 13 [1,7,6,0,11,4,0,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step120934 : Forces 14 118 13 [1,7,6,12,11,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step120935 : Forces 14 118 13 [1,7,6,0,11,4,12,9,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1250,p 0x366ad454a4a068a41842082102),(417,p 0xd9ab5152528162106),(3750,p 0x4a52)] ?_
  decide +kernel

theorem step184099 : Forces 14 118 17 [1,7,6,0,11,4,0,9,12,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step184100 : Forces 14 118 17 [1,7,6,16,11,4,0,9,12,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step184101 : Forces 14 118 17 [1,7,6,0,11,4,16,9,12,10,0,3,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step184102 : Forces 14 118 17 [1,7,6,0,11,4,0,9,12,10,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step179185 : Forces 14 118 16 [1,7,6,0,11,4,0,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step184099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184100⟩, True.intro⟩, True.intro⟩, step184101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170615 : Forces 14 118 15 [1,7,6,0,11,4,0,9,12,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step179185
  decide +kernel

theorem step154559 : Forces 14 118 14 [1,7,6,0,11,4,0,9,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170615
  decide +kernel

theorem step120936 : Forces 14 118 13 [1,7,6,0,11,4,0,9,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154559
  decide +kernel

theorem step120937 : Forces 14 118 13 [1,7,6,0,11,4,0,9,0,10,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step73583 : Forces 14 118 12 [1,7,6,0,11,4,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step120933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120934⟩, True.intro⟩, True.intro⟩, step120935⟩, True.intro⟩, step120936⟩, True.intro⟩, step120937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120938 : Forces 14 118 13 [1,7,6,0,0,4,11,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step120939 : Forces 14 118 13 [1,7,6,12,0,4,11,9,0,10,0,3,2] [] Required := by
  refine priced 5001 [(111,p 0x1b356a365250292714931120a40e51862883142),(667,p 0x1b356a2a525025271e3148),(444,p 0x4a52)] ?_
  decide +kernel

theorem step120940 : Forces 14 118 13 [1,7,6,0,12,4,11,9,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1250,p 0x366ad454a4a068a41842082102),(417,p 0xd9ab5152528162106),(3750,p 0x4a52)] ?_
  decide +kernel

theorem step120941 : Forces 14 118 13 [1,7,6,0,0,4,11,9,12,10,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0xd5ac6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step120942 : Forces 14 118 13 [1,7,6,0,0,4,11,9,0,10,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73584 : Forces 14 118 12 [1,7,6,0,0,4,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step120938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120939⟩, step120940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120941⟩, True.intro⟩, step120942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120943 : Forces 14 118 13 [1,7,6,0,0,4,0,9,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step179186 : Forces 14 118 16 [1,7,6,12,0,4,0,9,11,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step179187 : Forces 14 118 16 [1,7,6,12,15,4,0,9,11,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step184103 : Forces 14 118 17 [1,7,6,12,0,4,15,9,11,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step184104 : Forces 14 118 17 [1,7,6,12,16,4,15,9,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step184105 : Forces 14 118 17 [1,7,6,12,0,4,15,9,11,10,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step179188 : Forces 14 118 16 [1,7,6,12,0,4,15,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step184103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179189 : Forces 14 118 16 [1,7,6,12,0,4,0,9,11,10,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170616 : Forces 14 118 15 [1,7,6,12,0,4,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step179186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179187⟩, True.intro⟩, step179188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154560 : Forces 14 118 14 [1,7,6,12,0,4,0,9,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170616
  decide +kernel

theorem step120944 : Forces 14 118 13 [1,7,6,12,0,4,0,9,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154560
  decide +kernel

theorem step179190 : Forces 14 118 16 [1,7,6,0,12,4,0,9,11,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step179191 : Forces 14 118 16 [1,7,6,15,12,4,0,9,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step186048 : Forces 14 118 18 [1,7,6,0,12,4,15,9,11,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186049 : Forces 14 118 18 [1,7,6,17,12,4,15,9,11,10,0,3,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step186050 : Forces 14 118 18 [1,7,6,0,12,4,15,9,11,10,17,3,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step184106 : Forces 14 118 17 [1,7,6,0,12,4,15,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step186048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179192 : Forces 14 118 16 [1,7,6,0,12,4,15,9,11,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step184106
  decide +kernel

theorem step179193 : Forces 14 118 16 [1,7,6,0,12,4,0,9,11,10,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170617 : Forces 14 118 15 [1,7,6,0,12,4,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step179190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179191⟩, True.intro⟩, True.intro⟩, step179192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154561 : Forces 14 118 14 [1,7,6,0,12,4,0,9,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170617
  decide +kernel

theorem step120945 : Forces 14 118 13 [1,7,6,0,12,4,0,9,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154561
  decide +kernel

theorem step120946 : Forces 14 118 13 [1,7,6,0,0,4,12,9,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step120947 : Forces 14 118 13 [1,7,6,0,0,4,0,9,11,10,12,3,2] [] Required := by
  refine priced 10002 [(61,p 0x1528e62678e41862083102),(427,p 0x1524e62268c41852082902),(183,p 0x1324e62268c41852082902),(183,p 0x1320e62258a41842082102),(122,p 0x1320e61e58a41842082102),(609,p 0x4473986922106),(61,p 0x739c294a)] ?_
  decide +kernel

theorem step73585 : Forces 14 118 12 [1,7,6,0,0,4,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step120943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120944⟩, step120945⟩, True.intro⟩, step120946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73586 : Forces 14 118 12 [1,7,6,0,0,4,0,9,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38686 : Forces 14 118 11 [1,7,6,0,0,4,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step73581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73582⟩, step73583⟩, True.intro⟩, step73584⟩, True.intro⟩, step73585⟩, True.intro⟩, step73586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38687 : Forces 14 118 11 [1,7,6,0,0,4,0,9,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step20765 : Forces 14 118 10 [1,7,6,0,0,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38682⟩, step38683⟩, True.intro⟩, step38684⟩, True.intro⟩, step38685⟩, step38686⟩, step38687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38688 : Forces 14 118 11 [1,7,6,0,0,4,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step38689 : Forces 14 118 11 [1,7,6,10,0,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x6db35492aa9273111ca40e51862883142),(3,p 0xdaa52924d120e61a2948),(5,p 0x36a94a4933c7398314a)] ?_
  decide +kernel

theorem step38690 : Forces 14 118 11 [1,7,6,0,10,4,0,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step38691 : Forces 14 118 11 [1,7,6,0,0,4,10,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step73587 : Forces 14 118 12 [1,7,6,0,0,4,0,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step73588 : Forces 14 118 12 [1,7,6,11,0,4,0,10,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step120948 : Forces 14 118 13 [1,7,6,0,11,4,0,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step120949 : Forces 14 118 13 [1,7,6,12,11,4,0,10,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step120950 : Forces 14 118 13 [1,7,6,0,11,4,12,10,9,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xdb66a922d4814a38a51878e41862083102),(2,p 0x1b54a5242108)] ?_
  decide +kernel

theorem step184107 : Forces 14 118 17 [1,7,6,0,11,4,0,10,9,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step184108 : Forces 14 118 17 [1,7,6,16,11,4,0,10,9,12,0,3,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step184109 : Forces 14 118 17 [1,7,6,0,11,4,16,10,9,12,0,3,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step184110 : Forces 14 118 17 [1,7,6,0,11,4,0,10,9,12,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step179194 : Forces 14 118 16 [1,7,6,0,11,4,0,10,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step184107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184108⟩, True.intro⟩, True.intro⟩, step184109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170618 : Forces 14 118 15 [1,7,6,0,11,4,0,10,9,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step179194
  decide +kernel

theorem step154562 : Forces 14 118 14 [1,7,6,0,11,4,0,10,9,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170618
  decide +kernel

theorem step120951 : Forces 14 118 13 [1,7,6,0,11,4,0,10,9,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154562
  decide +kernel

theorem step120952 : Forces 14 118 13 [1,7,6,0,11,4,0,10,9,0,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step73589 : Forces 14 118 12 [1,7,6,0,11,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step120948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120949⟩, True.intro⟩, True.intro⟩, step120950⟩, True.intro⟩, True.intro⟩, step120951⟩, step120952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73590 : Forces 14 118 12 [1,7,6,0,0,4,11,10,9,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x1b54a5246922106),(3334,p 0x294a162108)] ?_
  decide +kernel

theorem step120953 : Forces 14 118 13 [1,7,6,0,0,4,0,10,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step179195 : Forces 14 118 16 [1,7,6,12,0,4,0,10,9,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step179196 : Forces 14 118 16 [1,7,6,12,15,4,0,10,9,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step179197 : Forces 14 118 16 [1,7,6,12,0,4,15,10,9,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179198 : Forces 14 118 16 [1,7,6,12,0,4,0,10,9,11,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170619 : Forces 14 118 15 [1,7,6,12,0,4,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step179195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179196⟩, True.intro⟩, step179197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154563 : Forces 14 118 14 [1,7,6,12,0,4,0,10,9,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170619
  decide +kernel

theorem step120954 : Forces 14 118 13 [1,7,6,12,0,4,0,10,9,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154563
  decide +kernel

theorem step179199 : Forces 14 118 16 [1,7,6,0,12,4,0,10,9,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step179200 : Forces 14 118 16 [1,7,6,15,12,4,0,10,9,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0a94730839439c8)] ?_
  decide +kernel

theorem step179201 : Forces 14 118 16 [1,7,6,0,12,4,15,10,9,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179202 : Forces 14 118 16 [1,7,6,0,12,4,0,10,9,11,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170620 : Forces 14 118 15 [1,7,6,0,12,4,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step179199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179200⟩, True.intro⟩, True.intro⟩, step179201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154564 : Forces 14 118 14 [1,7,6,0,12,4,0,10,9,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170620
  decide +kernel

theorem step120955 : Forces 14 118 13 [1,7,6,0,12,4,0,10,9,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154564
  decide +kernel

theorem step120956 : Forces 14 118 13 [1,7,6,0,0,4,12,10,9,11,0,3,2] [] Required := by
  refine priced 2 [(1,p 0xc5ac6922106)] ?_
  decide +kernel

theorem step120957 : Forces 14 118 13 [1,7,6,0,0,4,0,10,9,11,12,3,2] [] Required := by
  refine priced 10002 [(61,p 0x1528e62678e41862083102),(427,p 0x1524e62268c41852082902),(183,p 0x1324e62268c41852082902),(183,p 0x1320e62258a41842082102),(122,p 0x1320e61e58a41842082102),(609,p 0x4473986922106),(61,p 0x739c294a)] ?_
  decide +kernel

theorem step73591 : Forces 14 118 12 [1,7,6,0,0,4,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step120953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120954⟩, step120955⟩, True.intro⟩, step120956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73592 : Forces 14 118 12 [1,7,6,0,0,4,0,10,9,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38692 : Forces 14 118 11 [1,7,6,0,0,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step73587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73588⟩, step73589⟩, True.intro⟩, step73590⟩, True.intro⟩, True.intro⟩, step73591⟩, step73592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73593 : Forces 14 118 12 [1,7,6,0,0,4,0,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step73594 : Forces 14 118 12 [1,7,6,11,0,4,0,0,9,10,0,3,2] [] Required := by
  refine priced 10003 [(215,p 0x366ad435692aa9473111ca40e51862883142),(323,p 0x366ad435692a992730f18a40c51862883142),(1720,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step120958 : Forces 14 118 13 [1,7,6,0,11,4,0,0,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step120959 : Forces 14 118 13 [1,7,6,12,11,4,0,0,9,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step120960 : Forces 14 118 13 [1,7,6,0,11,4,12,0,9,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step184111 : Forces 14 118 17 [1,7,6,0,11,4,0,12,9,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step184112 : Forces 14 118 17 [1,7,6,16,11,4,0,12,9,10,0,3,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step184113 : Forces 14 118 17 [1,7,6,0,11,4,16,12,9,10,0,3,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step184114 : Forces 14 118 17 [1,7,6,0,11,4,0,12,9,10,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step179203 : Forces 14 118 16 [1,7,6,0,11,4,0,12,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step184111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184112⟩, True.intro⟩, True.intro⟩, step184113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170621 : Forces 14 118 15 [1,7,6,0,11,4,0,12,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step179203
  decide +kernel

theorem step154565 : Forces 14 118 14 [1,7,6,0,11,4,0,12,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170621
  decide +kernel

theorem step120961 : Forces 14 118 13 [1,7,6,0,11,4,0,12,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154565
  decide +kernel

theorem step120962 : Forces 14 118 13 [1,7,6,0,11,4,0,0,9,10,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step73595 : Forces 14 118 12 [1,7,6,0,11,4,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step120958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120959⟩, True.intro⟩, True.intro⟩, step120960⟩, step120961⟩, True.intro⟩, True.intro⟩, step120962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120963 : Forces 14 118 13 [1,7,6,0,0,4,11,0,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step120964 : Forces 14 118 13 [1,7,6,12,0,4,11,0,9,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b588420294a)] ?_
  decide +kernel

theorem step120965 : Forces 14 118 13 [1,7,6,0,12,4,11,0,9,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step120966 : Forces 14 118 13 [1,7,6,0,0,4,11,12,9,10,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0xd5ac6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step120967 : Forces 14 118 13 [1,7,6,0,0,4,11,0,9,10,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73596 : Forces 14 118 12 [1,7,6,0,0,4,11,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step120963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120964⟩, step120965⟩, True.intro⟩, True.intro⟩, step120966⟩, True.intro⟩, True.intro⟩, step120967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120968 : Forces 14 118 13 [1,7,6,0,0,4,0,11,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step179204 : Forces 14 118 16 [1,7,6,12,0,4,0,11,9,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step179205 : Forces 14 118 16 [1,7,6,12,15,4,0,11,9,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step179206 : Forces 14 118 16 [1,7,6,12,0,4,15,11,9,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step179207 : Forces 14 118 16 [1,7,6,12,0,4,0,11,9,10,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170622 : Forces 14 118 15 [1,7,6,12,0,4,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step179204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179205⟩, True.intro⟩, step179206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154566 : Forces 14 118 14 [1,7,6,12,0,4,0,11,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170622
  decide +kernel

theorem step120969 : Forces 14 118 13 [1,7,6,12,0,4,0,11,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154566
  decide +kernel

theorem step179208 : Forces 14 118 16 [1,7,6,0,12,4,0,11,9,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step179209 : Forces 14 118 16 [1,7,6,15,12,4,0,11,9,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step179210 : Forces 14 118 16 [1,7,6,0,12,4,15,11,9,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step179211 : Forces 14 118 16 [1,7,6,0,12,4,0,11,9,10,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170623 : Forces 14 118 15 [1,7,6,0,12,4,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step179208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179209⟩, True.intro⟩, True.intro⟩, step179210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154567 : Forces 14 118 14 [1,7,6,0,12,4,0,11,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170623
  decide +kernel

theorem step120970 : Forces 14 118 13 [1,7,6,0,12,4,0,11,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154567
  decide +kernel

theorem step179212 : Forces 14 118 16 [1,7,6,0,0,4,12,11,9,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step186051 : Forces 14 118 18 [1,7,6,15,0,4,12,11,9,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step186052 : Forces 14 118 18 [1,7,6,15,17,4,12,11,9,10,0,3,2] [] Required := by
  refine collision 2 6 6 10 42 ?_
  decide +kernel

theorem step186053 : Forces 14 118 18 [1,7,6,15,0,4,12,11,9,10,17,3,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step184115 : Forces 14 118 17 [1,7,6,15,0,4,12,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step186051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179213 : Forces 14 118 16 [1,7,6,15,0,4,12,11,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step184115
  decide +kernel

theorem step179214 : Forces 14 118 16 [1,7,6,0,15,4,12,11,9,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step179215 : Forces 14 118 16 [1,7,6,0,0,4,12,11,9,10,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170624 : Forces 14 118 15 [1,7,6,0,0,4,12,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step179212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179213⟩, step179214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154568 : Forces 14 118 14 [1,7,6,0,0,4,12,11,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170624
  decide +kernel

theorem step120971 : Forces 14 118 13 [1,7,6,0,0,4,12,11,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step154568
  decide +kernel

theorem step120972 : Forces 14 118 13 [1,7,6,0,0,4,0,11,9,10,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step73597 : Forces 14 118 12 [1,7,6,0,0,4,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step120968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120969⟩, step120970⟩, True.intro⟩, step120971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73598 : Forces 14 118 12 [1,7,6,0,0,4,0,0,9,10,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38693 : Forces 14 118 11 [1,7,6,0,0,4,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step73593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73594⟩, step73595⟩, True.intro⟩, step73596⟩, step73597⟩, True.intro⟩, True.intro⟩, step73598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38694 : Forces 14 118 11 [1,7,6,0,0,4,0,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step20766 : Forces 14 118 10 [1,7,6,0,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step38688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38689⟩, step38690⟩, True.intro⟩, step38691⟩, step38692⟩, True.intro⟩, step38693⟩, step38694⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
