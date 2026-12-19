import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4646 : Forces 14 118 8 [1,0,0,0,4,6,0,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc20e51e6962882),(2,p 0x36daaaa641cc1ce51a4922082),(2,p 0x1b5534d11ce61238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20532 : Forces 14 118 10 [1,7,0,0,4,6,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

theorem step20533 : Forces 14 118 10 [1,7,9,0,4,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0xdb6daea92730939478c41862083102),(715,p 0x6d54d13c73982108),(357,p 0xcaa9a239ce),(357,p 0x2a9a239ce),(714,p 0xa5284210)] ?_
  decide +kernel

theorem step20534 : Forces 14 118 10 [1,7,0,9,4,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xdb6daea92730839441c834518828c2),(1,p 0xdb6daa992730839439c834518828c2)] ?_
  decide +kernel

theorem step20535 : Forces 14 118 10 [1,7,0,0,4,6,9,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(448,p 0xdb6dae520e29061282913c618830c2),(149,p 0xdb6daa520e250612828f34518828c2),(746,p 0x36caa990838b1c318818c2),(150,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step72162 : Forces 14 118 12 [1,7,0,0,4,6,0,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step119222 : Forces 14 118 13 [1,7,11,0,4,6,0,9,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step119223 : Forces 14 118 13 [1,7,11,12,4,6,0,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step119224 : Forces 14 118 13 [1,7,11,0,4,6,12,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step153485 : Forces 14 118 14 [1,7,11,0,4,6,0,9,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step153486 : Forces 14 118 14 [1,7,11,13,4,6,0,9,12,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step153487 : Forces 14 118 14 [1,7,11,0,4,6,13,9,12,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step170084 : Forces 14 118 15 [1,7,11,0,4,6,0,9,12,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170085 : Forces 14 118 15 [1,7,11,14,4,6,0,9,12,13,0,3,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step170086 : Forces 14 118 15 [1,7,11,0,4,6,14,9,12,13,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x1b356a1ab48d5a088c41862083102),(1429,p 0x5ad6)] ?_
  decide +kernel

theorem step170087 : Forces 14 118 15 [1,7,11,0,4,6,0,9,12,13,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step153488 : Forces 14 118 14 [1,7,11,0,4,6,0,9,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step170084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170085⟩, True.intro⟩, True.intro⟩, step170086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153489 : Forces 14 118 14 [1,7,11,0,4,6,0,9,12,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step119225 : Forces 14 118 13 [1,7,11,0,4,6,0,9,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step153485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153486⟩, True.intro⟩, True.intro⟩, step153487⟩, True.intro⟩, True.intro⟩, step153488⟩, step153489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153490 : Forces 14 118 14 [1,7,11,0,4,6,0,9,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step153491 : Forces 14 118 14 [1,7,11,13,4,6,0,9,0,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153492 : Forces 14 118 14 [1,7,11,0,4,6,13,9,0,12,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step170088 : Forces 14 118 15 [1,7,11,0,4,6,0,9,13,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170089 : Forces 14 118 15 [1,7,11,14,4,6,0,9,13,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step170090 : Forces 14 118 15 [1,7,11,0,4,6,14,9,13,12,0,3,2] [] Required := by
  refine priced 15 [(1,p 0x1b356a1ab48d5a088e41862083102)] ?_
  decide +kernel

theorem step170091 : Forces 14 118 15 [1,7,11,0,4,6,0,9,13,12,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step153493 : Forces 14 118 14 [1,7,11,0,4,6,0,9,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step170088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170089⟩, True.intro⟩, True.intro⟩, step170090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153494 : Forces 14 118 14 [1,7,11,0,4,6,0,9,0,12,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step119226 : Forces 14 118 13 [1,7,11,0,4,6,0,9,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step153490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153491⟩, True.intro⟩, True.intro⟩, step153492⟩, True.intro⟩, step153493⟩, True.intro⟩, step153494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119227 : Forces 14 118 13 [1,7,11,0,4,6,0,9,0,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step72163 : Forces 14 118 12 [1,7,11,0,4,6,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step119222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119223⟩, True.intro⟩, True.intro⟩, step119224⟩, True.intro⟩, step119225⟩, step119226⟩, step119227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72164 : Forces 14 118 12 [1,7,0,11,4,6,0,9,0,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db6cb4a0a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step72165 : Forces 14 118 12 [1,7,0,0,4,6,11,9,0,0,0,3,2] [] Required := by
  refine priced 9997 [(282,p 0x6db6cd4a0524e29261492913c618830c2),(113,p 0x6db6cc4a0524e29261292913c618830c2),(735,p 0xdb2a92940d24318818c2),(565,p 0xdaaa92940b1c318818c2),(226,p 0xa52818c6)] ?_
  decide +kernel

theorem step72166 : Forces 14 118 12 [1,7,0,0,4,6,0,9,11,0,0,3,2] [] Required := by
  refine priced 10000 [(337,p 0x6db35491aa41528e61272913c618830c2),(337,p 0x6db35491aa41524e612729134618830c2),(113,p 0xd94a5111ce60e728b1c318818c2),(786,p 0xc94a50739c18c6)] ?_
  decide +kernel

theorem step119228 : Forces 14 118 13 [1,7,0,0,4,6,0,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step153495 : Forces 14 118 14 [1,7,12,0,4,6,0,9,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step153496 : Forces 14 118 14 [1,7,12,13,4,6,0,9,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153497 : Forces 14 118 14 [1,7,12,0,4,6,13,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step153498 : Forces 14 118 14 [1,7,12,0,4,6,0,9,13,11,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x1b356a1ab48d5a0a94730939488c41862083102),(715,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step170092 : Forces 14 118 15 [1,7,12,0,4,6,0,9,0,11,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step170093 : Forces 14 118 15 [1,7,12,14,4,6,0,9,0,11,13,3,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step170094 : Forces 14 118 15 [1,7,12,0,4,6,14,9,0,11,13,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step178902 : Forces 14 118 16 [1,7,12,0,4,6,0,9,14,11,13,3,2] [15] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step178903 : Forces 14 118 16 [1,7,12,15,4,6,0,9,14,11,13,3,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step178904 : Forces 14 118 16 [1,7,12,0,4,6,15,9,14,11,13,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step170095 : Forces 14 118 15 [1,7,12,0,4,6,0,9,14,11,13,3,2] [] Required := by
  refine splitGap ?_ step178902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178903⟩, True.intro⟩, True.intro⟩, step178904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153499 : Forces 14 118 14 [1,7,12,0,4,6,0,9,0,11,13,3,2] [] Required := by
  refine splitGap ?_ step170092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170093⟩, True.intro⟩, True.intro⟩, step170094⟩, True.intro⟩, step170095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119229 : Forces 14 118 13 [1,7,12,0,4,6,0,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step153495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153496⟩, True.intro⟩, True.intro⟩, step153497⟩, True.intro⟩, step153498⟩, True.intro⟩, step153499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119230 : Forces 14 118 13 [1,7,0,12,4,6,0,9,0,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x366ad46cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step119231 : Forces 14 118 13 [1,7,0,0,4,6,12,9,0,11,0,3,2] [] Required := by
  refine priced 10004 [(492,p 0x366ad46cd4a0524e29261492913c618830c2),(656,p 0x6cd5a8a92940d24318818c2),(163,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step119232 : Forces 14 118 13 [1,7,0,0,4,6,0,9,12,11,0,3,2] [] Required := by
  refine priced 14 [(1,p 0x366ad435691ab41528e614729134618830c2)] ?_
  decide +kernel

theorem step119233 : Forces 14 118 13 [1,7,0,0,4,6,0,9,0,11,12,3,2] [] Required := by
  refine priced 17 [(1,p 0xd9a941524e612729134618830c2),(1,p 0xa92941120e60e728d1c318818c2)] ?_
  decide +kernel

theorem step72167 : Forces 14 118 12 [1,7,0,0,4,6,0,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119229⟩, step119230⟩, True.intro⟩, True.intro⟩, step119231⟩, True.intro⟩, step119232⟩, True.intro⟩, step119233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72168 : Forces 14 118 12 [1,7,0,0,4,6,0,9,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step38138 : Forces 14 118 11 [1,7,0,0,4,6,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72163⟩, step72164⟩, True.intro⟩, True.intro⟩, step72165⟩, True.intro⟩, step72166⟩, step72167⟩, step72168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20536 : Forces 14 118 10 [1,7,0,0,4,6,0,9,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step38138
  decide +kernel

theorem step20537 : Forces 14 118 10 [1,7,0,0,4,6,0,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(333,p 0xdb66a926d524e612728f34618830c2),(334,p 0xdb66a925d524e612728f34618830c2),(666,p 0xdae52924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step72169 : Forces 14 118 12 [1,7,0,0,4,6,0,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step119234 : Forces 14 118 13 [1,7,11,0,4,6,0,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step119235 : Forces 14 118 13 [1,7,11,12,4,6,0,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step119236 : Forces 14 118 13 [1,7,11,0,4,6,12,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step153500 : Forces 14 118 14 [1,7,11,0,4,6,0,12,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step153501 : Forces 14 118 14 [1,7,11,13,4,6,0,12,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153502 : Forces 14 118 14 [1,7,11,0,4,6,13,12,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step170096 : Forces 14 118 15 [1,7,11,0,4,6,0,12,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170097 : Forces 14 118 15 [1,7,11,14,4,6,0,12,13,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step178905 : Forces 14 118 16 [1,7,11,0,4,6,14,12,13,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178906 : Forces 14 118 16 [1,7,11,15,4,6,14,12,13,9,0,3,2] [] Required := by
  refine collision 0 4 7 10 34 ?_
  decide +kernel

theorem step178907 : Forces 14 118 16 [1,7,11,0,4,6,14,12,13,9,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step170098 : Forces 14 118 15 [1,7,11,0,4,6,14,12,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step178905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170099 : Forces 14 118 15 [1,7,11,0,4,6,0,12,13,9,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step153503 : Forces 14 118 14 [1,7,11,0,4,6,0,12,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170097⟩, True.intro⟩, True.intro⟩, step170098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153504 : Forces 14 118 14 [1,7,11,0,4,6,0,12,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step119237 : Forces 14 118 13 [1,7,11,0,4,6,0,12,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step153500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153501⟩, True.intro⟩, True.intro⟩, step153502⟩, True.intro⟩, step153503⟩, True.intro⟩, step153504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153505 : Forces 14 118 14 [1,7,11,0,4,6,0,0,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step153506 : Forces 14 118 14 [1,7,11,13,4,6,0,0,12,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step153507 : Forces 14 118 14 [1,7,11,0,4,6,13,0,12,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step170100 : Forces 14 118 15 [1,7,11,0,4,6,0,13,12,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170101 : Forces 14 118 15 [1,7,11,14,4,6,0,13,12,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step178908 : Forces 14 118 16 [1,7,11,0,4,6,14,13,12,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178909 : Forces 14 118 16 [1,7,11,15,4,6,14,13,12,9,0,3,2] [] Required := by
  refine collision 0 4 7 10 34 ?_
  decide +kernel

theorem step178910 : Forces 14 118 16 [1,7,11,0,4,6,14,13,12,9,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step170102 : Forces 14 118 15 [1,7,11,0,4,6,14,13,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step178908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170103 : Forces 14 118 15 [1,7,11,0,4,6,0,13,12,9,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step153508 : Forces 14 118 14 [1,7,11,0,4,6,0,13,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step170100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170101⟩, True.intro⟩, True.intro⟩, step170102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153509 : Forces 14 118 14 [1,7,11,0,4,6,0,0,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step119238 : Forces 14 118 13 [1,7,11,0,4,6,0,0,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step153505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153506⟩, True.intro⟩, True.intro⟩, step153507⟩, step153508⟩, True.intro⟩, True.intro⟩, step153509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119239 : Forces 14 118 13 [1,7,11,0,4,6,0,0,0,9,12,3,2] [] Required := by
  refine priced 10002 [(244,p 0xdb6a92730939478c41862083102),(488,p 0xdaa992730839478c41852082902),(731,p 0xaa688e73073942908)] ?_
  decide +kernel

theorem step72170 : Forces 14 118 12 [1,7,11,0,4,6,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step119234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119235⟩, True.intro⟩, True.intro⟩, step119236⟩, step119237⟩, step119238⟩, True.intro⟩, step119239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72171 : Forces 14 118 12 [1,7,0,11,4,6,0,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8daea92730839439c834518828c2),(185,p 0x6cd5a8caa990730839439c834518828c2),(185,p 0x366ad455344839839ca24318818c2)] ?_
  decide +kernel

theorem step72172 : Forces 14 118 12 [1,7,0,0,4,6,11,0,0,9,0,3,2] [] Required := by
  refine priced 9999 [(317,p 0x6cd5a8db6520e29061482913c618830c2),(159,p 0x6cd5a8daa520e250612828f34618830c2),(794,p 0x366ad4553210710830d24318818c2),(159,p 0x4c842018c6),(634,p 0x94a418c6)] ?_
  decide +kernel

theorem step119240 : Forces 14 118 13 [1,7,0,0,4,6,0,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step153510 : Forces 14 118 14 [1,7,12,0,4,6,0,11,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step153511 : Forces 14 118 14 [1,7,12,13,4,6,0,11,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153512 : Forces 14 118 14 [1,7,12,0,4,6,13,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step170104 : Forces 14 118 15 [1,7,12,0,4,6,0,11,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170105 : Forces 14 118 15 [1,7,12,14,4,6,0,11,13,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 33 ?_
  decide +kernel

theorem step170106 : Forces 14 118 15 [1,7,12,0,4,6,14,11,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step170107 : Forces 14 118 15 [1,7,12,0,4,6,0,11,13,9,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step153513 : Forces 14 118 14 [1,7,12,0,4,6,0,11,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170105⟩, True.intro⟩, True.intro⟩, step170106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153514 : Forces 14 118 14 [1,7,12,0,4,6,0,11,0,9,13,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x1525282239cc1ce51a2906),(833,p 0x5494a088e73073942908)] ?_
  decide +kernel

theorem step119241 : Forces 14 118 13 [1,7,12,0,4,6,0,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step153510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153511⟩, True.intro⟩, True.intro⟩, step153512⟩, True.intro⟩, step153513⟩, True.intro⟩, step153514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119242 : Forces 14 118 13 [1,7,0,12,4,6,0,11,0,9,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x366ad46cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step119243 : Forces 14 118 13 [1,7,0,0,4,6,12,11,0,9,0,3,2] [] Required := by
  refine priced 10004 [(492,p 0x366ad46cd4a0524e29261492913c618830c2),(656,p 0x6cd5a8a92940d24318818c2),(163,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step119244 : Forces 14 118 13 [1,7,0,0,4,6,0,11,12,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step119245 : Forces 14 118 13 [1,7,0,0,4,6,0,11,0,9,12,3,2] [] Required := by
  refine priced 17 [(1,p 0xd9a941524e612729134618830c2),(1,p 0xa92941120e60e728d1c318818c2)] ?_
  decide +kernel

theorem step72173 : Forces 14 118 12 [1,7,0,0,4,6,0,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step119240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119241⟩, step119242⟩, True.intro⟩, True.intro⟩, step119243⟩, True.intro⟩, step119244⟩, True.intro⟩, step119245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119246 : Forces 14 118 13 [1,7,0,0,4,6,0,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step119247 : Forces 14 118 13 [1,7,12,0,4,6,0,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step119248 : Forces 14 118 13 [1,7,0,12,4,6,0,0,11,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step119249 : Forces 14 118 13 [1,7,0,0,4,6,12,0,11,9,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad4356936520e29061282913c618830c2),(555,p 0x6cd5a8990838d1c318818c2)] ?_
  decide +kernel

theorem step119250 : Forces 14 118 13 [1,7,0,0,4,6,0,12,11,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step119251 : Forces 14 118 13 [1,7,0,0,4,6,0,0,11,9,12,3,2] [] Required := by
  refine priced 10002 [(465,p 0x6d524e612728f34618830c2),(233,p 0x55324e610728f34518828c2),(697,p 0x4d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step72174 : Forces 14 118 12 [1,7,0,0,4,6,0,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step119246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119247⟩, step119248⟩, True.intro⟩, True.intro⟩, step119249⟩, step119250⟩, True.intro⟩, True.intro⟩, step119251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72175 : Forces 14 118 12 [1,7,0,0,4,6,0,0,0,9,11,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6d524e612728f34618830c2),(1,p 0x154d120e60e728d2c318818c2),(1,p 0x154d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step38139 : Forces 14 118 11 [1,7,0,0,4,6,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72170⟩, step72171⟩, True.intro⟩, True.intro⟩, step72172⟩, step72173⟩, step72174⟩, True.intro⟩, step72175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20538 : Forces 14 118 10 [1,7,0,0,4,6,0,0,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step38139
  decide +kernel

theorem step20539 : Forces 14 118 10 [1,7,0,0,4,6,0,0,0,0,9,3,2] [] Required := by
  refine priced 10004 [(345,p 0x6db6d524e612728f34618830c2),(345,p 0x6db55320e610728f34518828c2),(1724,p 0x55344f1ce61218c6),(689,p 0x154c842018c6)] ?_
  decide +kernel

theorem step10902 : Forces 14 118 9 [1,7,0,0,4,6,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20533⟩, step20534⟩, True.intro⟩, True.intro⟩, step20535⟩, step20536⟩, step20537⟩, step20538⟩, step20539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4647 : Forces 14 118 8 [1,7,0,0,4,6,0,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step10902
  decide +kernel

theorem step10903 : Forces 14 118 9 [1,0,7,0,4,6,0,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f1883162882),(2,p 0x1b6d555320e60e728d1083122082),(2,p 0x36aa69a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10904 : Forces 14 118 9 [1,8,7,0,4,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0xdb6daa992730939478c41862083102),(290,p 0xdb6daa990730839468c41852082902),(145,p 0xdb6aaa990730839468c41852082902),(2608,p 0xbaa9a239ce),(435,p 0x4210)] ?_
  decide +kernel

theorem step10905 : Forces 14 118 9 [1,0,7,8,4,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6d754939841ca1ce4162882),(2,p 0x36daaaa641cc1ce5122082),(2,p 0x1b5534d11ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10906 : Forces 14 118 9 [1,0,7,0,4,6,8,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step10907 : Forces 14 118 9 [1,0,7,0,4,6,0,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(248,p 0xdb6d9a941528e61472911c831a3082),(133,p 0xdb6d9a941524e61272911c831a3082),(83,p 0xdb6d9a941524e612728f18831a3082),(132,p 0xdb6d98941524e612728f18831a3082),(298,p 0xdb6a92941120e610728d14830e1882),(397,p 0xdaa4a521ce70e1882),(630,p 0xa1082)] ?_
  decide +kernel

theorem step10908 : Forces 14 118 9 [1,0,7,0,4,6,0,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0xdb66a9265524e612728f1c831a3082),(384,p 0xdb66a9255524e612728d1883162882),(769,p 0x1b54a52499e39cc10840e1882)] ?_
  decide +kernel

theorem step10909 : Forces 14 118 9 [1,0,7,0,4,6,0,0,0,8,0,3,2] [] Required := by
  refine priced 10003 [(493,p 0xd9ab51b6d528e612728f1c831a3082),(73,p 0xd9ab51b55320e610728d1883162882),(474,p 0xd9ab5154d120e60e728d14830e1882),(18,p 0x16b59344f1ce60e1882),(566,p 0x5ad64d11ce70e1882),(18,p 0x4d11ce70e1882),(92,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step10910 : Forces 14 118 9 [1,0,7,0,4,6,0,0,0,0,8,3,2] [] Required := by
  refine priced 10001 [(144,p 0x6db6d524e612728f18831a3082),(337,p 0x6db5d524e610728f1883162882),(144,p 0x6db5d324e610728f1883162882),(433,p 0x6d54d11ce60e728d14830e1882),(673,p 0xaa69a239cc10840e1882),(144,p 0x55321080a1082)] ?_
  decide +kernel

theorem step4648 : Forces 14 118 8 [1,0,7,0,4,6,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10904⟩, True.intro⟩, step10905⟩, True.intro⟩, True.intro⟩, step10906⟩, step10907⟩, step10908⟩, step10909⟩, step10910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4649 : Forces 14 118 8 [1,0,0,7,4,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(81,p 0x1b6db5d524e610728839069a3082),(732,p 0x1b6db5d524e61072873906962882),(81,p 0x1b6d955320e61072873906962882),(244,p 0x6d54d344739838e1882),(163,p 0x36529444739c38a1082)] ?_
  decide +kernel

theorem step4650 : Forces 14 118 8 [1,0,0,0,4,6,7,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(288,p 0x1b6db54a41c520c25052279a3082),(168,p 0x1b6db54a41c520c25051e6962882),(288,p 0x1b6db54941c4a0c25051e6962882),(7,p 0x1b6d54c841c420c21051a48e1882),(204,p 0x1b6d54c841c420c21051a38e1882),(7,p 0x6db55121071a38e1882),(997,p 0x6554c842038a1082),(35,p 0x14a50842038a1082),(267,p 0x294a0a1082)] ?_
  decide +kernel

theorem step4651 : Forces 14 118 8 [1,0,0,0,4,6,0,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(134,p 0x1b6db35282a51cc24e52279a3082),(470,p 0x1b6db35282a49cc24e52269a3082),(336,p 0x1b6d525282241cc20e51a48e1882),(67,p 0xdaa99294111ce61238e1882),(268,p 0x32a92948739c38a1082),(806,p 0x38a1082)] ?_
  decide +kernel

theorem step4652 : Forces 14 118 8 [1,0,0,0,4,6,0,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x1b6cd524daa49cc24e51e69a3082),(208,p 0x1b6cd524aa649cc24e51e6962882),(208,p 0x1b6cd524aa649cc24e51e6922082),(417,p 0x1b54a52499e39cc1ce51238e1882)] ?_
  decide +kernel

theorem step4653 : Forces 14 118 8 [1,0,0,0,4,6,0,0,0,7,0,3,2] [] Required := by
  refine priced 10003 [(222,p 0x1b356a36daa51cc24e52279a3082),(222,p 0x1b356a36caa49cc24e51e69a3082),(223,p 0x1b356a36baa49cc20e51e69a3082),(444,p 0x1b356a2a9a239cc1ce51638e1882),(445,p 0x44739c38a1082)] ?_
  decide +kernel

theorem step4654 : Forces 14 118 8 [1,0,0,0,4,6,0,0,0,0,7,3,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step2058 : Forces 14 118 7 [1,0,0,0,4,6,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4647⟩, step4648⟩, step4649⟩, True.intro⟩, True.intro⟩, step4650⟩, step4651⟩, step4652⟩, step4653⟩, step4654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4655 : Forces 14 118 8 [1,0,0,0,4,0,6,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94839320c51e6962882),(2,p 0x36daaa9283911cc51a4922082),(2,p 0x36aa6990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20540 : Forces 14 118 10 [1,7,0,0,4,0,6,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step38140 : Forces 14 118 11 [1,7,9,0,4,0,6,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step38141 : Forces 14 118 11 [1,7,9,10,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step38142 : Forces 14 118 11 [1,7,9,0,4,10,6,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step38143 : Forces 14 118 11 [1,7,9,0,4,0,6,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step72176 : Forces 14 118 12 [1,7,9,0,4,0,6,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72177 : Forces 14 118 12 [1,7,9,11,4,0,6,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step72178 : Forces 14 118 12 [1,7,9,0,4,11,6,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step72179 : Forces 14 118 12 [1,7,9,0,4,0,6,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step119252 : Forces 14 118 13 [1,7,9,0,4,0,6,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119253 : Forces 14 118 13 [1,7,9,12,4,0,6,0,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step119254 : Forces 14 118 13 [1,7,9,0,4,12,6,0,10,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153515 : Forces 14 118 14 [1,7,9,0,4,0,6,12,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153516 : Forces 14 118 14 [1,7,9,13,4,0,6,12,10,11,0,3,2] [] Required := by
  refine collision 1 5 7 10 33 ?_
  decide +kernel

theorem step153517 : Forces 14 118 14 [1,7,9,0,4,13,6,12,10,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step153518 : Forces 14 118 14 [1,7,9,0,4,0,6,12,10,11,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119255 : Forces 14 118 13 [1,7,9,0,4,0,6,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step153515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153516⟩, True.intro⟩, step153517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119256 : Forces 14 118 13 [1,7,9,0,4,0,6,0,10,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72180 : Forces 14 118 12 [1,7,9,0,4,0,6,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step119252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119253⟩, True.intro⟩, step119254⟩, True.intro⟩, step119255⟩, True.intro⟩, True.intro⟩, step119256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72181 : Forces 14 118 12 [1,7,9,0,4,0,6,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38144 : Forces 14 118 11 [1,7,9,0,4,0,6,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72177⟩, True.intro⟩, step72178⟩, True.intro⟩, step72179⟩, True.intro⟩, step72180⟩, step72181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72182 : Forces 14 118 12 [1,7,9,0,4,0,6,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72183 : Forces 14 118 12 [1,7,9,11,4,0,6,0,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step72184 : Forces 14 118 12 [1,7,9,0,4,11,6,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step72185 : Forces 14 118 12 [1,7,9,0,4,0,6,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step119257 : Forces 14 118 13 [1,7,9,0,4,0,6,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119258 : Forces 14 118 13 [1,7,9,12,4,0,6,0,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step119259 : Forces 14 118 13 [1,7,9,0,4,12,6,0,11,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153519 : Forces 14 118 14 [1,7,9,0,4,0,6,12,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153520 : Forces 14 118 14 [1,7,9,13,4,0,6,12,11,10,0,3,2] [] Required := by
  refine collision 1 5 7 10 33 ?_
  decide +kernel

theorem step153521 : Forces 14 118 14 [1,7,9,0,4,13,6,12,11,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step153522 : Forces 14 118 14 [1,7,9,0,4,0,6,12,11,10,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119260 : Forces 14 118 13 [1,7,9,0,4,0,6,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step153519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153520⟩, True.intro⟩, step153521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119261 : Forces 14 118 13 [1,7,9,0,4,0,6,0,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72186 : Forces 14 118 12 [1,7,9,0,4,0,6,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step119257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119258⟩, True.intro⟩, step119259⟩, True.intro⟩, step119260⟩, True.intro⟩, True.intro⟩, step119261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72187 : Forces 14 118 12 [1,7,9,0,4,0,6,0,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38145 : Forces 14 118 11 [1,7,9,0,4,0,6,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72183⟩, True.intro⟩, step72184⟩, True.intro⟩, step72185⟩, step72186⟩, True.intro⟩, step72187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72188 : Forces 14 118 12 [1,7,9,0,4,0,6,0,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c831478c41852082902),(2,p 0x36aaa4a0e44731468841842082102),(2,p 0x2a9a6420e3c63142108)] ?_
  decide +kernel

theorem step72189 : Forces 14 118 12 [1,7,9,11,4,0,6,0,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step72190 : Forces 14 118 12 [1,7,9,0,4,11,6,0,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step72191 : Forces 14 118 12 [1,7,9,0,4,0,6,11,0,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step119262 : Forces 14 118 13 [1,7,9,0,4,0,6,0,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step119263 : Forces 14 118 13 [1,7,9,12,4,0,6,0,11,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step119264 : Forces 14 118 13 [1,7,9,0,4,12,6,0,11,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step119265 : Forces 14 118 13 [1,7,9,0,4,0,6,12,11,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step119266 : Forces 14 118 13 [1,7,9,0,4,0,6,0,11,12,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x2a520e44831468a41852082902),(834,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step72192 : Forces 14 118 12 [1,7,9,0,4,0,6,0,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step119262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119263⟩, True.intro⟩, step119264⟩, True.intro⟩, step119265⟩, True.intro⟩, step119266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72193 : Forces 14 118 12 [1,7,9,0,4,0,6,0,0,11,10,3,2] [] Required := by
  refine priced 10002 [(323,p 0xdaa520e44831468a41852082902),(645,p 0x55325071e398a2c520c2104),(645,p 0x2a992838f1cc5162106),(645,p 0x2a990838f1cc5162106)] ?_
  decide +kernel

theorem step38146 : Forces 14 118 11 [1,7,9,0,4,0,6,0,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step72188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72189⟩, True.intro⟩, step72190⟩, True.intro⟩, step72191⟩, step72192⟩, step72193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20541 : Forces 14 118 10 [1,7,9,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38141⟩, True.intro⟩, step38142⟩, True.intro⟩, step38143⟩, step38144⟩, step38145⟩, step38146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20542 : Forces 14 118 10 [1,7,0,9,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xdb6dae520e4c8314418834518828c2),(527,p 0xdb6caa4a0e44831439882c518828c2),(526,p 0x2d6b264210)] ?_
  decide +kernel

theorem step20543 : Forces 14 118 10 [1,7,0,0,4,9,6,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(735,p 0xdb6daa520e250612828f34518828c2),(221,p 0xdb6aa64a0e210610828d24318818c2),(147,p 0x36baa990838b1c318818c2),(147,p 0x36baa890838b1c318818c2),(147,p 0x36aa6890838b1c318818c2),(147,p 0x36aa689083891c318818c2)] ?_
  decide +kernel

end Pure14L118
