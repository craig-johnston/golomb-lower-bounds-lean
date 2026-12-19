import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10695 : Forces 14 118 9 [1,0,4,0,0,0,0,6,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f1883162882),(2,p 0x1b356a2a52504d13cd1083122082),(2,p 0xd5ac99294113cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10696 : Forces 14 118 9 [1,8,4,0,0,0,0,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282689e58a41842082102),(1666,p 0x25291a294a)] ?_
  decide +kernel

theorem step10697 : Forces 14 118 9 [1,0,4,8,0,0,0,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(323,p 0xd9ab51b2d282a9a2394818a3162882),(322,p 0xd9ab51729282a99e314818a3162882),(161,p 0xd9ab51529282689e314814a3122082),(323,p 0x6cd5a8a94941344f18a4122082),(161,p 0x6cd5a8a94941344d14a4122082),(162,p 0x6cb5a8a9494113cd14a4122082)] ?_
  decide +kernel

theorem step20148 : Forces 14 118 10 [1,0,4,0,8,0,0,6,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70310 : Forces 14 118 12 [1,9,4,0,8,0,0,6,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step70311 : Forces 14 118 12 [1,9,4,11,8,0,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step116742 : Forces 14 118 13 [1,9,4,0,8,11,0,6,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116743 : Forces 14 118 13 [1,9,4,12,8,11,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step178388 : Forces 14 118 16 [1,9,4,0,8,11,12,6,0,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178389 : Forces 14 118 16 [1,9,4,15,8,11,12,6,0,7,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step183707 : Forces 14 118 17 [1,9,4,0,8,11,12,6,15,7,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183708 : Forces 14 118 17 [1,9,4,16,8,11,12,6,15,7,0,3,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step183709 : Forces 14 118 17 [1,9,4,0,8,11,12,6,15,7,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178390 : Forces 14 118 16 [1,9,4,0,8,11,12,6,15,7,0,3,2] [] Required := by
  refine splitGap ?_ step183707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178391 : Forces 14 118 16 [1,9,4,0,8,11,12,6,0,7,15,3,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step169324 : Forces 14 118 15 [1,9,4,0,8,11,12,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step178388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178390⟩, True.intro⟩, step178391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151970 : Forces 14 118 14 [1,9,4,0,8,11,12,6,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169324
  decide +kernel

theorem step116744 : Forces 14 118 13 [1,9,4,0,8,11,12,6,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151970
  decide +kernel

theorem step116745 : Forces 14 118 13 [1,9,4,0,8,11,0,6,12,7,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step116746 : Forces 14 118 13 [1,9,4,0,8,11,0,6,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step70312 : Forces 14 118 12 [1,9,4,0,8,11,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step116742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116743⟩, True.intro⟩, True.intro⟩, step116744⟩, True.intro⟩, step116745⟩, True.intro⟩, step116746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70313 : Forces 14 118 12 [1,9,4,0,8,0,11,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step70314 : Forces 14 118 12 [1,9,4,0,8,0,0,6,11,7,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad4356918b4154c931478c41852082902),(476,p 0x366ad4356916b4154c831468c41852082902),(477,p 0x1e318c)] ?_
  decide +kernel

theorem step70315 : Forces 14 118 12 [1,9,4,0,8,0,0,6,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37346 : Forces 14 118 11 [1,9,4,0,8,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step70310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70311⟩, True.intro⟩, step70312⟩, step70313⟩, True.intro⟩, step70314⟩, True.intro⟩, step70315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20149 : Forces 14 118 10 [1,9,4,0,8,0,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37346
  decide +kernel

theorem step20150 : Forces 14 118 10 [1,0,4,9,8,0,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37347 : Forces 14 118 11 [1,0,4,0,8,9,0,6,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116747 : Forces 14 118 13 [1,10,4,0,8,9,0,6,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116748 : Forces 14 118 13 [1,10,4,12,8,9,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step151971 : Forces 14 118 14 [1,10,4,0,8,9,12,6,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151972 : Forces 14 118 14 [1,10,4,13,8,9,12,6,0,7,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step151973 : Forces 14 118 14 [1,10,4,0,8,9,12,6,13,7,0,3,2] [] Required := by
  refine priced 10003 [(755,p 0x1b356a1ab48d5a078c41862083102),(188,p 0x6cb5a82108),(189,p 0x5ad6)] ?_
  decide +kernel

theorem step151974 : Forces 14 118 14 [1,10,4,0,8,9,12,6,0,7,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step116749 : Forces 14 118 13 [1,10,4,0,8,9,12,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151973⟩, True.intro⟩, step151974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116750 : Forces 14 118 13 [1,10,4,0,8,9,0,6,12,7,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step116751 : Forces 14 118 13 [1,10,4,0,8,9,0,6,0,7,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step70316 : Forces 14 118 12 [1,10,4,0,8,9,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step116747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116748⟩, True.intro⟩, True.intro⟩, step116749⟩, True.intro⟩, step116750⟩, True.intro⟩, step116751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37348 : Forces 14 118 11 [1,10,4,0,8,9,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70316
  decide +kernel

theorem step37349 : Forces 14 118 11 [1,0,4,10,8,9,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37350 : Forces 14 118 11 [1,0,4,0,8,9,10,6,0,7,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37351 : Forces 14 118 11 [1,0,4,0,8,9,0,6,10,7,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step37352 : Forces 14 118 11 [1,0,4,0,8,9,0,6,0,7,10,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step20151 : Forces 14 118 10 [1,0,4,0,8,9,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step37347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37348⟩, True.intro⟩, step37349⟩, True.intro⟩, True.intro⟩, step37350⟩, True.intro⟩, step37351⟩, True.intro⟩, step37352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20152 : Forces 14 118 10 [1,0,4,0,8,0,9,6,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step20153 : Forces 14 118 10 [1,0,4,0,8,0,0,6,9,7,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step20154 : Forces 14 118 10 [1,0,4,0,8,0,0,6,0,7,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282aa92628f1c831a3082),(31,p 0x1b2d282aa92628f1c831a3082),(427,p 0x1b29282a990628d1883162882),(183,p 0x19292826990628d1883162882),(183,p 0x15292826890628b1483122082),(122,p 0x1529282688e628b1483122082),(609,p 0x1525282278c628910830e1882),(61,p 0x12948f18c60e1882)] ?_
  decide +kernel

theorem step10698 : Forces 14 118 9 [1,0,4,0,8,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20149⟩, True.intro⟩, step20150⟩, True.intro⟩, step20151⟩, step20152⟩, True.intro⟩, step20153⟩, True.intro⟩, step20154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20155 : Forces 14 118 10 [1,0,4,0,0,8,0,6,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70317 : Forces 14 118 12 [1,9,4,0,0,8,0,6,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step70318 : Forces 14 118 12 [1,9,4,11,0,8,0,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x366ad46cd4a0a9273111ca40c51862883142),(952,p 0xd9ab51529282a41cc3c62902946),(239,p 0xd9ab51529282241cc3462902946)] ?_
  decide +kernel

theorem step116752 : Forces 14 118 13 [1,9,4,0,11,8,0,6,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116753 : Forces 14 118 13 [1,9,4,12,11,8,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step178392 : Forces 14 118 16 [1,9,4,0,11,8,12,6,0,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178393 : Forces 14 118 16 [1,9,4,15,11,8,12,6,0,7,0,3,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step183710 : Forces 14 118 17 [1,9,4,0,11,8,12,6,15,7,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183711 : Forces 14 118 17 [1,9,4,16,11,8,12,6,15,7,0,3,2] [] Required := by
  refine collision 1 5 6 10 40 ?_
  decide +kernel

theorem step183712 : Forces 14 118 17 [1,9,4,0,11,8,12,6,15,7,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178394 : Forces 14 118 16 [1,9,4,0,11,8,12,6,15,7,0,3,2] [] Required := by
  refine splitGap ?_ step183710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178395 : Forces 14 118 16 [1,9,4,0,11,8,12,6,0,7,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step169325 : Forces 14 118 15 [1,9,4,0,11,8,12,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step178392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178394⟩, True.intro⟩, step178395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151975 : Forces 14 118 14 [1,9,4,0,11,8,12,6,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169325
  decide +kernel

theorem step116754 : Forces 14 118 13 [1,9,4,0,11,8,12,6,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151975
  decide +kernel

theorem step116755 : Forces 14 118 13 [1,9,4,0,11,8,0,6,12,7,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step116756 : Forces 14 118 13 [1,9,4,0,11,8,0,6,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step70319 : Forces 14 118 12 [1,9,4,0,11,8,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step116752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116753⟩, True.intro⟩, True.intro⟩, step116754⟩, True.intro⟩, step116755⟩, True.intro⟩, step116756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70320 : Forces 14 118 12 [1,9,4,0,0,8,11,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e58a41842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step70321 : Forces 14 118 12 [1,9,4,0,0,8,0,6,11,7,0,3,2] [] Required := by
  refine priced 42 [(1,p 0x366ad435691ab41528e62688e41862083102),(2,p 0x366ad435691ab41528e62268c41852082902),(1,p 0xd9ab51524e61e68a41842082102)] ?_
  decide +kernel

theorem step70322 : Forces 14 118 12 [1,9,4,0,0,8,0,6,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37353 : Forces 14 118 11 [1,9,4,0,0,8,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step70317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70318⟩, step70319⟩, True.intro⟩, step70320⟩, True.intro⟩, step70321⟩, True.intro⟩, step70322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20156 : Forces 14 118 10 [1,9,4,0,0,8,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37353
  decide +kernel

theorem step20157 : Forces 14 118 10 [1,0,4,9,0,8,0,6,0,7,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd5a8d96941528e62241481ca31a3082),(334,p 0x6cd5a8d96941524e622394818a3162882),(133,p 0x6cd5a8b94941320e61e314814a3122082),(600,p 0x366ad454a4a0990730f18a4122082),(133,p 0x366ad454a4a0890730d18a4122082),(400,p 0x25290a1082)] ?_
  decide +kernel

theorem step37354 : Forces 14 118 11 [1,0,4,0,9,8,0,6,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116757 : Forces 14 118 13 [1,10,4,0,9,8,0,6,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116758 : Forces 14 118 13 [1,10,4,12,9,8,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step151976 : Forces 14 118 14 [1,10,4,0,9,8,12,6,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151977 : Forces 14 118 14 [1,10,4,13,9,8,12,6,0,7,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step151978 : Forces 14 118 14 [1,10,4,0,9,8,12,6,13,7,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step151979 : Forces 14 118 14 [1,10,4,0,9,8,12,6,0,7,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step116759 : Forces 14 118 13 [1,10,4,0,9,8,12,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151978⟩, True.intro⟩, step151979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116760 : Forces 14 118 13 [1,10,4,0,9,8,0,6,12,7,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step116761 : Forces 14 118 13 [1,10,4,0,9,8,0,6,0,7,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step70323 : Forces 14 118 12 [1,10,4,0,9,8,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step116757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116758⟩, True.intro⟩, True.intro⟩, step116759⟩, True.intro⟩, step116760⟩, True.intro⟩, step116761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37355 : Forces 14 118 11 [1,10,4,0,9,8,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70323
  decide +kernel

theorem step37356 : Forces 14 118 11 [1,0,4,10,9,8,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37357 : Forces 14 118 11 [1,0,4,0,9,8,10,6,0,7,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37358 : Forces 14 118 11 [1,0,4,0,9,8,0,6,10,7,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step37359 : Forces 14 118 11 [1,0,4,0,9,8,0,6,0,7,10,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step20158 : Forces 14 118 10 [1,0,4,0,9,8,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step37354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37355⟩, True.intro⟩, step37356⟩, True.intro⟩, True.intro⟩, step37357⟩, True.intro⟩, step37358⟩, True.intro⟩, step37359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20159 : Forces 14 118 10 [1,0,4,0,0,8,9,6,0,7,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20160 : Forces 14 118 10 [1,0,4,0,0,8,0,6,9,7,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step20161 : Forces 14 118 10 [1,0,4,0,0,8,0,6,0,7,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282a51cc4cf1c831a3082),(31,p 0x1b2d282a51cc4cf1c831a3082),(427,p 0x1b29282a49cc44d1883162882),(183,p 0x1929282649cc44d1883162882),(183,p 0x1529282641cc44b1483122082),(122,p 0x1529282641cc3cb1483122082),(609,p 0x1525282239cc34910830e1882),(61,p 0x94a439ce14a50e1882)] ?_
  decide +kernel

theorem step10699 : Forces 14 118 9 [1,0,4,0,0,8,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20156⟩, True.intro⟩, step20157⟩, step20158⟩, True.intro⟩, step20159⟩, True.intro⟩, step20160⟩, True.intro⟩, step20161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10700 : Forces 14 118 9 [1,0,4,0,0,0,8,6,0,7,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9ab517292814939344f1883162882),(213,p 0xd9ab517292814939144d1483122082),(638,p 0xd9ab517292814939144b1483122082),(213,p 0xd9ab515292814939144b1483122082),(212,p 0xd9ab51529281293913cb1083122082),(213,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step10701 : Forces 14 118 9 [1,0,4,0,0,0,0,6,8,7,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9ab50d5a46ad055544f1883162882),(454,p 0xd9ab50d5a45ad055344d1883162882),(455,p 0x1e318c10840e1882),(454,p 0x18c60a1082)] ?_
  decide +kernel

theorem step10702 : Forces 14 118 9 [1,0,4,0,0,0,0,6,0,7,8,3,2] [] Required := by
  refine priced 10002 [(30,p 0x366a505554cf1c831a3082),(31,p 0x365a505554cf1c831a3082),(427,p 0x36525055344d1883162882),(183,p 0x3252504d344d1883162882),(183,p 0x2a52504d144b1483122082),(122,p 0x2a52504d13cb1483122082),(609,p 0x2a4a5044f34910830e1882),(61,p 0x4a523cd14a50e1882)] ?_
  decide +kernel

theorem step4579 : Forces 14 118 8 [1,0,4,0,0,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step10695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10696⟩, True.intro⟩, step10697⟩, step10698⟩, step10699⟩, step10700⟩, True.intro⟩, step10701⟩, True.intro⟩, step10702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4580 : Forces 14 118 8 [1,0,4,0,0,0,0,6,0,0,7,3,2] [] Required := by
  refine priced 10004 [(556,p 0xdb66a5055344d1883162882),(277,p 0xda64a5045134b14830e1882),(186,p 0xca64a5045134b10830e1882),(185,p 0xba64a5045134b10830e1882),(370,p 0xaa64a5045134b10830e1882),(185,p 0xaa64a5044f34b10830e1882),(185,p 0xaa64a5044d34b10830e1882)] ?_
  decide +kernel

end Pure14L118
