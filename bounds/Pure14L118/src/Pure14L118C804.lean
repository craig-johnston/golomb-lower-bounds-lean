import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10961 : Forces 14 118 9 [1,0,0,0,4,7,0,6,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc20e51e6962882),(2,p 0x1b6d529282641cc1ce51a4922082),(2,p 0xdaa99294111ce61238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38261 : Forces 14 118 11 [1,8,0,0,4,7,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step119521 : Forces 14 118 13 [1,8,10,0,4,7,0,6,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step119522 : Forces 14 118 13 [1,8,10,12,4,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step119523 : Forces 14 118 13 [1,8,10,0,4,7,12,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step119524 : Forces 14 118 13 [1,8,10,0,4,7,0,6,12,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step153638 : Forces 14 118 14 [1,8,10,0,4,7,0,6,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step153639 : Forces 14 118 14 [1,8,10,13,4,7,0,6,0,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153640 : Forces 14 118 14 [1,8,10,0,4,7,13,6,0,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step153641 : Forces 14 118 14 [1,8,10,0,4,7,0,6,13,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step153642 : Forces 14 118 14 [1,8,10,0,4,7,0,6,0,12,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step119525 : Forces 14 118 13 [1,8,10,0,4,7,0,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step153638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153639⟩, True.intro⟩, True.intro⟩, step153640⟩, True.intro⟩, step153641⟩, True.intro⟩, step153642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153643 : Forces 14 118 14 [1,8,10,0,4,7,0,6,0,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839478c41852082902),(2,p 0x1b54a4a0990730739468841842082102),(2,p 0xaa64a504473982108)] ?_
  decide +kernel

theorem step153644 : Forces 14 118 14 [1,8,10,13,4,7,0,6,0,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step153645 : Forces 14 118 14 [1,8,10,0,4,7,13,6,0,0,12,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step153646 : Forces 14 118 14 [1,8,10,0,4,7,0,6,13,0,12,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step170125 : Forces 14 118 15 [1,8,10,0,4,7,0,6,0,13,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step170126 : Forces 14 118 15 [1,8,10,14,4,7,0,6,0,13,12,3,2] [] Required := by
  refine collision 2 5 9 12 28 ?_
  decide +kernel

theorem step170127 : Forces 14 118 15 [1,8,10,0,4,7,14,6,0,13,12,3,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step183955 : Forces 14 118 17 [1,8,10,0,4,7,0,6,14,13,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step183956 : Forces 14 118 17 [1,8,10,16,4,7,0,6,14,13,12,3,2] [] Required := by
  refine collision 2 5 9 13 30 ?_
  decide +kernel

theorem step183957 : Forces 14 118 17 [1,8,10,0,4,7,16,6,14,13,12,3,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step178915 : Forces 14 118 16 [1,8,10,0,4,7,0,6,14,13,12,3,2] [] Required := by
  refine splitGap ?_ step183955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183956⟩, True.intro⟩, True.intro⟩, step183957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170128 : Forces 14 118 15 [1,8,10,0,4,7,0,6,14,13,12,3,2] [] Required := by
  refine advance 10 12 ?_ step178915
  decide +kernel

theorem step153647 : Forces 14 118 14 [1,8,10,0,4,7,0,6,0,13,12,3,2] [] Required := by
  refine splitGap ?_ step170125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170126⟩, True.intro⟩, True.intro⟩, step170127⟩, True.intro⟩, step170128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119526 : Forces 14 118 13 [1,8,10,0,4,7,0,6,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step153643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153644⟩, True.intro⟩, True.intro⟩, step153645⟩, True.intro⟩, step153646⟩, step153647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72470 : Forces 14 118 12 [1,8,10,0,4,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step119521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119522⟩, True.intro⟩, True.intro⟩, step119523⟩, True.intro⟩, step119524⟩, step119525⟩, step119526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38262 : Forces 14 118 11 [1,8,10,0,4,7,0,6,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step72470
  decide +kernel

theorem step38263 : Forces 14 118 11 [1,8,0,10,4,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0x6db6cd4a0a92730939441c834618830c2),(357,p 0x6db6cb4a0a92730839441c834618830c2),(357,p 0x6db6ca4a0992730839441c834518828c2),(357,p 0x1b5494a439ce)] ?_
  decide +kernel

theorem step38264 : Forces 14 118 11 [1,8,0,0,4,7,10,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db64a4a0524e252612928f34518828c2),(869,p 0x1b6d5292812938d2c318818c2),(435,p 0xdaaa92940b1c318818c2)] ?_
  decide +kernel

theorem step38265 : Forces 14 118 11 [1,8,0,0,4,7,0,6,10,0,0,3,2] [] Required := by
  refine priced 10004 [(180,p 0x6db35491aa41528e612729134618830c2),(361,p 0x6db35491aa41524e612729134618830c2),(180,p 0x6db35491aa41524e612728f34518828c2),(450,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step38266 : Forces 14 118 11 [1,8,0,0,4,7,0,6,0,10,0,3,2] [] Required := by
  refine priced 122 [(7,p 0x6cd5a8d9a941524e612729134618830c2),(2,p 0x6cd5a8b94941320e610728d24318818c2),(4,p 0x6cd5a8a92941120e610728d24318818c2)] ?_
  decide +kernel

theorem step38267 : Forces 14 118 11 [1,8,0,0,4,7,0,6,0,0,10,3,2] [] Required := by
  refine priced 9997 [(649,p 0x36d9a941524e612729134618830c2),(130,p 0x36a92941120e610728d2c318818c2),(260,p 0x154c94a088e73091c318818c2),(649,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step20624 : Forces 14 118 10 [1,8,0,0,4,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38262⟩, step38263⟩, True.intro⟩, True.intro⟩, step38264⟩, True.intro⟩, step38265⟩, step38266⟩, step38267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10962 : Forces 14 118 9 [1,8,0,0,4,7,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20624
  decide +kernel

theorem step10963 : Forces 14 118 9 [1,0,8,0,4,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 10004 [(541,p 0xdb6d9a941524e612729118831a3082),(180,p 0xdb6a94941320e610728d14830e1882),(270,p 0xdb6a94941120e610728d14830e1882),(180,p 0x1b55325282239cc10840e1882),(90,p 0xdaa4a521ce70e1882)] ?_
  decide +kernel

theorem step10964 : Forces 14 118 9 [1,0,0,8,4,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0xdb6d96941524e610728839069a3082),(566,p 0xdb6d96941524e61072873906962882),(188,p 0xdb6c94941324e61072873906962882),(189,p 0xdaa4a5244739838a1082)] ?_
  decide +kernel

theorem step10965 : Forces 14 118 9 [1,0,0,0,4,7,8,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(182,p 0xdb6d9a940a49c524c29252269a3082),(30,p 0xdb6d9a940a49c524c25252269a3082),(91,p 0xdb6d9a940949c4a4c25252269a3082),(30,p 0x6db6cd4a04a4e25261a69a3082),(182,p 0x6db5cb4a04a4e25261a6922082),(606,p 0x36daa525025271a4922082),(303,p 0x1b55325281238e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step10966 : Forces 14 118 9 [1,0,0,0,4,7,0,6,8,0,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0xdb66a9235482a51cc28e52279a3082),(666,p 0xd5ac38a1082),(667,p 0x38a1082)] ?_
  decide +kernel

theorem step10967 : Forces 14 118 9 [1,0,0,0,4,7,0,6,0,8,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step10968 : Forces 14 118 9 [1,0,0,0,4,7,0,6,0,0,8,3,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step4668 : Forces 14 118 8 [1,0,0,0,4,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10962⟩, step10963⟩, step10964⟩, True.intro⟩, True.intro⟩, step10965⟩, True.intro⟩, step10966⟩, step10967⟩, step10968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10969 : Forces 14 118 9 [1,0,0,0,4,0,7,6,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38268 : Forces 14 118 11 [1,8,0,0,4,0,7,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step72471 : Forces 14 118 12 [1,8,10,0,4,0,7,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step72472 : Forces 14 118 12 [1,8,10,11,4,0,7,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step72473 : Forces 14 118 12 [1,8,10,0,4,11,7,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step119527 : Forces 14 118 13 [1,8,10,0,4,0,7,6,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119528 : Forces 14 118 13 [1,8,10,12,4,0,7,6,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step119529 : Forces 14 118 13 [1,8,10,0,4,12,7,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step119530 : Forces 14 118 13 [1,8,10,0,4,0,7,6,11,12,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ab50d5a462d04c931478c41852082902),(322,p 0xd9ab50d5a45ad04c931478c41852082902),(323,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step119531 : Forces 14 118 13 [1,8,10,0,4,0,7,6,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step72474 : Forces 14 118 12 [1,8,10,0,4,0,7,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step119527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119528⟩, True.intro⟩, step119529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119530⟩, step119531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119532 : Forces 14 118 13 [1,8,10,0,4,0,7,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119533 : Forces 14 118 13 [1,8,10,12,4,0,7,6,0,11,0,3,2] [] Required := by
  refine priced 10001 [(36,p 0x1b356a366a5035272a518a20c40e61863083182),(572,p 0x6cd5a8d96940a49c99062873103186),(15,p 0x366ad46ca4a0524e4483143188),(483,p 0x366ad454a4a04a4e4473143188),(16,p 0x1b356a2a5250252722398a),(102,p 0xd9ab51525281e398a),(89,p 0x25291a318a)] ?_
  decide +kernel

theorem step119534 : Forces 14 118 13 [1,8,10,0,4,12,7,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step119535 : Forces 14 118 13 [1,8,10,0,4,0,7,6,12,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step119536 : Forces 14 118 13 [1,8,10,0,4,0,7,6,0,11,12,3,2] [] Required := by
  refine priced 10000 [(345,p 0x6ca4a0524e44831468a41852082902),(689,p 0x54a4a04a4e44831458a41842082102),(690,p 0x1529281293911cc5162906)] ?_
  decide +kernel

theorem step72475 : Forces 14 118 12 [1,8,10,0,4,0,7,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119533⟩, True.intro⟩, step119534⟩, True.intro⟩, True.intro⟩, step119535⟩, True.intro⟩, step119536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119537 : Forces 14 118 13 [1,8,10,0,4,0,7,6,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step119538 : Forces 14 118 13 [1,8,10,12,4,0,7,6,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step119539 : Forces 14 118 13 [1,8,10,0,4,12,7,6,0,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step119540 : Forces 14 118 13 [1,8,10,0,4,0,7,6,12,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step119541 : Forces 14 118 13 [1,8,10,0,4,0,7,6,0,12,11,3,2] [] Required := by
  refine priced 10000 [(345,p 0x6ca4a0524e44831468a41852082902),(689,p 0x54a4a04a4e44831458a41842082102),(690,p 0x1529281293911cc5162906)] ?_
  decide +kernel

theorem step72476 : Forces 14 118 12 [1,8,10,0,4,0,7,6,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step119537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119538⟩, True.intro⟩, step119539⟩, True.intro⟩, True.intro⟩, step119540⟩, step119541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38269 : Forces 14 118 11 [1,8,10,0,4,0,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72472⟩, True.intro⟩, step72473⟩, True.intro⟩, True.intro⟩, step72474⟩, step72475⟩, step72476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38270 : Forces 14 118 11 [1,8,0,10,4,0,7,6,0,0,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x6db6cd4a0524e4c9314418834518828c2),(416,p 0x6db5ca4a04a4e44831439882c518828c2),(209,p 0x6db5ca4a04a4e44831431882c518828c2),(208,p 0xdaa992940631818c6)] ?_
  decide +kernel

theorem step38271 : Forces 14 118 11 [1,8,0,0,4,10,7,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db64a4a0524e252612928f34518828c2),(869,p 0x1b6d5292812938d2c318818c2),(435,p 0xdaaa92940b1c318818c2)] ?_
  decide +kernel

theorem step72477 : Forces 14 118 12 [1,8,0,0,4,0,7,6,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step119542 : Forces 14 118 13 [1,8,11,0,4,0,7,6,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119543 : Forces 14 118 13 [1,8,11,12,4,0,7,6,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step119544 : Forces 14 118 13 [1,8,11,0,4,12,7,6,10,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step119545 : Forces 14 118 13 [1,8,11,0,4,0,7,6,10,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab50d5a45ad04c931478c41852082902),(370,p 0x6cd5a86ad24c831468a41852082902),(185,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step119546 : Forces 14 118 13 [1,8,11,0,4,0,7,6,10,0,12,3,2] [] Required := by
  refine priced 9998 [(588,p 0xd9aa48d520528e4c931468a41852082902),(2353,p 0x52943463142908)] ?_
  decide +kernel

theorem step72478 : Forces 14 118 12 [1,8,11,0,4,0,7,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119543⟩, True.intro⟩, step119544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119545⟩, step119546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72479 : Forces 14 118 12 [1,8,0,11,4,0,7,6,10,0,0,3,2] [] Required := by
  refine priced 25 [(2,p 0x36d9aa48c520528e4c9314418834518828c2),(1,p 0xd94a50631818c6)] ?_
  decide +kernel

theorem step72480 : Forces 14 118 12 [1,8,0,0,4,11,7,6,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step72481 : Forces 14 118 12 [1,8,0,0,4,0,7,6,10,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72482 : Forces 14 118 12 [1,8,0,0,4,0,7,6,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step38272 : Forces 14 118 11 [1,8,0,0,4,0,7,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72478⟩, step72479⟩, True.intro⟩, step72480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72481⟩, step72482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72483 : Forces 14 118 12 [1,8,0,0,4,0,7,6,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step119547 : Forces 14 118 13 [1,8,11,0,4,0,7,6,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119548 : Forces 14 118 13 [1,8,11,12,4,0,7,6,0,10,0,3,2] [] Required := by
  refine priced 10001 [(36,p 0x1b356a366a5035272a518a20c40e61863083182),(572,p 0x6cd5a8d96940a49c99062873103186),(15,p 0x366ad46ca4a0524e4483143188),(483,p 0x366ad454a4a04a4e4473143188),(16,p 0x1b356a2a5250252722398a),(102,p 0xd9ab51525281e398a),(89,p 0x25291a318a)] ?_
  decide +kernel

theorem step119549 : Forces 14 118 13 [1,8,11,0,4,12,7,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step119550 : Forces 14 118 13 [1,8,11,0,4,0,7,6,12,10,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab50d5a45ad04c931478c41852082902),(370,p 0x6cd5a86ad24c831468a41852082902),(185,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step119551 : Forces 14 118 13 [1,8,11,0,4,0,7,6,0,10,12,3,2] [] Required := by
  refine priced 10000 [(345,p 0x6ca4a0524e44831468a41852082902),(689,p 0x54a4a04a4e44831458a41842082102),(690,p 0x1529281293911cc5162906)] ?_
  decide +kernel

theorem step72484 : Forces 14 118 12 [1,8,11,0,4,0,7,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119548⟩, True.intro⟩, step119549⟩, True.intro⟩, True.intro⟩, step119550⟩, True.intro⟩, step119551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72485 : Forces 14 118 12 [1,8,0,11,4,0,7,6,0,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step72486 : Forces 14 118 12 [1,8,0,0,4,11,7,6,0,10,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492913c618830c2),(139,p 0xd9ab515292812938d2c418820c2),(972,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step72487 : Forces 14 118 12 [1,8,0,0,4,0,7,6,11,10,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72488 : Forces 14 118 12 [1,8,0,0,4,0,7,6,0,10,11,3,2] [] Required := by
  refine priced 33 [(2,p 0xd96940a49c890628f2c518828c2),(1,p 0xa94940949c890628d2c418820c2),(2,p 0xa92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step38273 : Forces 14 118 11 [1,8,0,0,4,0,7,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72484⟩, step72485⟩, True.intro⟩, step72486⟩, True.intro⟩, True.intro⟩, step72487⟩, True.intro⟩, step72488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38274 : Forces 14 118 11 [1,8,0,0,4,0,7,6,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step20625 : Forces 14 118 10 [1,8,0,0,4,0,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38269⟩, step38270⟩, True.intro⟩, step38271⟩, True.intro⟩, True.intro⟩, step38272⟩, step38273⟩, step38274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10970 : Forces 14 118 9 [1,8,0,0,4,0,7,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20625
  decide +kernel

theorem step20626 : Forces 14 118 10 [1,0,8,0,4,0,7,6,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72489 : Forces 14 118 12 [1,9,8,0,4,0,7,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step72490 : Forces 14 118 12 [1,9,8,11,4,0,7,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step72491 : Forces 14 118 12 [1,9,8,0,4,11,7,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step72492 : Forces 14 118 12 [1,9,8,0,4,0,7,6,11,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step119552 : Forces 14 118 13 [1,9,8,0,4,0,7,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119553 : Forces 14 118 13 [1,9,8,12,4,0,7,6,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step119554 : Forces 14 118 13 [1,9,8,0,4,12,7,6,0,11,0,3,2] [] Required := by
  refine priced 9996 [(222,p 0x1b356a366a50352714930a49499041872083902),(611,p 0x6cd5a8a94940949c68a41842082102),(500,p 0x1b356a2a52502527162106)] ?_
  decide +kernel

theorem step119555 : Forces 14 118 13 [1,9,8,0,4,0,7,6,12,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step119556 : Forces 14 118 13 [1,9,8,0,4,0,7,6,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72493 : Forces 14 118 12 [1,9,8,0,4,0,7,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119553⟩, True.intro⟩, step119554⟩, True.intro⟩, True.intro⟩, step119555⟩, True.intro⟩, step119556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72494 : Forces 14 118 12 [1,9,8,0,4,0,7,6,0,0,11,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x6d525281293911cc5162906),(1666,p 0x2a99294063182908)] ?_
  decide +kernel

theorem step38275 : Forces 14 118 11 [1,9,8,0,4,0,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72490⟩, True.intro⟩, step72491⟩, True.intro⟩, True.intro⟩, step72492⟩, step72493⟩, step72494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20627 : Forces 14 118 10 [1,9,8,0,4,0,7,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38275
  decide +kernel

theorem step20628 : Forces 14 118 10 [1,0,8,9,4,0,7,6,0,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step20629 : Forces 14 118 10 [1,0,8,0,4,9,7,6,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step20630 : Forces 14 118 10 [1,0,8,0,4,0,7,6,9,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20631 : Forces 14 118 10 [1,0,8,0,4,0,7,6,0,9,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20632 : Forces 14 118 10 [1,0,8,0,4,0,7,6,0,0,9,3,2] [] Required := by
  refine priced 10001 [(196,p 0x36d9a940a49c99262911c83162882),(49,p 0x36d96940a49c990628f1883162882),(49,p 0x36a94940949c890628d1483162882),(1324,p 0x36a92940949c88e628b14830e1882),(1176,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step10971 : Forces 14 118 9 [1,0,8,0,4,0,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20627⟩, True.intro⟩, step20628⟩, True.intro⟩, step20629⟩, True.intro⟩, True.intro⟩, step20630⟩, step20631⟩, step20632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10972 : Forces 14 118 9 [1,0,0,8,4,0,7,6,0,0,0,3,2] [] Required := by
  refine priced 9999 [(64,p 0xdb6d98940a49c992628931089a3082),(700,p 0xdb6d96940a49c99062873106962882),(191,p 0xdb6a94940949c89062873105962882),(383,p 0x36a92948631838a1082)] ?_
  decide +kernel

theorem step10973 : Forces 14 118 9 [1,0,0,0,4,8,7,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(182,p 0xdb6d9a940a49c524c29252269a3082),(30,p 0xdb6d9a940a49c524c25252269a3082),(91,p 0xdb6d9a940949c4a4c25252269a3082),(30,p 0x6db6cd4a04a4e25261a69a3082),(182,p 0x6db5cb4a04a4e25261a6922082),(606,p 0x36daa525025271a4922082),(303,p 0x1b55325281238e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step10974 : Forces 14 118 9 [1,0,0,0,4,0,7,6,8,0,0,3,2] [] Required := by
  refine priced 10001 [(71,p 0xdb66a92354816a39324c51e6962882),(709,p 0xdb66a922d4814a39324c51e6962882),(71,p 0xdb66a922d4814a39324c51e5962882),(142,p 0xd94a50f18c51638e1882),(142,p 0x36529418c61638e1882),(142,p 0x36529418c61238e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step10975 : Forces 14 118 9 [1,0,0,0,4,0,7,6,0,8,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step10976 : Forces 14 118 9 [1,0,0,0,4,0,7,6,0,0,8,3,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step4669 : Forces 14 118 8 [1,0,0,0,4,0,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10970⟩, step10971⟩, step10972⟩, True.intro⟩, step10973⟩, True.intro⟩, True.intro⟩, step10974⟩, step10975⟩, step10976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4670 : Forces 14 118 8 [1,0,0,0,4,0,0,6,7,0,0,3,2] [] Required := by
  refine priced 10003 [(370,p 0x1b6cd5246a9055324c52269a3082),(371,p 0x1b6cd5246a9055324c51e6962882),(370,p 0x36529444d18c51638e1882),(741,p 0x739c38a1082)] ?_
  decide +kernel

end Pure14L118
