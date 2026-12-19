import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11129 : Forces 14 118 9 [1,0,0,0,7,4,0,6,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc20e51e6962882),(2,p 0x1b6d529282641cc1ce51a4922082),(2,p 0xdaa99294111ce61238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38853 : Forces 14 118 11 [1,8,0,0,7,4,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step121383 : Forces 14 118 13 [1,8,10,0,7,4,0,6,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step121384 : Forces 14 118 13 [1,8,10,12,7,4,0,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step121385 : Forces 14 118 13 [1,8,10,0,7,4,12,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step121386 : Forces 14 118 13 [1,8,10,0,7,4,0,6,12,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step121387 : Forces 14 118 13 [1,8,10,0,7,4,0,6,0,12,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad46cd4a0a94730939488c41862083102),(555,p 0xd9ab51525282241cc1ce51a2106)] ?_
  decide +kernel

theorem step154816 : Forces 14 118 14 [1,8,10,0,7,4,0,6,0,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839478c41852082902),(2,p 0x1b54a4a0990730739468841842082102),(2,p 0xaa64a504473982108)] ?_
  decide +kernel

theorem step154817 : Forces 14 118 14 [1,8,10,13,7,4,0,6,0,0,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c8),(2,p 0xdaa52504c839839ca),(2,p 0x55325282239cc)] ?_
  decide +kernel

theorem step154818 : Forces 14 118 14 [1,8,10,0,7,4,13,6,0,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step154819 : Forces 14 118 14 [1,8,10,0,7,4,0,6,13,0,12,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step170729 : Forces 14 118 15 [1,8,10,0,7,4,0,6,0,13,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step170730 : Forces 14 118 15 [1,8,10,14,7,4,0,6,0,13,12,3,2] [] Required := by
  refine collision 3 6 9 11 25 ?_
  decide +kernel

theorem step170731 : Forces 14 118 15 [1,8,10,0,7,4,14,6,0,13,12,3,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step170732 : Forces 14 118 15 [1,8,10,0,7,4,0,6,14,13,12,3,2] [] Required := by
  refine priced 10004 [(667,p 0xa94730939488c41862083102),(666,p 0x3c73982108)] ?_
  decide +kernel

theorem step154820 : Forces 14 118 14 [1,8,10,0,7,4,0,6,0,13,12,3,2] [] Required := by
  refine splitGap ?_ step170729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170730⟩, True.intro⟩, True.intro⟩, step170731⟩, True.intro⟩, step170732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121388 : Forces 14 118 13 [1,8,10,0,7,4,0,6,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step154816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154817⟩, True.intro⟩, True.intro⟩, step154818⟩, True.intro⟩, step154819⟩, step154820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73974 : Forces 14 118 12 [1,8,10,0,7,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step121383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121384⟩, True.intro⟩, True.intro⟩, step121385⟩, True.intro⟩, step121386⟩, step121387⟩, step121388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38854 : Forces 14 118 11 [1,8,10,0,7,4,0,6,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step73974
  decide +kernel

theorem step38855 : Forces 14 118 11 [1,8,0,10,7,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 68 [(4,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6cb4a0992730839441c834618830c2),(2,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step38856 : Forces 14 118 11 [1,8,0,0,7,4,10,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step38857 : Forces 14 118 11 [1,8,0,0,7,4,0,6,10,0,0,3,2] [] Required := by
  refine priced 10003 [(702,p 0x6db35491aa41524e612728f34618830c2),(351,p 0x36a94a4931ce60e728b1c318818c2),(175,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step38858 : Forces 14 118 11 [1,8,0,0,7,4,0,6,0,10,0,3,2] [] Required := by
  refine priced 122 [(7,p 0x6cd5a8d9a941524e612729134618830c2),(2,p 0x6cd5a8b94941320e610728d24318818c2),(4,p 0x6cd5a8a92941120e610728d24318818c2)] ?_
  decide +kernel

theorem step38859 : Forces 14 118 11 [1,8,0,0,7,4,0,6,0,0,10,3,2] [] Required := by
  refine priced 9999 [(566,p 0x36d9a941524e612729134618830c2),(377,p 0x36a92941120e60e728d24318818c2),(378,p 0x154c94a088e73091c318818c2),(188,p 0xa92948739c48e18c4),(189,p 0xa52818c6)] ?_
  decide +kernel

theorem step20930 : Forces 14 118 10 [1,8,0,0,7,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38854⟩, step38855⟩, True.intro⟩, True.intro⟩, step38856⟩, True.intro⟩, step38857⟩, step38858⟩, step38859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11130 : Forces 14 118 9 [1,8,0,0,7,4,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20930
  decide +kernel

theorem step11131 : Forces 14 118 9 [1,0,8,0,7,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10005 [(278,p 0xdb6d9a941528e61272911c831a3082),(139,p 0xdb6d9a941528e612729118831a3082),(139,p 0xdb6d9a941524e612729118831a3082),(416,p 0xdb6a92941120e60e728d10830e1882),(278,p 0x1b55325281e39cc10840e1882)] ?_
  decide +kernel

theorem step11132 : Forces 14 118 9 [1,0,0,8,7,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0xdb6d96941524e610728839069a3082),(566,p 0xdb6d96941524e61072873906962882),(188,p 0xdb6c94941324e61072873906962882),(189,p 0xdaa4a5244739838a1082)] ?_
  decide +kernel

theorem step11133 : Forces 14 118 9 [1,0,0,0,7,4,8,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(182,p 0xdb6d9a940a49c524c29252269a3082),(30,p 0xdb6d9a940a49c524c25252269a3082),(91,p 0xdb6d9a940949c4a4c25252269a3082),(30,p 0x6db6cd4a04a4e25261a69a3082),(182,p 0x6db5cb4a04a4e25261a6922082),(606,p 0x36daa525025271a4922082),(303,p 0x1b55325281238e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step11134 : Forces 14 118 9 [1,0,0,0,7,4,0,6,8,0,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0xdb66a9235482a51cc28e52279a3082),(666,p 0xd5ac38a1082),(667,p 0x38a1082)] ?_
  decide +kernel

theorem step11135 : Forces 14 118 9 [1,0,0,0,7,4,0,6,0,8,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11136 : Forces 14 118 9 [1,0,0,0,7,4,0,6,0,0,8,3,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step4741 : Forces 14 118 8 [1,0,0,0,7,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11130⟩, step11131⟩, step11132⟩, True.intro⟩, True.intro⟩, step11133⟩, True.intro⟩, step11134⟩, step11135⟩, step11136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4742 : Forces 14 118 8 [1,0,0,0,0,4,7,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(230,p 0x1b6db35281a938d498aa68a24082),(804,p 0xdb6a94940949c79a4922082),(345,p 0x6d54c94a069238e1882)] ?_
  decide +kernel

theorem step11137 : Forces 14 118 9 [1,0,0,0,0,4,0,6,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9054939889e6962882),(2,p 0x1b6ca52452904c839879a4922082),(2,p 0x36529444739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38860 : Forces 14 118 11 [1,8,0,0,0,4,0,6,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73975 : Forces 14 118 12 [1,8,10,0,0,4,0,6,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step121389 : Forces 14 118 13 [1,8,10,11,0,4,0,6,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step121390 : Forces 14 118 13 [1,8,10,11,12,4,0,6,7,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520a92730839439c8),(217,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step121391 : Forces 14 118 13 [1,8,10,11,0,4,12,6,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step121392 : Forces 14 118 13 [1,8,10,11,0,4,0,6,7,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step170733 : Forces 14 118 15 [1,8,10,11,0,4,0,6,7,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step170734 : Forces 14 118 15 [1,8,10,11,14,4,0,6,7,0,12,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step170735 : Forces 14 118 15 [1,8,10,11,0,4,14,6,7,0,12,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step170736 : Forces 14 118 15 [1,8,10,11,0,4,0,6,7,14,12,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step154821 : Forces 14 118 14 [1,8,10,11,0,4,0,6,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step170733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170734⟩, True.intro⟩, step170735⟩, True.intro⟩, True.intro⟩, step170736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121393 : Forces 14 118 13 [1,8,10,11,0,4,0,6,7,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step154821
  decide +kernel

theorem step73976 : Forces 14 118 12 [1,8,10,11,0,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step121389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121390⟩, True.intro⟩, step121391⟩, True.intro⟩, True.intro⟩, step121392⟩, step121393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73977 : Forces 14 118 12 [1,8,10,0,11,4,0,6,7,0,0,3,2] [] Required := by
  refine priced 10004 [(333,p 0x36d9aa48d520a94730939488e41862083102),(334,p 0x36d9aa48d520a94730939478c41862083102),(666,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step73978 : Forces 14 118 12 [1,8,10,0,0,4,11,6,7,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdae529229481e68841842082102),(1,p 0x1b54a5247922106),(1,p 0x1b54a5246922106),(2,p 0x5294)] ?_
  decide +kernel

theorem step73979 : Forces 14 118 12 [1,8,10,0,0,4,0,6,7,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step121394 : Forces 14 118 13 [1,8,10,0,0,4,0,6,7,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e62278c41852082902),(2,p 0x1b294914a41320e61e68841842082102),(2,p 0x14a5111ce61a2108)] ?_
  decide +kernel

theorem step179283 : Forces 14 118 16 [1,8,10,12,0,4,0,6,7,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step179284 : Forces 14 118 16 [1,8,10,12,15,4,0,6,7,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step179285 : Forces 14 118 16 [1,8,10,12,0,4,15,6,7,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step179286 : Forces 14 118 16 [1,8,10,12,0,4,0,6,7,15,11,3,2] [] Required := by
  refine collision 0 4 9 13 31 ?_
  decide +kernel

theorem step170737 : Forces 14 118 15 [1,8,10,12,0,4,0,6,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step179283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179284⟩, True.intro⟩, step179285⟩, True.intro⟩, True.intro⟩, step179286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154822 : Forces 14 118 14 [1,8,10,12,0,4,0,6,7,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170737
  decide +kernel

theorem step121395 : Forces 14 118 13 [1,8,10,12,0,4,0,6,7,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step154822
  decide +kernel

theorem step121396 : Forces 14 118 13 [1,8,10,0,12,4,0,6,7,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121397 : Forces 14 118 13 [1,8,10,0,0,4,12,6,7,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121398 : Forces 14 118 13 [1,8,10,0,0,4,0,6,7,12,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step73980 : Forces 14 118 12 [1,8,10,0,0,4,0,6,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step121394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121395⟩, step121396⟩, True.intro⟩, step121397⟩, True.intro⟩, True.intro⟩, step121398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38861 : Forces 14 118 11 [1,8,10,0,0,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step73975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73976⟩, step73977⟩, True.intro⟩, step73978⟩, True.intro⟩, True.intro⟩, step73979⟩, step73980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73981 : Forces 14 118 12 [1,8,0,10,0,4,0,6,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121399 : Forces 14 118 13 [1,8,11,10,0,4,0,6,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step121400 : Forces 14 118 13 [1,8,11,10,12,4,0,6,7,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520a92730839439c8),(217,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step121401 : Forces 14 118 13 [1,8,11,10,0,4,12,6,7,0,0,3,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step121402 : Forces 14 118 13 [1,8,11,10,0,4,0,6,7,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step170738 : Forces 14 118 15 [1,8,11,10,0,4,0,6,7,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step170739 : Forces 14 118 15 [1,8,11,10,14,4,0,6,7,0,12,3,2] [] Required := by
  refine priced 9997 [(714,p 0xd9aa48d520a94730939441c8),(715,p 0x39ce)] ?_
  decide +kernel

theorem step170740 : Forces 14 118 15 [1,8,11,10,0,4,14,6,7,0,12,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step170741 : Forces 14 118 15 [1,8,11,10,0,4,0,6,7,14,12,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step154823 : Forces 14 118 14 [1,8,11,10,0,4,0,6,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step170738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170739⟩, True.intro⟩, step170740⟩, True.intro⟩, True.intro⟩, step170741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121403 : Forces 14 118 13 [1,8,11,10,0,4,0,6,7,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step154823
  decide +kernel

theorem step73982 : Forces 14 118 12 [1,8,11,10,0,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step121399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121400⟩, True.intro⟩, step121401⟩, True.intro⟩, True.intro⟩, step121402⟩, step121403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73983 : Forces 14 118 12 [1,8,0,10,11,4,0,6,7,0,0,3,2] [] Required := by
  refine priced 10004 [(444,p 0x36d9aa48d520a94730939441c83c618830c2),(223,p 0x36d9aa48d520a94730939439c834618830c2),(444,p 0x1b294a1e39cc1c318818c2),(222,p 0xd94a50739c18c6)] ?_
  decide +kernel

theorem step73984 : Forces 14 118 12 [1,8,0,10,0,4,11,6,7,0,0,3,2] [] Required := by
  refine priced 9996 [(118,p 0x36d9aa48d5206a8e35462a494844718838c2),(29,p 0x36d9aa48d520528e294626494844718838c2),(118,p 0x36d9aa48d520528e29462649483c618830c2),(856,p 0xdb6529229481e314824418820c2),(324,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step73985 : Forces 14 118 12 [1,8,0,10,0,4,0,6,7,11,0,3,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0xd9ab51324e61e314824418820c2),(334,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step121404 : Forces 14 118 13 [1,8,0,10,0,4,0,6,7,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179287 : Forces 14 118 16 [1,8,12,10,0,4,0,6,7,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step179288 : Forces 14 118 16 [1,8,12,10,15,4,0,6,7,0,11,3,2] [] Required := by
  refine priced 9997 [(714,p 0xd9aa48d520a94730939441c8),(715,p 0x39ce)] ?_
  decide +kernel

theorem step179289 : Forces 14 118 16 [1,8,12,10,0,4,15,6,7,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step179290 : Forces 14 118 16 [1,8,12,10,0,4,0,6,7,15,11,3,2] [] Required := by
  refine collision 0 4 9 13 31 ?_
  decide +kernel

theorem step170742 : Forces 14 118 15 [1,8,12,10,0,4,0,6,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step179287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179288⟩, True.intro⟩, step179289⟩, True.intro⟩, True.intro⟩, step179290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154824 : Forces 14 118 14 [1,8,12,10,0,4,0,6,7,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170742
  decide +kernel

theorem step121405 : Forces 14 118 13 [1,8,12,10,0,4,0,6,7,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step154824
  decide +kernel

theorem step121406 : Forces 14 118 13 [1,8,0,10,12,4,0,6,7,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121407 : Forces 14 118 13 [1,8,0,10,0,4,12,6,7,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121408 : Forces 14 118 13 [1,8,0,10,0,4,0,6,7,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73986 : Forces 14 118 12 [1,8,0,10,0,4,0,6,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step121404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121405⟩, True.intro⟩, step121406⟩, True.intro⟩, step121407⟩, True.intro⟩, True.intro⟩, step121408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38862 : Forces 14 118 11 [1,8,0,10,0,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step73981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73982⟩, True.intro⟩, step73983⟩, True.intro⟩, step73984⟩, True.intro⟩, True.intro⟩, step73985⟩, step73986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38863 : Forces 14 118 11 [1,8,0,0,10,4,0,6,7,0,0,3,2] [] Required := by
  refine priced 10003 [(702,p 0x6db35491aa41524e612728f34618830c2),(351,p 0x36a94a4931ce60e728b1c318818c2),(175,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step38864 : Forces 14 118 11 [1,8,0,0,0,4,10,6,7,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1b6ca524529044d24418820c2),(1,p 0x1b6ca52452903cd24418820c2),(1,p 0x1b5ca52452903cd24318818c2)] ?_
  decide +kernel

theorem step38865 : Forces 14 118 11 [1,8,0,0,0,4,0,6,7,10,0,3,2] [] Required := by
  refine priced 9996 [(516,p 0x6cd5a86ad235682a51cc4cf34618830c2),(94,p 0x6cd5a86ad235682a51cc44d34418820c2),(47,p 0x366ad431692a51cc44d2c418820c2),(94,p 0x366ad431692a49cc44d2c418820c2),(258,p 0x1b356a2649cc34d24418820c2)] ?_
  decide +kernel

theorem step38866 : Forces 14 118 11 [1,8,0,0,0,4,0,6,7,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step20931 : Forces 14 118 10 [1,8,0,0,0,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step38860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38861⟩, step38862⟩, step38863⟩, True.intro⟩, step38864⟩, True.intro⟩, True.intro⟩, step38865⟩, step38866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11138 : Forces 14 118 9 [1,8,0,0,0,4,0,6,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20931
  decide +kernel

theorem step11139 : Forces 14 118 9 [1,0,8,0,0,4,0,6,7,0,0,3,2] [] Required := by
  refine priced 9998 [(533,p 0xdb66a9235482a51cc4cf18831a3082),(134,p 0xdb65a9229482649cc34d1483122082),(66,p 0xdae529229482649cc34d1083122082),(534,p 0x6d529492239cc34910830e1882),(266,p 0x1b294a2239cc34910830e1882),(134,p 0x10840a1082)] ?_
  decide +kernel

theorem step11140 : Forces 14 118 9 [1,0,0,8,0,4,0,6,7,0,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0xdb66a9235482a51cc4c829069a3082),(527,p 0xdb2529229482649cc3462904922082),(526,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step11141 : Forces 14 118 9 [1,0,0,0,8,4,0,6,7,0,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0xdb66a9235482a51cc28e52279a3082),(666,p 0xd5ac38a1082),(667,p 0x38a1082)] ?_
  decide +kernel

theorem step11142 : Forces 14 118 9 [1,0,0,0,0,4,8,6,7,0,0,3,2] [] Required := by
  refine priced 9998 [(182,p 0xdb66a92354814a38a518aa269a3082),(30,p 0xdb66a92354814a38a5189a269a3082),(91,p 0x36d9aa48d5209a269a3082),(30,p 0x36d9aa48d52089a69a3082),(182,p 0x36d96a48b52079a6922082),(606,p 0x36d94a48a52079a4922082),(303,p 0x6ca52869238e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step11143 : Forces 14 118 9 [1,0,0,0,0,4,0,6,7,8,0,3,2] [] Required := by
  refine priced 9998 [(94,p 0xd9ab50d5a46ad06cd398aa279a3082),(142,p 0xd9ab50d5a46ad054a39889e6962882),(519,p 0xd9ab50d5a45ad054939889e6962882),(141,p 0xd9ab50d5a45ad054939889a6922082),(1038,p 0x38a1082)] ?_
  decide +kernel

theorem step11144 : Forces 14 118 9 [1,0,0,0,0,4,0,6,7,0,8,3,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step4743 : Forces 14 118 8 [1,0,0,0,0,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step11137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11138⟩, step11139⟩, step11140⟩, step11141⟩, True.intro⟩, step11142⟩, True.intro⟩, True.intro⟩, step11143⟩, step11144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11145 : Forces 14 118 9 [1,0,0,0,0,4,0,6,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939889e6962882),(2,p 0x1b356a2a52504c839879a4922082),(2,p 0x356b264a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38867 : Forces 14 118 11 [1,8,0,0,0,4,0,6,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step73987 : Forces 14 118 12 [1,8,10,0,0,4,0,6,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step73988 : Forces 14 118 12 [1,8,10,11,0,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x366ad46cd4a0a94731320a40c51862883142),(119,p 0xd9ab51529282641cc3c62902946),(595,p 0x6cd5a8a94941320e61e3148),(119,p 0x6cd5a8a94941320e61a3148),(120,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step73989 : Forces 14 118 12 [1,8,10,0,11,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 84 [(2,p 0x366ad46cd4a0a94730939488e41862083102),(2,p 0x366ad46cd4a0a94730939488c41862083102),(1,p 0x366ad454a4a0890730739468841842082102),(5,p 0xd9ab51529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step73990 : Forces 14 118 12 [1,8,10,0,0,4,11,6,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step73991 : Forces 14 118 12 [1,8,10,0,0,4,0,6,11,7,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step73992 : Forces 14 118 12 [1,8,10,0,0,4,0,6,0,7,11,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step38868 : Forces 14 118 11 [1,8,10,0,0,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step73987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73988⟩, step73989⟩, True.intro⟩, step73990⟩, True.intro⟩, step73991⟩, True.intro⟩, step73992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38869 : Forces 14 118 11 [1,8,0,10,0,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step38870 : Forces 14 118 11 [1,8,0,0,10,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e612729134618830c2),(416,p 0x6cd5a8a94941320e60e728d24418820c2),(417,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step38871 : Forces 14 118 11 [1,8,0,0,0,4,10,6,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step38872 : Forces 14 118 11 [1,8,0,0,0,4,0,6,10,7,0,3,2] [] Required := by
  refine priced 9996 [(516,p 0x6cd5a86ad235682a51cc4cf34618830c2),(94,p 0x6cd5a86ad235682a51cc44d34418820c2),(47,p 0x366ad431692a51cc44d2c418820c2),(94,p 0x366ad431692a49cc44d2c418820c2),(258,p 0x1b356a2649cc34d24418820c2)] ?_
  decide +kernel

theorem step38873 : Forces 14 118 11 [1,8,0,0,0,4,0,6,0,7,10,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1729282641cc3cd24418820c2),(555,p 0x1729282241cc3cd24318818c2),(556,p 0x1529282241cc3cd24318818c2),(555,p 0x1525281e39cc34b24318818c2)] ?_
  decide +kernel

theorem step20932 : Forces 14 118 10 [1,8,0,0,0,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step38867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38868⟩, step38869⟩, step38870⟩, True.intro⟩, step38871⟩, True.intro⟩, step38872⟩, True.intro⟩, step38873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11146 : Forces 14 118 9 [1,8,0,0,0,4,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20932
  decide +kernel

theorem step20933 : Forces 14 118 10 [1,0,8,0,0,4,0,6,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73993 : Forces 14 118 12 [1,9,8,0,0,4,0,6,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step73994 : Forces 14 118 12 [1,9,8,11,0,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x366ad46cd4a0a94731320a40c51862883142),(119,p 0xd9ab51529282641cc3c62902946),(595,p 0x6cd5a8a94941320e61e3148),(119,p 0x6cd5a8a94941320e61a3148),(120,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step73995 : Forces 14 118 12 [1,9,8,0,11,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 84 [(2,p 0x366ad46cd4a0a94730939488e41862083102),(2,p 0x366ad46cd4a0a94730939488c41862083102),(1,p 0x366ad454a4a0890730739468841842082102),(5,p 0xd9ab51529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step73996 : Forces 14 118 12 [1,9,8,0,0,4,11,6,0,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step73997 : Forces 14 118 12 [1,9,8,0,0,4,0,6,11,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step73998 : Forces 14 118 12 [1,9,8,0,0,4,0,6,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step38874 : Forces 14 118 11 [1,9,8,0,0,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step73993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73994⟩, step73995⟩, True.intro⟩, step73996⟩, True.intro⟩, step73997⟩, True.intro⟩, step73998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20934 : Forces 14 118 10 [1,9,8,0,0,4,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38874
  decide +kernel

theorem step20935 : Forces 14 118 10 [1,0,8,9,0,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd5a8d96941528e62241481ca31a3082),(334,p 0x6cd5a8d96941524e622394818a3162882),(133,p 0x6cd5a8b94941320e61e314814a3122082),(600,p 0x366ad454a4a0990730f18a4122082),(133,p 0x366ad454a4a0890730d18a4122082),(400,p 0x25290a1082)] ?_
  decide +kernel

theorem step20936 : Forces 14 118 10 [1,0,8,0,9,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x6cd5a8d9a941528e61272911c831a3082),(178,p 0x6cd5a8d9a941524e610728f18831a3082),(476,p 0x6cd5a8a92941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step20937 : Forces 14 118 10 [1,0,8,0,0,4,9,6,0,7,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20938 : Forces 14 118 10 [1,0,8,0,0,4,0,6,9,7,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step20939 : Forces 14 118 10 [1,0,8,0,0,4,0,6,0,7,9,3,2] [] Required := by
  refine priced 10001 [(455,p 0x1b2d282a49cc44f1883162882),(272,p 0x1929282641cc3cd1883122082),(91,p 0x1529282641cc3cd1083122082),(273,p 0x1529282241cc3cd1083122082),(636,p 0x4c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step11147 : Forces 14 118 9 [1,0,8,0,0,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20934⟩, True.intro⟩, step20935⟩, step20936⟩, True.intro⟩, step20937⟩, True.intro⟩, step20938⟩, True.intro⟩, step20939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11148 : Forces 14 118 9 [1,0,0,8,0,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0xd9ab51b35282a51cc4c829069a3082),(28,p 0xd9ab51b35282a49cc4482906962882),(14,p 0xd9ab51b35282649cc3c62906922082),(111,p 0xd9ab51529282641cc3c62905922082),(681,p 0xd9ab51529282641cc3c62904922082),(14,p 0xd9ab51529282641cc3462904922082),(111,p 0xd9ab51529282241cc3462904922082)] ?_
  decide +kernel

theorem step11149 : Forces 14 118 9 [1,0,0,0,8,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11150 : Forces 14 118 9 [1,0,0,0,0,4,8,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab515292814938a49889e5922082),(416,p 0xd9ab515292812938949889a4922082),(417,p 0x6cd5a8a94940949c79a4922082),(417,p 0x6cd5a8a94940949c79a48e1882)] ?_
  decide +kernel

theorem step11151 : Forces 14 118 9 [1,0,0,0,0,4,0,6,8,7,0,3,2] [] Required := by
  refine priced 9998 [(94,p 0xd9ab50d5a46ad06cd398aa279a3082),(142,p 0xd9ab50d5a46ad054a39889e6962882),(519,p 0xd9ab50d5a45ad054939889e6962882),(141,p 0xd9ab50d5a45ad054939889a6922082),(1038,p 0x38a1082)] ?_
  decide +kernel

theorem step11152 : Forces 14 118 9 [1,0,0,0,0,4,0,6,0,7,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a5044839869a48e1882)] ?_
  decide +kernel

theorem step4744 : Forces 14 118 8 [1,0,0,0,0,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step11145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11146⟩, step11147⟩, step11148⟩, step11149⟩, True.intro⟩, step11150⟩, True.intro⟩, step11151⟩, True.intro⟩, step11152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11153 : Forces 14 118 9 [1,0,0,0,0,4,0,6,0,0,7,3,2] [8] Required := by
  refine priced 58 [(4,p 0xdb65a5054939889e6962882),(2,p 0xdaa52504c839879a4922082),(2,p 0xaa64a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73999 : Forces 14 118 12 [1,8,0,0,0,4,0,6,0,0,7,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step74000 : Forces 14 118 12 [1,8,11,0,0,4,0,6,0,0,7,3,2] [] Required := by
  refine priced 40 [(1,p 0x36d9a941324e62268c41842082102),(4,p 0x36a92941120e61a68841842082102),(4,p 0x2a99294111ce61a2108),(4,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step74001 : Forces 14 118 12 [1,8,0,11,0,4,0,6,0,0,7,3,2] [] Required := by
  refine priced 5 [(1,p 0x36a92941120e61a314824318818c2),(1,p 0x25290e738529418c6),(1,p 0x4a52)] ?_
  decide +kernel

theorem step74002 : Forces 14 118 12 [1,8,0,0,11,4,0,6,0,0,7,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b5494a0890730d24318818c2),(714,p 0x154c94a088e73091c318818c2),(2143,p 0xaa64a501ce71218c6)] ?_
  decide +kernel

theorem step74003 : Forces 14 118 12 [1,8,0,0,0,4,11,6,0,0,7,3,2] [] Required := by
  refine priced 10002 [(714,p 0xdaa4a503cb1c318818c2),(715,p 0xdaa4a503491c318818c2),(1428,p 0xaa64a503491c318818c2),(1429,p 0x154c94a069218c6)] ?_
  decide +kernel

theorem step74004 : Forces 14 118 12 [1,8,0,0,0,4,0,6,11,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c59218c6)] ?_
  decide +kernel

theorem step74005 : Forces 14 118 12 [1,8,0,0,0,4,0,6,0,11,7,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x1325282239cc3491c318818c2),(3334,p 0x2529162108)] ?_
  decide +kernel

theorem step38875 : Forces 14 118 11 [1,8,0,0,0,4,0,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step73999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74000⟩, step74001⟩, step74002⟩, True.intro⟩, step74003⟩, True.intro⟩, step74004⟩, step74005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20940 : Forces 14 118 10 [1,8,0,0,0,4,0,6,0,0,7,3,2] [] Required := by
  refine advance 10 12 ?_ step38875
  decide +kernel

theorem step11154 : Forces 14 118 9 [1,8,0,0,0,4,0,6,0,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step20940
  decide +kernel

theorem step11155 : Forces 14 118 9 [1,0,8,0,0,4,0,6,0,0,7,3,2] [] Required := by
  refine priced 10002 [(244,p 0x6db35282649cc44f18831a3082),(122,p 0x6db2d282649cc44d1883122082),(488,p 0x6d929282649cc44d1883122082),(975,p 0x5d325282239cc34910830e1882)] ?_
  decide +kernel

theorem step20941 : Forces 14 118 10 [1,0,0,8,0,4,0,6,0,0,7,3,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc4472906962882),(2,p 0x6d529282641cc3c62904922082),(2,p 0x154c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20942 : Forces 14 118 10 [1,9,0,8,0,4,0,6,0,0,7,3,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step20943 : Forces 14 118 10 [1,0,9,8,0,4,0,6,0,0,7,3,2] [] Required := by
  refine priced 40 [(5,p 0x36b94941324e61e314818a3122082),(1,p 0x36a92941120e61a314814a3122082),(1,p 0x4a521ce70a1082),(1,p 0x25290a1082)] ?_
  decide +kernel

theorem step20944 : Forces 14 118 10 [1,0,0,8,9,4,0,6,0,0,7,3,2] [] Required := by
  refine priced 10000 [(233,p 0x36d96941524e610728839079a3082),(465,p 0x36d96941524e61072873906962882),(232,p 0x36d96941324e61072873906962882),(1047,p 0xa1082)] ?_
  decide +kernel

theorem step20945 : Forces 14 118 10 [1,0,0,8,0,4,9,6,0,0,7,3,2] [] Required := by
  refine priced 10003 [(536,p 0x36c94940949c4a4c4472905922082),(893,p 0x1b54a4a04a4e3c62904922082),(357,p 0xaa64a5034529048a1082),(178,p 0x992940529438a1082),(179,p 0x25290a1082)] ?_
  decide +kernel

theorem step20946 : Forces 14 118 10 [1,0,0,8,0,4,0,6,9,0,7,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366a9235482a49cc4c829069a3082),(741,p 0x365a9229482649cc3c62905922082),(370,p 0x739c38a1082)] ?_
  decide +kernel

theorem step20947 : Forces 14 118 10 [1,0,0,8,0,4,0,6,0,9,7,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b31282a49cc4482906962882),(416,p 0x1929282649cc3c72905922082),(417,p 0x1525282641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step11156 : Forces 14 118 9 [1,0,0,8,0,4,0,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step20941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20942⟩, step20943⟩, True.intro⟩, step20944⟩, True.intro⟩, step20945⟩, True.intro⟩, step20946⟩, step20947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11157 : Forces 14 118 9 [1,0,0,0,8,4,0,6,0,0,7,3,2] [] Required := by
  refine collision 4 6 10 13 12 ?_
  decide +kernel

theorem step11158 : Forces 14 118 9 [1,0,0,0,0,4,8,6,0,0,7,3,2] [] Required := by
  refine collision 5 7 10 13 12 ?_
  decide +kernel

theorem step11159 : Forces 14 118 9 [1,0,0,0,0,4,0,6,8,0,7,3,2] [] Required := by
  refine priced 10001 [(106,p 0x6cd5246a905493989a26962882),(692,p 0x6cd5246a904c939899e6922082),(319,p 0x529444839869238a1082),(532,p 0x739c69238a1082),(1649,p 0x1238a1082)] ?_
  decide +kernel

theorem step11160 : Forces 14 118 9 [1,0,0,0,0,4,0,6,0,8,7,3,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a5044839869a48e1882)] ?_
  decide +kernel

theorem step4745 : Forces 14 118 8 [1,0,0,0,0,4,0,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step11153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11154⟩, step11155⟩, step11156⟩, step11157⟩, True.intro⟩, step11158⟩, True.intro⟩, step11159⟩, step11160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4746 : Forces 14 118 8 [1,0,0,0,0,4,0,0,6,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49754939889e6962882),(2,p 0x36d94a4954c839879a4922082),(2,p 0xd94a51344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20948 : Forces 14 118 10 [1,7,0,0,0,4,0,0,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
