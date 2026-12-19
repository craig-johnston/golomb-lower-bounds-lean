import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23369 : Forces 13 101 9 [1,2,0,0,5,0,0,7,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step23370 : Forces 13 101 9 [1,2,8,0,5,0,0,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step52236 : Forces 13 101 10 [1,2,0,8,5,0,0,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step52237 : Forces 13 101 10 [1,2,9,8,5,0,0,7,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step52238 : Forces 13 101 10 [1,2,0,8,5,9,0,7,0,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step169094 : Forces 13 101 12 [1,2,0,8,5,0,9,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169095 : Forces 13 101 12 [1,2,11,8,5,0,9,7,0,0,6,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step169096 : Forces 13 101 12 [1,2,0,8,5,11,9,7,0,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step169097 : Forces 13 101 12 [1,2,0,8,5,0,9,7,11,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48b520528e4c831441882c518828c2),(555,p 0xc98a48b520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step256582 : Forces 13 101 13 [1,2,0,8,5,0,9,7,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256583 : Forces 13 101 13 [1,2,12,8,5,0,9,7,0,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step256584 : Forces 13 101 13 [1,2,0,8,5,12,9,7,0,11,6,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step256585 : Forces 13 101 13 [1,2,0,8,5,0,9,7,12,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step169098 : Forces 13 101 12 [1,2,0,8,5,0,9,7,0,11,6,4] [] Required := by
  refine splitGap ?_ step256582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256583⟩, True.intro⟩, True.intro⟩, step256584⟩, True.intro⟩, True.intro⟩, step256585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103221 : Forces 13 101 11 [1,2,0,8,5,0,9,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step169094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169095⟩, True.intro⟩, True.intro⟩, step169096⟩, True.intro⟩, True.intro⟩, step169097⟩, step169098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52239 : Forces 13 101 10 [1,2,0,8,5,0,9,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103221
  decide +kernel

theorem step52240 : Forces 13 101 10 [1,2,0,8,5,0,0,7,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step169099 : Forces 13 101 12 [1,2,0,8,5,0,0,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step169100 : Forces 13 101 12 [1,2,11,8,5,0,0,7,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step256586 : Forces 13 101 13 [1,2,0,8,5,11,0,7,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256587 : Forces 13 101 13 [1,2,12,8,5,11,0,7,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step256588 : Forces 13 101 13 [1,2,0,8,5,11,12,7,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step256589 : Forces 13 101 13 [1,2,0,8,5,11,0,7,12,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step169101 : Forces 13 101 12 [1,2,0,8,5,11,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step256586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256588⟩, True.intro⟩, step256589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256590 : Forces 13 101 13 [1,2,0,8,5,0,11,7,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256591 : Forces 13 101 13 [1,2,12,8,5,0,11,7,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step404570 : Forces 13 101 15 [1,2,0,8,5,12,11,7,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404571 : Forces 13 101 15 [1,2,14,8,5,12,11,7,0,9,6,4] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step404572 : Forces 13 101 15 [1,2,0,8,5,12,11,7,14,9,6,4] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step350399 : Forces 13 101 14 [1,2,0,8,5,12,11,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step404570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256592 : Forces 13 101 13 [1,2,0,8,5,12,11,7,0,9,6,4] [] Required := by
  refine advance 3 5 ?_ step350399
  decide +kernel

theorem step256593 : Forces 13 101 13 [1,2,0,8,5,0,11,7,12,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step169102 : Forces 13 101 12 [1,2,0,8,5,0,11,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step256590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256591⟩, True.intro⟩, True.intro⟩, step256592⟩, True.intro⟩, True.intro⟩, step256593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169103 : Forces 13 101 12 [1,2,0,8,5,0,0,7,11,9,6,4] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2)] ?_
  decide +kernel

theorem step103222 : Forces 13 101 11 [1,2,0,8,5,0,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step169099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169100⟩, True.intro⟩, True.intro⟩, step169101⟩, step169102⟩, True.intro⟩, step169103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52241 : Forces 13 101 10 [1,2,0,8,5,0,0,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103222
  decide +kernel

theorem step23371 : Forces 13 101 9 [1,2,0,8,5,0,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step52236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52237⟩, True.intro⟩, True.intro⟩, step52238⟩, step52239⟩, True.intro⟩, step52240⟩, step52241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52242 : Forces 13 101 10 [1,2,0,0,5,8,0,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52243 : Forces 13 101 10 [1,2,9,0,5,8,0,7,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step52244 : Forces 13 101 10 [1,2,0,9,5,8,0,7,0,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step169104 : Forces 13 101 12 [1,2,0,0,5,8,9,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step169105 : Forces 13 101 12 [1,2,11,0,5,8,9,7,0,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step169106 : Forces 13 101 12 [1,2,0,11,5,8,9,7,0,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step256594 : Forces 13 101 13 [1,2,0,0,5,8,9,7,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step256595 : Forces 13 101 13 [1,2,12,0,5,8,9,7,11,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step256596 : Forces 13 101 13 [1,2,0,12,5,8,9,7,11,0,6,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step256597 : Forces 13 101 13 [1,2,0,0,5,8,9,7,11,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169107 : Forces 13 101 12 [1,2,0,0,5,8,9,7,11,0,6,4] [] Required := by
  refine splitGap ?_ step256594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256595⟩, step256596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169108 : Forces 13 101 12 [1,2,0,0,5,8,9,7,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step103223 : Forces 13 101 11 [1,2,0,0,5,8,9,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step169104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169105⟩, step169106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169107⟩, step169108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52245 : Forces 13 101 10 [1,2,0,0,5,8,9,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103223
  decide +kernel

theorem step169109 : Forces 13 101 12 [1,2,0,0,5,8,0,7,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step169110 : Forces 13 101 12 [1,2,11,0,5,8,0,7,9,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step169111 : Forces 13 101 12 [1,2,0,11,5,8,0,7,9,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step256598 : Forces 13 101 13 [1,2,0,0,5,8,11,7,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step256599 : Forces 13 101 13 [1,2,12,0,5,8,11,7,9,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step256600 : Forces 13 101 13 [1,2,0,12,5,8,11,7,9,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step256601 : Forces 13 101 13 [1,2,0,0,5,8,11,7,9,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step169112 : Forces 13 101 12 [1,2,0,0,5,8,11,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step256598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256599⟩, step256600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256602 : Forces 13 101 13 [1,2,0,0,5,8,0,7,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step256603 : Forces 13 101 13 [1,2,12,0,5,8,0,7,9,11,6,4] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step256604 : Forces 13 101 13 [1,2,0,12,5,8,0,7,9,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step256605 : Forces 13 101 13 [1,2,0,0,5,8,12,7,9,11,6,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step169113 : Forces 13 101 12 [1,2,0,0,5,8,0,7,9,11,6,4] [] Required := by
  refine splitGap ?_ step256602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256603⟩, step256604⟩, True.intro⟩, True.intro⟩, step256605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103224 : Forces 13 101 11 [1,2,0,0,5,8,0,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step169109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169110⟩, step169111⟩, True.intro⟩, True.intro⟩, step169112⟩, True.intro⟩, True.intro⟩, step169113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52246 : Forces 13 101 10 [1,2,0,0,5,8,0,7,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103224
  decide +kernel

theorem step169114 : Forces 13 101 12 [1,2,0,0,5,8,0,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step169115 : Forces 13 101 12 [1,2,11,0,5,8,0,7,0,9,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step256606 : Forces 13 101 13 [1,2,0,11,5,8,0,7,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256607 : Forces 13 101 13 [1,2,12,11,5,8,0,7,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step256608 : Forces 13 101 13 [1,2,0,11,5,8,12,7,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step256609 : Forces 13 101 13 [1,2,0,11,5,8,0,7,12,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step169116 : Forces 13 101 12 [1,2,0,11,5,8,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step256606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256608⟩, True.intro⟩, step256609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169117 : Forces 13 101 12 [1,2,0,0,5,8,11,7,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step256610 : Forces 13 101 13 [1,2,0,0,5,8,0,7,11,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step256611 : Forces 13 101 13 [1,2,12,0,5,8,0,7,11,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step404573 : Forces 13 101 15 [1,2,0,12,5,8,0,7,11,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step404574 : Forces 13 101 15 [1,2,14,12,5,8,0,7,11,9,6,4] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step404575 : Forces 13 101 15 [1,2,0,12,5,8,14,7,11,9,6,4] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step350400 : Forces 13 101 14 [1,2,0,12,5,8,0,7,11,9,6,4] [] Required := by
  refine splitGap ?_ step404573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256612 : Forces 13 101 13 [1,2,0,12,5,8,0,7,11,9,6,4] [] Required := by
  refine advance 4 6 ?_ step350400
  decide +kernel

theorem step256613 : Forces 13 101 13 [1,2,0,0,5,8,12,7,11,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step169118 : Forces 13 101 12 [1,2,0,0,5,8,0,7,11,9,6,4] [] Required := by
  refine splitGap ?_ step256610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256611⟩, step256612⟩, True.intro⟩, True.intro⟩, step256613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103225 : Forces 13 101 11 [1,2,0,0,5,8,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step169114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169115⟩, step169116⟩, True.intro⟩, True.intro⟩, step169117⟩, True.intro⟩, step169118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52247 : Forces 13 101 10 [1,2,0,0,5,8,0,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103225
  decide +kernel

theorem step23372 : Forces 13 101 9 [1,2,0,0,5,8,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step52242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52243⟩, step52244⟩, True.intro⟩, True.intro⟩, step52245⟩, True.intro⟩, step52246⟩, step52247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52248 : Forces 13 101 10 [1,2,0,0,5,0,8,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step52249 : Forces 13 101 10 [1,2,9,0,5,0,8,7,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step169119 : Forces 13 101 12 [1,2,0,9,5,0,8,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169120 : Forces 13 101 12 [1,2,11,9,5,0,8,7,0,0,6,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step256614 : Forces 13 101 13 [1,2,0,9,5,11,8,7,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step256615 : Forces 13 101 13 [1,2,12,9,5,11,8,7,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step256616 : Forces 13 101 13 [1,2,0,9,5,11,8,7,12,0,6,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step350401 : Forces 13 101 14 [1,2,0,9,5,11,8,7,0,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350402 : Forces 13 101 14 [1,2,13,9,5,11,8,7,0,12,6,4] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step350403 : Forces 13 101 14 [1,2,0,9,5,11,8,7,13,12,6,4] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step256617 : Forces 13 101 13 [1,2,0,9,5,11,8,7,0,12,6,4] [] Required := by
  refine splitGap ?_ step350401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169121 : Forces 13 101 12 [1,2,0,9,5,11,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step256614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256616⟩, step256617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169122 : Forces 13 101 12 [1,2,0,9,5,0,8,7,11,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step256618 : Forces 13 101 13 [1,2,0,9,5,0,8,7,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256619 : Forces 13 101 13 [1,2,12,9,5,0,8,7,0,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step256620 : Forces 13 101 13 [1,2,0,9,5,12,8,7,0,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step256621 : Forces 13 101 13 [1,2,0,9,5,0,8,7,12,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step169123 : Forces 13 101 12 [1,2,0,9,5,0,8,7,0,11,6,4] [] Required := by
  refine splitGap ?_ step256618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256619⟩, True.intro⟩, True.intro⟩, step256620⟩, True.intro⟩, True.intro⟩, step256621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103226 : Forces 13 101 11 [1,2,0,9,5,0,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step169119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169120⟩, True.intro⟩, True.intro⟩, step169121⟩, True.intro⟩, True.intro⟩, step169122⟩, step169123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52250 : Forces 13 101 10 [1,2,0,9,5,0,8,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103226
  decide +kernel

theorem step169124 : Forces 13 101 12 [1,2,0,0,5,9,8,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step169125 : Forces 13 101 12 [1,2,11,0,5,9,8,7,0,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step256622 : Forces 13 101 13 [1,2,0,11,5,9,8,7,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step256623 : Forces 13 101 13 [1,2,12,11,5,9,8,7,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step256624 : Forces 13 101 13 [1,2,0,11,5,9,8,7,12,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step256625 : Forces 13 101 13 [1,2,0,11,5,9,8,7,0,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169126 : Forces 13 101 12 [1,2,0,11,5,9,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step256622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256624⟩, step256625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256626 : Forces 13 101 13 [1,2,0,0,5,9,8,7,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step256627 : Forces 13 101 13 [1,2,12,0,5,9,8,7,11,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step256628 : Forces 13 101 13 [1,2,0,12,5,9,8,7,11,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step256629 : Forces 13 101 13 [1,2,0,0,5,9,8,7,11,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169127 : Forces 13 101 12 [1,2,0,0,5,9,8,7,11,0,6,4] [] Required := by
  refine splitGap ?_ step256626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256627⟩, step256628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169128 : Forces 13 101 12 [1,2,0,0,5,9,8,7,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step103227 : Forces 13 101 11 [1,2,0,0,5,9,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step169124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169125⟩, step169126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169127⟩, step169128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52251 : Forces 13 101 10 [1,2,0,0,5,9,8,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103227
  decide +kernel

theorem step169129 : Forces 13 101 12 [1,2,0,0,5,0,8,7,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step256630 : Forces 13 101 13 [1,2,11,0,5,0,8,7,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step256631 : Forces 13 101 13 [1,2,11,12,5,0,8,7,9,0,6,4] [] Required := by
  refine priced 10003 [(1429,p 0x64c52452904473143188),(1428,p 0x318c)] ?_
  decide +kernel

theorem step256632 : Forces 13 101 13 [1,2,11,0,5,12,8,7,9,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step256633 : Forces 13 101 13 [1,2,11,0,5,0,8,7,9,12,6,4] [] Required := by
  refine priced 11 [(1,p 0x4c831468a41852082902),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step169130 : Forces 13 101 12 [1,2,11,0,5,0,8,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step256630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step256631⟩, True.intro⟩, step256632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169131 : Forces 13 101 12 [1,2,0,11,5,0,8,7,9,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step169132 : Forces 13 101 12 [1,2,0,0,5,11,8,7,9,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step169133 : Forces 13 101 12 [1,2,0,0,5,0,8,7,9,11,6,4] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step103228 : Forces 13 101 11 [1,2,0,0,5,0,8,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step169129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169130⟩, step169131⟩, True.intro⟩, step169132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52252 : Forces 13 101 10 [1,2,0,0,5,0,8,7,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103228
  decide +kernel

theorem step52253 : Forces 13 101 10 [1,2,0,0,5,0,8,7,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step23373 : Forces 13 101 9 [1,2,0,0,5,0,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step52248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52249⟩, step52250⟩, True.intro⟩, step52251⟩, True.intro⟩, True.intro⟩, step52252⟩, step52253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52254 : Forces 13 101 10 [1,2,0,0,5,0,0,7,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step52255 : Forces 13 101 10 [1,2,9,0,5,0,0,7,8,0,6,4] [] Required := by
  refine priced 11 [(1,p 0x19314918a41344831468a41852082902),(2,p 0x14a5113463142108)] ?_
  decide +kernel

theorem step52256 : Forces 13 101 10 [1,2,0,9,5,0,0,7,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step169134 : Forces 13 101 12 [1,2,0,0,5,9,0,7,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step169135 : Forces 13 101 12 [1,2,11,0,5,9,0,7,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step256634 : Forces 13 101 13 [1,2,0,11,5,9,0,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step256635 : Forces 13 101 13 [1,2,12,11,5,9,0,7,8,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256636 : Forces 13 101 13 [1,2,0,11,5,9,12,7,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step350404 : Forces 13 101 14 [1,2,0,11,5,9,0,7,8,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step350405 : Forces 13 101 14 [1,2,13,11,5,9,0,7,8,12,6,4] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step350406 : Forces 13 101 14 [1,2,0,11,5,9,13,7,8,12,6,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step256637 : Forces 13 101 13 [1,2,0,11,5,9,0,7,8,12,6,4] [] Required := by
  refine splitGap ?_ step350404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169136 : Forces 13 101 12 [1,2,0,11,5,9,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step256634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256636⟩, True.intro⟩, True.intro⟩, step256637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256638 : Forces 13 101 13 [1,2,0,0,5,9,11,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step256639 : Forces 13 101 13 [1,2,12,0,5,9,11,7,8,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256640 : Forces 13 101 13 [1,2,0,12,5,9,11,7,8,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step256641 : Forces 13 101 13 [1,2,0,0,5,9,11,7,8,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step169137 : Forces 13 101 12 [1,2,0,0,5,9,11,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step256638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256639⟩, step256640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256642 : Forces 13 101 13 [1,2,0,0,5,9,0,7,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step256643 : Forces 13 101 13 [1,2,12,0,5,9,0,7,8,11,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256644 : Forces 13 101 13 [1,2,0,12,5,9,0,7,8,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step256645 : Forces 13 101 13 [1,2,0,0,5,9,12,7,8,11,6,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step169138 : Forces 13 101 12 [1,2,0,0,5,9,0,7,8,11,6,4] [] Required := by
  refine splitGap ?_ step256642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256643⟩, step256644⟩, True.intro⟩, True.intro⟩, step256645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103229 : Forces 13 101 11 [1,2,0,0,5,9,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step169134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169135⟩, step169136⟩, True.intro⟩, True.intro⟩, step169137⟩, True.intro⟩, True.intro⟩, step169138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52257 : Forces 13 101 10 [1,2,0,0,5,9,0,7,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103229
  decide +kernel

theorem step169139 : Forces 13 101 12 [1,2,0,0,5,0,9,7,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step256646 : Forces 13 101 13 [1,2,11,0,5,0,9,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step256647 : Forces 13 101 13 [1,2,11,12,5,0,9,7,8,0,6,4] [] Required := by
  refine priced 10003 [(1429,p 0x64c52452904473143188),(1428,p 0x318c)] ?_
  decide +kernel

theorem step256648 : Forces 13 101 13 [1,2,11,0,5,12,9,7,8,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step256649 : Forces 13 101 13 [1,2,11,0,5,0,9,7,8,12,6,4] [] Required := by
  refine priced 11 [(1,p 0x4c831468a41852082902),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step169140 : Forces 13 101 12 [1,2,11,0,5,0,9,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step256646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step256647⟩, True.intro⟩, step256648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169141 : Forces 13 101 12 [1,2,0,11,5,0,9,7,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step169142 : Forces 13 101 12 [1,2,0,0,5,11,9,7,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step169143 : Forces 13 101 12 [1,2,0,0,5,0,9,7,8,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step103230 : Forces 13 101 11 [1,2,0,0,5,0,9,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step169139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169140⟩, step169141⟩, True.intro⟩, step169142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52258 : Forces 13 101 10 [1,2,0,0,5,0,9,7,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103230
  decide +kernel

theorem step52259 : Forces 13 101 10 [1,2,0,0,5,0,0,7,8,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23374 : Forces 13 101 9 [1,2,0,0,5,0,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step52254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52255⟩, step52256⟩, True.intro⟩, step52257⟩, step52258⟩, True.intro⟩, True.intro⟩, step52259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52260 : Forces 13 101 10 [1,2,0,0,5,0,0,7,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step52261 : Forces 13 101 10 [1,2,9,0,5,0,0,7,0,8,6,4] [] Required := by
  refine priced 9999 [(769,p 0xc96941344831468a41852082902),(769,p 0x99294113463142908),(770,p 0x99294113463142108),(769,p 0x1294913463142108)] ?_
  decide +kernel

theorem step52262 : Forces 13 101 10 [1,2,0,9,5,0,0,7,0,8,6,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step52263 : Forces 13 101 10 [1,2,0,0,5,9,0,7,0,8,6,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step169144 : Forces 13 101 12 [1,2,0,0,5,0,9,7,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step169145 : Forces 13 101 12 [1,2,11,0,5,0,9,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step169146 : Forces 13 101 12 [1,2,0,11,5,0,9,7,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step169147 : Forces 13 101 12 [1,2,0,0,5,11,9,7,0,8,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step169148 : Forces 13 101 12 [1,2,0,0,5,0,9,7,11,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step103231 : Forces 13 101 11 [1,2,0,0,5,0,9,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step169144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169145⟩, step169146⟩, True.intro⟩, step169147⟩, True.intro⟩, True.intro⟩, step169148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52264 : Forces 13 101 10 [1,2,0,0,5,0,9,7,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step103231
  decide +kernel

theorem step52265 : Forces 13 101 10 [1,2,0,0,5,0,0,7,9,8,6,4] [] Required := by
  refine priced 9999 [(333,p 0x2e990628f2c518828c2),(667,p 0x2a890628d2c518828c2),(333,p 0x2278c628b1c318818c2),(1334,p 0x318c)] ?_
  decide +kernel

theorem step23375 : Forces 13 101 9 [1,2,0,0,5,0,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step52260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52261⟩, step52262⟩, True.intro⟩, step52263⟩, step52264⟩, True.intro⟩, step52265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10770 : Forces 13 101 8 [1,2,0,0,5,0,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step23369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23370⟩, step23371⟩, True.intro⟩, step23372⟩, step23373⟩, True.intro⟩, step23374⟩, step23375⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
