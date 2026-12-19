import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31959 : Forces 14 118 11 [1,3,0,0,6,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step31960 : Forces 14 118 11 [1,3,10,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step59268 : Forces 14 118 12 [1,3,0,10,6,0,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step59269 : Forces 14 118 12 [1,3,11,10,6,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step59270 : Forces 14 118 12 [1,3,0,10,6,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c18c6)] ?_
  decide +kernel

theorem step101724 : Forces 14 118 13 [1,3,0,10,6,0,11,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step101725 : Forces 14 118 13 [1,3,12,10,6,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165750 : Forces 14 118 15 [1,3,0,10,6,12,11,9,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step165751 : Forces 14 118 15 [1,3,14,10,6,12,11,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step165752 : Forces 14 118 15 [1,3,0,10,6,12,11,9,14,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step165753 : Forces 14 118 15 [1,3,0,10,6,12,11,9,0,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step142038 : Forces 14 118 14 [1,3,0,10,6,12,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step165750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165752⟩, step165753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101726 : Forces 14 118 13 [1,3,0,10,6,12,11,9,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142038
  decide +kernel

theorem step165754 : Forces 14 118 15 [1,3,0,10,6,0,11,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165755 : Forces 14 118 15 [1,3,14,10,6,0,11,9,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step165756 : Forces 14 118 15 [1,3,0,10,6,14,11,9,12,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step165757 : Forces 14 118 15 [1,3,0,10,6,0,11,9,12,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step142039 : Forces 14 118 14 [1,3,0,10,6,0,11,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165755⟩, True.intro⟩, True.intro⟩, step165756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101727 : Forces 14 118 13 [1,3,0,10,6,0,11,9,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142039
  decide +kernel

theorem step101728 : Forces 14 118 13 [1,3,0,10,6,0,11,9,0,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step59271 : Forces 14 118 12 [1,3,0,10,6,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step101724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101725⟩, True.intro⟩, True.intro⟩, step101726⟩, True.intro⟩, True.intro⟩, step101727⟩, step101728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101729 : Forces 14 118 13 [1,3,0,10,6,0,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step101730 : Forces 14 118 13 [1,3,12,10,6,0,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165758 : Forces 14 118 15 [1,3,0,10,6,12,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165759 : Forces 14 118 15 [1,3,14,10,6,12,0,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step185459 : Forces 14 118 18 [1,3,0,10,6,12,14,9,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185460 : Forces 14 118 18 [1,3,17,10,6,12,14,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185461 : Forces 14 118 18 [1,3,0,10,6,12,14,9,11,17,8,5,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step182276 : Forces 14 118 17 [1,3,0,10,6,12,14,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step185459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176196 : Forces 14 118 16 [1,3,0,10,6,12,14,9,11,0,8,5,2] [] Required := by
  refine advance 3 5 ?_ step182276
  decide +kernel

theorem step165760 : Forces 14 118 15 [1,3,0,10,6,12,14,9,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176196
  decide +kernel

theorem step165761 : Forces 14 118 15 [1,3,0,10,6,12,0,9,11,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x990730839439c82c518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step142040 : Forces 14 118 14 [1,3,0,10,6,12,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165760⟩, True.intro⟩, True.intro⟩, step165761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101731 : Forces 14 118 13 [1,3,0,10,6,12,0,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142040
  decide +kernel

theorem step165762 : Forces 14 118 15 [1,3,0,10,6,0,12,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165763 : Forces 14 118 15 [1,3,14,10,6,0,12,9,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step165764 : Forces 14 118 15 [1,3,0,10,6,14,12,9,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step165765 : Forces 14 118 15 [1,3,0,10,6,0,12,9,11,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step142041 : Forces 14 118 14 [1,3,0,10,6,0,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165763⟩, True.intro⟩, True.intro⟩, step165764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101732 : Forces 14 118 13 [1,3,0,10,6,0,12,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142041
  decide +kernel

theorem step101733 : Forces 14 118 13 [1,3,0,10,6,0,0,9,11,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step59272 : Forces 14 118 12 [1,3,0,10,6,0,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step101729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101730⟩, True.intro⟩, True.intro⟩, step101731⟩, step101732⟩, True.intro⟩, True.intro⟩, step101733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59273 : Forces 14 118 12 [1,3,0,10,6,0,0,9,0,11,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xd96941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31961 : Forces 14 118 11 [1,3,0,10,6,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step59268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59269⟩, True.intro⟩, True.intro⟩, step59270⟩, step59271⟩, True.intro⟩, step59272⟩, step59273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59274 : Forces 14 118 12 [1,3,0,0,6,10,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step59275 : Forces 14 118 12 [1,3,11,0,6,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step59276 : Forces 14 118 12 [1,3,0,11,6,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c18c6)] ?_
  decide +kernel

theorem step59277 : Forces 14 118 12 [1,3,0,0,6,10,11,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(3334,p 0x5494a42108)] ?_
  decide +kernel

theorem step101734 : Forces 14 118 13 [1,3,0,0,6,10,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step101735 : Forces 14 118 13 [1,3,12,0,6,10,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165766 : Forces 14 118 15 [1,3,0,12,6,10,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165767 : Forces 14 118 15 [1,3,14,12,6,10,0,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step185462 : Forces 14 118 18 [1,3,0,12,6,10,14,9,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185463 : Forces 14 118 18 [1,3,17,12,6,10,14,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185464 : Forces 14 118 18 [1,3,0,12,6,10,14,9,11,17,8,5,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step182277 : Forces 14 118 17 [1,3,0,12,6,10,14,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step185462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176197 : Forces 14 118 16 [1,3,0,12,6,10,14,9,11,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step182277
  decide +kernel

theorem step165768 : Forces 14 118 15 [1,3,0,12,6,10,14,9,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176197
  decide +kernel

theorem step185465 : Forces 14 118 18 [1,3,0,12,6,10,0,9,11,14,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step185466 : Forces 14 118 18 [1,3,17,12,6,10,0,9,11,14,8,5,2] [] Required := by
  refine collision 2 4 9 13 29 ?_
  decide +kernel

theorem step185467 : Forces 14 118 18 [1,3,0,12,6,10,17,9,11,14,8,5,2] [] Required := by
  refine collision 5 7 9 12 27 ?_
  decide +kernel

theorem step182278 : Forces 14 118 17 [1,3,0,12,6,10,0,9,11,14,8,5,2] [] Required := by
  refine splitGap ?_ step185465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176198 : Forces 14 118 16 [1,3,0,12,6,10,0,9,11,14,8,5,2] [] Required := by
  refine advance 4 6 ?_ step182278
  decide +kernel

theorem step165769 : Forces 14 118 15 [1,3,0,12,6,10,0,9,11,14,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176198
  decide +kernel

theorem step142042 : Forces 14 118 14 [1,3,0,12,6,10,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165768⟩, True.intro⟩, True.intro⟩, step165769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101736 : Forces 14 118 13 [1,3,0,12,6,10,0,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142042
  decide +kernel

theorem step165770 : Forces 14 118 15 [1,3,0,0,6,10,12,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step165771 : Forces 14 118 15 [1,3,14,0,6,10,12,9,11,0,8,5,2] [] Required := by
  refine priced 5 [(2,p 0xb5282108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step165772 : Forces 14 118 15 [1,3,0,14,6,10,12,9,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step165773 : Forces 14 118 15 [1,3,0,0,6,10,12,9,11,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step142043 : Forces 14 118 14 [1,3,0,0,6,10,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165771⟩, step165772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101737 : Forces 14 118 13 [1,3,0,0,6,10,12,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142043
  decide +kernel

theorem step101738 : Forces 14 118 13 [1,3,0,0,6,10,0,9,11,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step59278 : Forces 14 118 12 [1,3,0,0,6,10,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step101734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101735⟩, step101736⟩, True.intro⟩, True.intro⟩, step101737⟩, True.intro⟩, True.intro⟩, step101738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59279 : Forces 14 118 12 [1,3,0,0,6,10,0,9,0,11,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x5494a088e730d1c318818c2)] ?_
  decide +kernel

theorem step31962 : Forces 14 118 11 [1,3,0,0,6,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step59274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59275⟩, step59276⟩, True.intro⟩, True.intro⟩, step59277⟩, True.intro⟩, step59278⟩, step59279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59280 : Forces 14 118 12 [1,3,0,0,6,0,10,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step59281 : Forces 14 118 12 [1,3,11,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step101739 : Forces 14 118 13 [1,3,0,11,6,0,10,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step101740 : Forces 14 118 13 [1,3,12,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165774 : Forces 14 118 15 [1,3,0,11,6,12,10,9,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step165775 : Forces 14 118 15 [1,3,14,11,6,12,10,9,0,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step182279 : Forces 14 118 17 [1,3,0,11,6,12,10,9,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182280 : Forces 14 118 17 [1,3,16,11,6,12,10,9,14,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step182281 : Forces 14 118 17 [1,3,0,11,6,12,10,9,14,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step176199 : Forces 14 118 16 [1,3,0,11,6,12,10,9,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step182279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165776 : Forces 14 118 15 [1,3,0,11,6,12,10,9,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176199
  decide +kernel

theorem step165777 : Forces 14 118 15 [1,3,0,11,6,12,10,9,0,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step142044 : Forces 14 118 14 [1,3,0,11,6,12,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step165774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165776⟩, step165777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101741 : Forces 14 118 13 [1,3,0,11,6,12,10,9,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142044
  decide +kernel

theorem step165778 : Forces 14 118 15 [1,3,0,11,6,0,10,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165779 : Forces 14 118 15 [1,3,14,11,6,0,10,9,12,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step165780 : Forces 14 118 15 [1,3,0,11,6,14,10,9,12,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step182282 : Forces 14 118 17 [1,3,0,11,6,0,10,9,12,14,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step182283 : Forces 14 118 17 [1,3,16,11,6,0,10,9,12,14,8,5,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step182284 : Forces 14 118 17 [1,3,0,11,6,16,10,9,12,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step176200 : Forces 14 118 16 [1,3,0,11,6,0,10,9,12,14,8,5,2] [] Required := by
  refine splitGap ?_ step182282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182283⟩, True.intro⟩, True.intro⟩, step182284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165781 : Forces 14 118 15 [1,3,0,11,6,0,10,9,12,14,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176200
  decide +kernel

theorem step142045 : Forces 14 118 14 [1,3,0,11,6,0,10,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165779⟩, True.intro⟩, True.intro⟩, step165780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101742 : Forces 14 118 13 [1,3,0,11,6,0,10,9,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142045
  decide +kernel

theorem step165782 : Forces 14 118 15 [1,3,0,11,6,0,10,9,0,12,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step165783 : Forces 14 118 15 [1,3,14,11,6,0,10,9,0,12,8,5,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step165784 : Forces 14 118 15 [1,3,0,11,6,14,10,9,0,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step165785 : Forces 14 118 15 [1,3,0,11,6,0,10,9,14,12,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step142046 : Forces 14 118 14 [1,3,0,11,6,0,10,9,0,12,8,5,2] [] Required := by
  refine splitGap ?_ step165782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165783⟩, True.intro⟩, True.intro⟩, step165784⟩, True.intro⟩, True.intro⟩, step165785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101743 : Forces 14 118 13 [1,3,0,11,6,0,10,9,0,12,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142046
  decide +kernel

theorem step59282 : Forces 14 118 12 [1,3,0,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step101739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101740⟩, True.intro⟩, True.intro⟩, step101741⟩, True.intro⟩, True.intro⟩, step101742⟩, step101743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101744 : Forces 14 118 13 [1,3,0,0,6,11,10,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb65a50292712930f34518828c2),(2,p 0x6d5292812938d24418820c2),(2,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step101745 : Forces 14 118 13 [1,3,12,0,6,11,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165786 : Forces 14 118 15 [1,3,0,12,6,11,10,9,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step165787 : Forces 14 118 15 [1,3,14,12,6,11,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step182285 : Forces 14 118 17 [1,3,0,12,6,11,10,9,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182286 : Forces 14 118 17 [1,3,16,12,6,11,10,9,14,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step182287 : Forces 14 118 17 [1,3,0,12,6,11,10,9,14,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step176201 : Forces 14 118 16 [1,3,0,12,6,11,10,9,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step182285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165788 : Forces 14 118 15 [1,3,0,12,6,11,10,9,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176201
  decide +kernel

theorem step165789 : Forces 14 118 15 [1,3,0,12,6,11,10,9,0,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step142047 : Forces 14 118 14 [1,3,0,12,6,11,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step165786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165788⟩, step165789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101746 : Forces 14 118 13 [1,3,0,12,6,11,10,9,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142047
  decide +kernel

theorem step101747 : Forces 14 118 13 [1,3,0,0,6,11,10,9,12,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step101748 : Forces 14 118 13 [1,3,0,0,6,11,10,9,0,12,8,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step59283 : Forces 14 118 12 [1,3,0,0,6,11,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step101744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101745⟩, step101746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101747⟩, step101748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101749 : Forces 14 118 13 [1,3,0,0,6,0,10,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step101750 : Forces 14 118 13 [1,3,12,0,6,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165790 : Forces 14 118 15 [1,3,0,12,6,0,10,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165791 : Forces 14 118 15 [1,3,14,12,6,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step165792 : Forces 14 118 15 [1,3,0,12,6,14,10,9,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step165793 : Forces 14 118 15 [1,3,0,12,6,0,10,9,11,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step142048 : Forces 14 118 14 [1,3,0,12,6,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165791⟩, True.intro⟩, True.intro⟩, step165792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101751 : Forces 14 118 13 [1,3,0,12,6,0,10,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142048
  decide +kernel

theorem step165794 : Forces 14 118 15 [1,3,0,0,6,12,10,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step165795 : Forces 14 118 15 [1,3,14,0,6,12,10,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step165796 : Forces 14 118 15 [1,3,0,14,6,12,10,9,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step165797 : Forces 14 118 15 [1,3,0,0,6,12,10,9,11,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step142049 : Forces 14 118 14 [1,3,0,0,6,12,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165795⟩, step165796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101752 : Forces 14 118 13 [1,3,0,0,6,12,10,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142049
  decide +kernel

theorem step101753 : Forces 14 118 13 [1,3,0,0,6,0,10,9,11,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step59284 : Forces 14 118 12 [1,3,0,0,6,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step101749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101750⟩, step101751⟩, True.intro⟩, step101752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59285 : Forces 14 118 12 [1,3,0,0,6,0,10,9,0,11,8,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step31963 : Forces 14 118 11 [1,3,0,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step59280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59281⟩, step59282⟩, True.intro⟩, step59283⟩, True.intro⟩, True.intro⟩, step59284⟩, step59285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59286 : Forces 14 118 12 [1,3,0,0,6,0,0,9,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step59287 : Forces 14 118 12 [1,3,11,0,6,0,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step101754 : Forces 14 118 13 [1,3,0,11,6,0,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step101755 : Forces 14 118 13 [1,3,12,11,6,0,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165798 : Forces 14 118 15 [1,3,0,11,6,12,0,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165799 : Forces 14 118 15 [1,3,14,11,6,12,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step182288 : Forces 14 118 17 [1,3,0,11,6,12,14,9,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182289 : Forces 14 118 17 [1,3,16,11,6,12,14,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182290 : Forces 14 118 17 [1,3,0,11,6,12,14,9,10,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step176202 : Forces 14 118 16 [1,3,0,11,6,12,14,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step182288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165800 : Forces 14 118 15 [1,3,0,11,6,12,14,9,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176202
  decide +kernel

theorem step165801 : Forces 14 118 15 [1,3,0,11,6,12,0,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step142050 : Forces 14 118 14 [1,3,0,11,6,12,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165800⟩, True.intro⟩, True.intro⟩, step165801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101756 : Forces 14 118 13 [1,3,0,11,6,12,0,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142050
  decide +kernel

theorem step165802 : Forces 14 118 15 [1,3,0,11,6,0,12,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165803 : Forces 14 118 15 [1,3,14,11,6,0,12,9,10,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step165804 : Forces 14 118 15 [1,3,0,11,6,14,12,9,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165805 : Forces 14 118 15 [1,3,0,11,6,0,12,9,10,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step142051 : Forces 14 118 14 [1,3,0,11,6,0,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165803⟩, True.intro⟩, True.intro⟩, step165804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101757 : Forces 14 118 13 [1,3,0,11,6,0,12,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142051
  decide +kernel

theorem step101758 : Forces 14 118 13 [1,3,0,11,6,0,0,9,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step59288 : Forces 14 118 12 [1,3,0,11,6,0,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step101754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101755⟩, True.intro⟩, True.intro⟩, step101756⟩, step101757⟩, True.intro⟩, True.intro⟩, step101758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101759 : Forces 14 118 13 [1,3,0,0,6,11,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step101760 : Forces 14 118 13 [1,3,12,0,6,11,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165806 : Forces 14 118 15 [1,3,0,12,6,11,0,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165807 : Forces 14 118 15 [1,3,14,12,6,11,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step182291 : Forces 14 118 17 [1,3,0,12,6,11,14,9,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182292 : Forces 14 118 17 [1,3,16,12,6,11,14,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182293 : Forces 14 118 17 [1,3,0,12,6,11,14,9,10,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step176203 : Forces 14 118 16 [1,3,0,12,6,11,14,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step182291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165808 : Forces 14 118 15 [1,3,0,12,6,11,14,9,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176203
  decide +kernel

theorem step165809 : Forces 14 118 15 [1,3,0,12,6,11,0,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step142052 : Forces 14 118 14 [1,3,0,12,6,11,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165808⟩, True.intro⟩, True.intro⟩, step165809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101761 : Forces 14 118 13 [1,3,0,12,6,11,0,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142052
  decide +kernel

theorem step165810 : Forces 14 118 15 [1,3,0,0,6,11,12,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step165811 : Forces 14 118 15 [1,3,14,0,6,11,12,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step165812 : Forces 14 118 15 [1,3,0,14,6,11,12,9,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165813 : Forces 14 118 15 [1,3,0,0,6,11,12,9,10,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step142053 : Forces 14 118 14 [1,3,0,0,6,11,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165811⟩, step165812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101762 : Forces 14 118 13 [1,3,0,0,6,11,12,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142053
  decide +kernel

theorem step101763 : Forces 14 118 13 [1,3,0,0,6,11,0,9,10,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x1524e610728f34518828c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step59289 : Forces 14 118 12 [1,3,0,0,6,11,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step101759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101760⟩, step101761⟩, True.intro⟩, True.intro⟩, step101762⟩, True.intro⟩, True.intro⟩, step101763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101764 : Forces 14 118 13 [1,3,0,0,6,0,11,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step101765 : Forces 14 118 13 [1,3,12,0,6,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165814 : Forces 14 118 15 [1,3,0,12,6,0,11,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165815 : Forces 14 118 15 [1,3,14,12,6,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step165816 : Forces 14 118 15 [1,3,0,12,6,14,11,9,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step165817 : Forces 14 118 15 [1,3,0,12,6,0,11,9,10,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step142054 : Forces 14 118 14 [1,3,0,12,6,0,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165815⟩, True.intro⟩, True.intro⟩, step165816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101766 : Forces 14 118 13 [1,3,0,12,6,0,11,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142054
  decide +kernel

theorem step165818 : Forces 14 118 15 [1,3,0,0,6,12,11,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step165819 : Forces 14 118 15 [1,3,14,0,6,12,11,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step165820 : Forces 14 118 15 [1,3,0,14,6,12,11,9,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step165821 : Forces 14 118 15 [1,3,0,0,6,12,11,9,10,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step142055 : Forces 14 118 14 [1,3,0,0,6,12,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165819⟩, step165820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101767 : Forces 14 118 13 [1,3,0,0,6,12,11,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142055
  decide +kernel

theorem step101768 : Forces 14 118 13 [1,3,0,0,6,0,11,9,10,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step59290 : Forces 14 118 12 [1,3,0,0,6,0,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step101764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101765⟩, step101766⟩, True.intro⟩, step101767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59291 : Forces 14 118 12 [1,3,0,0,6,0,0,9,10,11,8,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step31964 : Forces 14 118 11 [1,3,0,0,6,0,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step59286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59287⟩, step59288⟩, True.intro⟩, step59289⟩, step59290⟩, True.intro⟩, True.intro⟩, step59291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31965 : Forces 14 118 11 [1,3,0,0,6,0,0,9,0,10,8,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1b2d2826890628f2c518828c2),(1333,p 0x1525282278c628b1c318818c2),(667,p 0x3c63182108)] ?_
  decide +kernel

theorem step17365 : Forces 14 118 10 [1,3,0,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step31959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31960⟩, step31961⟩, True.intro⟩, step31962⟩, step31963⟩, True.intro⟩, step31964⟩, step31965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
