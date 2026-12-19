import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45529 : Forces 13 101 9 [2,1,0,0,7,0,0,6,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step45530 : Forces 13 101 9 [2,1,8,0,7,0,0,6,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157165 : Forces 13 101 11 [2,1,0,8,7,0,0,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step157166 : Forces 13 101 11 [2,1,10,8,7,0,0,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step239631 : Forces 13 101 12 [2,1,0,8,7,10,0,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step239632 : Forces 13 101 12 [2,1,11,8,7,10,0,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step239633 : Forces 13 101 12 [2,1,0,8,7,10,11,6,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step239634 : Forces 13 101 12 [2,1,0,8,7,10,0,6,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step335064 : Forces 13 101 13 [2,1,0,8,7,10,0,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step335065 : Forces 13 101 13 [2,1,12,8,7,10,0,6,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step396829 : Forces 13 101 14 [2,1,0,8,7,10,12,6,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396830 : Forces 13 101 14 [2,1,13,8,7,10,12,6,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396831 : Forces 13 101 14 [2,1,0,8,7,10,12,6,13,11,5,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step335066 : Forces 13 101 13 [2,1,0,8,7,10,12,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step396829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396832 : Forces 13 101 14 [2,1,0,8,7,10,0,6,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step396833 : Forces 13 101 14 [2,1,13,8,7,10,0,6,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396834 : Forces 13 101 14 [2,1,0,8,7,10,13,6,12,11,5,4] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step335067 : Forces 13 101 13 [2,1,0,8,7,10,0,6,12,11,5,4] [] Required := by
  refine splitGap ?_ step396832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239635 : Forces 13 101 12 [2,1,0,8,7,10,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335066⟩, True.intro⟩, step335067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157167 : Forces 13 101 11 [2,1,0,8,7,10,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239633⟩, True.intro⟩, step239634⟩, step239635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239636 : Forces 13 101 12 [2,1,0,8,7,0,10,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step239637 : Forces 13 101 12 [2,1,11,8,7,0,10,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step335068 : Forces 13 101 13 [2,1,0,8,7,11,10,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335069 : Forces 13 101 13 [2,1,12,8,7,11,10,6,0,0,5,4] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step335070 : Forces 13 101 13 [2,1,0,8,7,11,10,6,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step335071 : Forces 13 101 13 [2,1,0,8,7,11,10,6,0,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239638 : Forces 13 101 12 [2,1,0,8,7,11,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step335068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335070⟩, step335071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239639 : Forces 13 101 12 [2,1,0,8,7,0,10,6,11,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step239640 : Forces 13 101 12 [2,1,0,8,7,0,10,6,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157168 : Forces 13 101 11 [2,1,0,8,7,0,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239637⟩, True.intro⟩, True.intro⟩, step239638⟩, True.intro⟩, True.intro⟩, step239639⟩, step239640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157169 : Forces 13 101 11 [2,1,0,8,7,0,0,6,10,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step157170 : Forces 13 101 11 [2,1,0,8,7,0,0,6,0,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step93710 : Forces 13 101 10 [2,1,0,8,7,0,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step157165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157166⟩, True.intro⟩, True.intro⟩, step157167⟩, step157168⟩, True.intro⟩, step157169⟩, step157170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45531 : Forces 13 101 9 [2,1,0,8,7,0,0,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93710
  decide +kernel

theorem step157171 : Forces 13 101 11 [2,1,0,0,7,8,0,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step157172 : Forces 13 101 11 [2,1,10,0,7,8,0,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step239641 : Forces 13 101 12 [2,1,0,10,7,8,0,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step239642 : Forces 13 101 12 [2,1,11,10,7,8,0,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step239643 : Forces 13 101 12 [2,1,0,10,7,8,11,6,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step239644 : Forces 13 101 12 [2,1,0,10,7,8,0,6,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step335072 : Forces 13 101 13 [2,1,0,10,7,8,0,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step335073 : Forces 13 101 13 [2,1,12,10,7,8,0,6,0,11,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335074 : Forces 13 101 13 [2,1,0,10,7,8,12,6,0,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step396835 : Forces 13 101 14 [2,1,0,10,7,8,0,6,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step396836 : Forces 13 101 14 [2,1,13,10,7,8,0,6,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396837 : Forces 13 101 14 [2,1,0,10,7,8,13,6,12,11,5,4] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step335075 : Forces 13 101 13 [2,1,0,10,7,8,0,6,12,11,5,4] [] Required := by
  refine splitGap ?_ step396835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239645 : Forces 13 101 12 [2,1,0,10,7,8,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335074⟩, True.intro⟩, step335075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157173 : Forces 13 101 11 [2,1,0,10,7,8,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239643⟩, True.intro⟩, step239644⟩, step239645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239646 : Forces 13 101 12 [2,1,0,0,7,8,10,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239647 : Forces 13 101 12 [2,1,11,0,7,8,10,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step239648 : Forces 13 101 12 [2,1,0,11,7,8,10,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step335076 : Forces 13 101 13 [2,1,0,0,7,8,10,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335077 : Forces 13 101 13 [2,1,12,0,7,8,10,6,11,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335078 : Forces 13 101 13 [2,1,0,12,7,8,10,6,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step335079 : Forces 13 101 13 [2,1,0,0,7,8,10,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239649 : Forces 13 101 12 [2,1,0,0,7,8,10,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step335076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335077⟩, step335078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239650 : Forces 13 101 12 [2,1,0,0,7,8,10,6,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157174 : Forces 13 101 11 [2,1,0,0,7,8,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239647⟩, step239648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239649⟩, step239650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239651 : Forces 13 101 12 [2,1,0,0,7,8,0,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step239652 : Forces 13 101 12 [2,1,11,0,7,8,0,6,10,0,5,4] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520a92730939478c41862083102),(1111,p 0x16a50839c2108),(555,p 0x16a50739c2108),(1111,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step335080 : Forces 13 101 13 [2,1,0,11,7,8,0,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335081 : Forces 13 101 13 [2,1,12,11,7,8,0,6,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335082 : Forces 13 101 13 [2,1,0,11,7,8,12,6,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step396838 : Forces 13 101 14 [2,1,0,11,7,8,0,6,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step396839 : Forces 13 101 14 [2,1,13,11,7,8,0,6,10,12,5,4] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step396840 : Forces 13 101 14 [2,1,0,11,7,8,13,6,10,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step335083 : Forces 13 101 13 [2,1,0,11,7,8,0,6,10,12,5,4] [] Required := by
  refine splitGap ?_ step396838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239653 : Forces 13 101 12 [2,1,0,11,7,8,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335082⟩, True.intro⟩, True.intro⟩, step335083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335084 : Forces 13 101 13 [2,1,0,0,7,8,11,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335085 : Forces 13 101 13 [2,1,12,0,7,8,11,6,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335086 : Forces 13 101 13 [2,1,0,12,7,8,11,6,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step335087 : Forces 13 101 13 [2,1,0,0,7,8,11,6,10,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239654 : Forces 13 101 12 [2,1,0,0,7,8,11,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335085⟩, step335086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239655 : Forces 13 101 12 [2,1,0,0,7,8,0,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157175 : Forces 13 101 11 [2,1,0,0,7,8,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step239651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239652⟩, step239653⟩, True.intro⟩, True.intro⟩, step239654⟩, True.intro⟩, True.intro⟩, step239655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157176 : Forces 13 101 11 [2,1,0,0,7,8,0,6,0,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step93711 : Forces 13 101 10 [2,1,0,0,7,8,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step157171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157172⟩, step157173⟩, True.intro⟩, True.intro⟩, step157174⟩, True.intro⟩, step157175⟩, step157176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45532 : Forces 13 101 9 [2,1,0,0,7,8,0,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93711
  decide +kernel

theorem step157177 : Forces 13 101 11 [2,1,0,0,7,0,8,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step157178 : Forces 13 101 11 [2,1,10,0,7,0,8,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step239656 : Forces 13 101 12 [2,1,0,10,7,0,8,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step239657 : Forces 13 101 12 [2,1,11,10,7,0,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step335088 : Forces 13 101 13 [2,1,0,10,7,11,8,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335089 : Forces 13 101 13 [2,1,12,10,7,11,8,6,0,0,5,4] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step335090 : Forces 13 101 13 [2,1,0,10,7,11,8,6,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step335091 : Forces 13 101 13 [2,1,0,10,7,11,8,6,0,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step239658 : Forces 13 101 12 [2,1,0,10,7,11,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step335088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335090⟩, step335091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239659 : Forces 13 101 12 [2,1,0,10,7,0,8,6,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step335092 : Forces 13 101 13 [2,1,0,10,7,0,8,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step335093 : Forces 13 101 13 [2,1,12,10,7,0,8,6,0,11,5,4] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step335094 : Forces 13 101 13 [2,1,0,10,7,12,8,6,0,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step335095 : Forces 13 101 13 [2,1,0,10,7,0,8,6,12,11,5,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step239660 : Forces 13 101 12 [2,1,0,10,7,0,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335093⟩, True.intro⟩, True.intro⟩, step335094⟩, True.intro⟩, True.intro⟩, step335095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157179 : Forces 13 101 11 [2,1,0,10,7,0,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239657⟩, True.intro⟩, True.intro⟩, step239658⟩, True.intro⟩, True.intro⟩, step239659⟩, step239660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239661 : Forces 13 101 12 [2,1,0,0,7,10,8,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239662 : Forces 13 101 12 [2,1,11,0,7,10,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step239663 : Forces 13 101 12 [2,1,0,11,7,10,8,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step239664 : Forces 13 101 12 [2,1,0,0,7,10,8,6,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step335096 : Forces 13 101 13 [2,1,0,0,7,10,8,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step335097 : Forces 13 101 13 [2,1,12,0,7,10,8,6,0,11,5,4] [] Required := by
  refine priced 10005 [(556,p 0x19312818938949888e41852082902),(2777,p 0x94a42108)] ?_
  decide +kernel

theorem step396841 : Forces 13 101 14 [2,1,0,12,7,10,8,6,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396842 : Forces 13 101 14 [2,1,13,12,7,10,8,6,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396843 : Forces 13 101 14 [2,1,0,12,7,10,8,6,13,11,5,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step335098 : Forces 13 101 13 [2,1,0,12,7,10,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step396841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335099 : Forces 13 101 13 [2,1,0,0,7,10,8,6,12,11,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step239665 : Forces 13 101 12 [2,1,0,0,7,10,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335097⟩, step335098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157180 : Forces 13 101 11 [2,1,0,0,7,10,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239662⟩, step239663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239664⟩, step239665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239666 : Forces 13 101 12 [2,1,0,0,7,0,8,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step239667 : Forces 13 101 12 [2,1,11,0,7,0,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step335100 : Forces 13 101 13 [2,1,0,11,7,0,8,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step335101 : Forces 13 101 13 [2,1,12,11,7,0,8,6,10,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step335102 : Forces 13 101 13 [2,1,0,11,7,12,8,6,10,0,5,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step335103 : Forces 13 101 13 [2,1,0,11,7,0,8,6,10,12,5,4] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step239668 : Forces 13 101 12 [2,1,0,11,7,0,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335101⟩, True.intro⟩, True.intro⟩, step335102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335104 : Forces 13 101 13 [2,1,0,0,7,11,8,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335105 : Forces 13 101 13 [2,1,12,0,7,11,8,6,10,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step335106 : Forces 13 101 13 [2,1,0,12,7,11,8,6,10,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step335107 : Forces 13 101 13 [2,1,0,0,7,11,8,6,10,12,5,4] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step239669 : Forces 13 101 12 [2,1,0,0,7,11,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335105⟩, step335106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239670 : Forces 13 101 12 [2,1,0,0,7,0,8,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157181 : Forces 13 101 11 [2,1,0,0,7,0,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step239666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239667⟩, step239668⟩, True.intro⟩, step239669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239671 : Forces 13 101 12 [2,1,0,0,7,0,8,6,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step239672 : Forces 13 101 12 [2,1,11,0,7,0,8,6,0,10,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step335108 : Forces 13 101 13 [2,1,0,11,7,0,8,6,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step335109 : Forces 13 101 13 [2,1,12,11,7,0,8,6,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step335110 : Forces 13 101 13 [2,1,0,11,7,12,8,6,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step335111 : Forces 13 101 13 [2,1,0,11,7,0,8,6,12,10,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239673 : Forces 13 101 12 [2,1,0,11,7,0,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step335108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335109⟩, True.intro⟩, True.intro⟩, step335110⟩, True.intro⟩, True.intro⟩, step335111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239674 : Forces 13 101 12 [2,1,0,0,7,11,8,6,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step239675 : Forces 13 101 12 [2,1,0,0,7,0,8,6,11,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157182 : Forces 13 101 11 [2,1,0,0,7,0,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step239671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239672⟩, step239673⟩, True.intro⟩, step239674⟩, True.intro⟩, True.intro⟩, step239675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93712 : Forces 13 101 10 [2,1,0,0,7,0,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step157177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157178⟩, step157179⟩, True.intro⟩, step157180⟩, True.intro⟩, True.intro⟩, step157181⟩, step157182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45533 : Forces 13 101 9 [2,1,0,0,7,0,8,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93712
  decide +kernel

theorem step157183 : Forces 13 101 11 [2,1,0,0,7,0,0,6,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step157184 : Forces 13 101 11 [2,1,10,0,7,0,0,6,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a41344831468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step157185 : Forces 13 101 11 [2,1,0,10,7,0,0,6,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step239676 : Forces 13 101 12 [2,1,0,0,7,10,0,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step239677 : Forces 13 101 12 [2,1,11,0,7,10,0,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step239678 : Forces 13 101 12 [2,1,0,11,7,10,0,6,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step239679 : Forces 13 101 12 [2,1,0,0,7,10,11,6,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step239680 : Forces 13 101 12 [2,1,0,0,7,10,0,6,8,11,5,4] [] Required := by
  refine priced 17 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step157186 : Forces 13 101 11 [2,1,0,0,7,10,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step239676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239677⟩, step239678⟩, True.intro⟩, True.intro⟩, step239679⟩, True.intro⟩, True.intro⟩, step239680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239681 : Forces 13 101 12 [2,1,0,0,7,0,10,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step239682 : Forces 13 101 12 [2,1,11,0,7,0,10,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step239683 : Forces 13 101 12 [2,1,0,11,7,0,10,6,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step335112 : Forces 13 101 13 [2,1,0,0,7,11,10,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335113 : Forces 13 101 13 [2,1,12,0,7,11,10,6,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step335114 : Forces 13 101 13 [2,1,0,12,7,11,10,6,8,0,5,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step335115 : Forces 13 101 13 [2,1,0,0,7,11,10,6,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239684 : Forces 13 101 12 [2,1,0,0,7,11,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step335112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335113⟩, step335114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239685 : Forces 13 101 12 [2,1,0,0,7,0,10,6,8,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157187 : Forces 13 101 11 [2,1,0,0,7,0,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step239681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239682⟩, step239683⟩, True.intro⟩, step239684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157188 : Forces 13 101 11 [2,1,0,0,7,0,0,6,8,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step93713 : Forces 13 101 10 [2,1,0,0,7,0,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step157183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157184⟩, step157185⟩, True.intro⟩, step157186⟩, step157187⟩, True.intro⟩, True.intro⟩, step157188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45534 : Forces 13 101 9 [2,1,0,0,7,0,0,6,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93713
  decide +kernel

theorem step157189 : Forces 13 101 11 [2,1,0,0,7,0,0,6,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step157190 : Forces 13 101 11 [2,1,10,0,7,0,0,6,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step157191 : Forces 13 101 11 [2,1,0,10,7,0,0,6,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step157192 : Forces 13 101 11 [2,1,0,0,7,10,0,6,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step239686 : Forces 13 101 12 [2,1,0,0,7,0,10,6,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step239687 : Forces 13 101 12 [2,1,11,0,7,0,10,6,0,8,5,4] [] Required := by
  refine priced 2 [(1,p 0x1494863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step335116 : Forces 13 101 13 [2,1,0,11,7,0,10,6,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step335117 : Forces 13 101 13 [2,1,12,11,7,0,10,6,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429428 : Forces 13 101 15 [2,1,0,11,7,12,10,6,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429429 : Forces 13 101 15 [2,1,14,11,7,12,10,6,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429430 : Forces 13 101 15 [2,1,0,11,7,12,10,6,14,8,5,4] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step396844 : Forces 13 101 14 [2,1,0,11,7,12,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step429428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335118 : Forces 13 101 13 [2,1,0,11,7,12,10,6,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396844
  decide +kernel

theorem step335119 : Forces 13 101 13 [2,1,0,11,7,0,10,6,12,8,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239688 : Forces 13 101 12 [2,1,0,11,7,0,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step335116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335117⟩, True.intro⟩, True.intro⟩, step335118⟩, True.intro⟩, True.intro⟩, step335119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335120 : Forces 13 101 13 [2,1,0,0,7,11,10,6,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step335121 : Forces 13 101 13 [2,1,12,0,7,11,10,6,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429431 : Forces 13 101 15 [2,1,0,12,7,11,10,6,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429432 : Forces 13 101 15 [2,1,14,12,7,11,10,6,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429433 : Forces 13 101 15 [2,1,0,12,7,11,10,6,14,8,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step396845 : Forces 13 101 14 [2,1,0,12,7,11,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step429431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335122 : Forces 13 101 13 [2,1,0,12,7,11,10,6,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396845
  decide +kernel

theorem step335123 : Forces 13 101 13 [2,1,0,0,7,11,10,6,12,8,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239689 : Forces 13 101 12 [2,1,0,0,7,11,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step335120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335121⟩, step335122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239690 : Forces 13 101 12 [2,1,0,0,7,0,10,6,11,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step157193 : Forces 13 101 11 [2,1,0,0,7,0,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step239686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239687⟩, step239688⟩, True.intro⟩, step239689⟩, True.intro⟩, True.intro⟩, step239690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157194 : Forces 13 101 11 [2,1,0,0,7,0,0,6,10,8,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step93714 : Forces 13 101 10 [2,1,0,0,7,0,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step157189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157190⟩, step157191⟩, True.intro⟩, step157192⟩, step157193⟩, True.intro⟩, step157194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45535 : Forces 13 101 9 [2,1,0,0,7,0,0,6,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step93714
  decide +kernel

theorem step20067 : Forces 13 101 8 [2,1,0,0,7,0,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step45529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45530⟩, step45531⟩, True.intro⟩, step45532⟩, step45533⟩, True.intro⟩, step45534⟩, step45535⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
