import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32274 : Forces 13 101 9 [1,3,0,0,6,5,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step32275 : Forces 13 101 9 [1,3,8,0,6,5,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step125570 : Forces 13 101 11 [1,3,0,8,6,5,0,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step125571 : Forces 13 101 11 [1,3,10,8,6,5,0,0,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step125572 : Forces 13 101 11 [1,3,0,8,6,5,10,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb29928388418420a34518828c2),(4,p 0xaa64210)] ?_
  decide +kernel

theorem step125573 : Forces 13 101 11 [1,3,0,8,6,5,0,10,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0992730839441c834618830c2),(1667,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step125574 : Forces 13 101 11 [1,3,0,8,6,5,0,0,10,0,7,2] [] Required := by
  refine priced 9998 [(833,p 0x1931492e992730839439c834618830c2),(2500,p 0x294a2239ce),(834,p 0x5294)] ?_
  decide +kernel

theorem step125575 : Forces 13 101 11 [1,3,0,8,6,5,0,0,0,10,7,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step68778 : Forces 13 101 10 [1,3,0,8,6,5,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step125570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125572⟩, step125573⟩, step125574⟩, step125575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32276 : Forces 13 101 9 [1,3,0,8,6,5,0,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68778
  decide +kernel

theorem step125576 : Forces 13 101 11 [1,3,0,0,6,5,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step125577 : Forces 13 101 11 [1,3,10,0,6,5,8,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step125578 : Forces 13 101 11 [1,3,0,10,6,5,8,0,0,0,7,2] [] Required := by
  refine priced 10002 [(741,p 0xcb2a928389418420a34618830c2),(370,p 0x329a2420e1c318818c2),(3333,p 0xaa64210),(371,p 0x2a4a52)] ?_
  decide +kernel

theorem step289590 : Forces 13 101 13 [1,3,0,0,6,5,8,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step289591 : Forces 13 101 13 [1,3,12,0,6,5,8,10,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a02908),(1,p 0x5494a42908)] ?_
  decide +kernel

theorem step289592 : Forces 13 101 13 [1,3,0,12,6,5,8,10,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step414142 : Forces 13 101 15 [1,3,0,0,6,5,8,10,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step414143 : Forces 13 101 15 [1,3,14,0,6,5,8,10,12,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step436427 : Forces 13 101 16 [1,3,0,14,6,5,8,10,12,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436428 : Forces 13 101 16 [1,3,15,14,6,5,8,10,12,0,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step436429 : Forces 13 101 16 [1,3,0,14,6,5,8,10,12,15,7,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step414144 : Forces 13 101 15 [1,3,0,14,6,5,8,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step436427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414145 : Forces 13 101 15 [1,3,0,0,6,5,8,10,12,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step369067 : Forces 13 101 14 [1,3,0,0,6,5,8,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step414142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414143⟩, step414144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289593 : Forces 13 101 13 [1,3,0,0,6,5,8,10,12,0,7,2] [] Required := by
  refine advance 5 7 ?_ step369067
  decide +kernel

theorem step289594 : Forces 13 101 13 [1,3,0,0,6,5,8,10,0,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step199645 : Forces 13 101 12 [1,3,0,0,6,5,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step289590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289591⟩, step289592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289593⟩, step289594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125579 : Forces 13 101 11 [1,3,0,0,6,5,8,10,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step199645
  decide +kernel

theorem step289595 : Forces 13 101 13 [1,3,0,0,6,5,8,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step289596 : Forces 13 101 13 [1,3,12,0,6,5,8,0,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step414146 : Forces 13 101 15 [1,3,0,12,6,5,8,0,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step414147 : Forces 13 101 15 [1,3,14,12,6,5,8,0,10,0,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step436430 : Forces 13 101 16 [1,3,0,12,6,5,8,14,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436431 : Forces 13 101 16 [1,3,15,12,6,5,8,14,10,0,7,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step436432 : Forces 13 101 16 [1,3,0,12,6,5,8,14,10,15,7,2] [] Required := by
  refine collision 7 9 9 12 24 ?_
  decide +kernel

theorem step414148 : Forces 13 101 15 [1,3,0,12,6,5,8,14,10,0,7,2] [] Required := by
  refine splitGap ?_ step436430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414149 : Forces 13 101 15 [1,3,0,12,6,5,8,0,10,14,7,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step369068 : Forces 13 101 14 [1,3,0,12,6,5,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step414146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414148⟩, True.intro⟩, step414149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289597 : Forces 13 101 13 [1,3,0,12,6,5,8,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step369068
  decide +kernel

theorem step414150 : Forces 13 101 15 [1,3,0,0,6,5,8,12,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step436433 : Forces 13 101 16 [1,3,14,0,6,5,8,12,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436434 : Forces 13 101 16 [1,3,14,15,6,5,8,12,10,0,7,2] [] Required := by
  refine collision 2 5 5 9 35 ?_
  decide +kernel

theorem step436435 : Forces 13 101 16 [1,3,14,0,6,5,8,12,10,15,7,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step414151 : Forces 13 101 15 [1,3,14,0,6,5,8,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step436433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414152 : Forces 13 101 15 [1,3,0,14,6,5,8,12,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step414153 : Forces 13 101 15 [1,3,0,0,6,5,8,12,10,14,7,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step369069 : Forces 13 101 14 [1,3,0,0,6,5,8,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step414150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414151⟩, step414152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289598 : Forces 13 101 13 [1,3,0,0,6,5,8,12,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step369069
  decide +kernel

theorem step289599 : Forces 13 101 13 [1,3,0,0,6,5,8,0,10,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step199646 : Forces 13 101 12 [1,3,0,0,6,5,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step289595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289596⟩, step289597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289598⟩, True.intro⟩, step289599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125580 : Forces 13 101 11 [1,3,0,0,6,5,8,0,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step199646
  decide +kernel

theorem step125581 : Forces 13 101 11 [1,3,0,0,6,5,8,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step68779 : Forces 13 101 10 [1,3,0,0,6,5,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step125576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125577⟩, step125578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125579⟩, step125580⟩, step125581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32277 : Forces 13 101 9 [1,3,0,0,6,5,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68779
  decide +kernel

theorem step125582 : Forces 13 101 11 [1,3,0,0,6,5,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step125583 : Forces 13 101 11 [1,3,10,0,6,5,0,8,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step289600 : Forces 13 101 13 [1,3,0,10,6,5,0,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step289601 : Forces 13 101 13 [1,3,12,10,6,5,0,8,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step369070 : Forces 13 101 14 [1,3,0,10,6,5,12,8,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step369071 : Forces 13 101 14 [1,3,13,10,6,5,12,8,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step369072 : Forces 13 101 14 [1,3,0,10,6,5,12,8,13,0,7,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step369073 : Forces 13 101 14 [1,3,0,10,6,5,12,8,0,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step289602 : Forces 13 101 13 [1,3,0,10,6,5,12,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step369070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369072⟩, step369073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369074 : Forces 13 101 14 [1,3,0,10,6,5,0,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step369075 : Forces 13 101 14 [1,3,13,10,6,5,0,8,12,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step369076 : Forces 13 101 14 [1,3,0,10,6,5,13,8,12,0,7,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step369077 : Forces 13 101 14 [1,3,0,10,6,5,0,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step289603 : Forces 13 101 13 [1,3,0,10,6,5,0,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step369074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369076⟩, True.intro⟩, True.intro⟩, step369077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289604 : Forces 13 101 13 [1,3,0,10,6,5,0,8,0,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step199647 : Forces 13 101 12 [1,3,0,10,6,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step289600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289602⟩, True.intro⟩, step289603⟩, step289604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125584 : Forces 13 101 11 [1,3,0,10,6,5,0,8,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step199647
  decide +kernel

theorem step289605 : Forces 13 101 13 [1,3,0,0,6,5,10,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step289606 : Forces 13 101 13 [1,3,12,0,6,5,10,8,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step289607 : Forces 13 101 13 [1,3,0,12,6,5,10,8,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step369078 : Forces 13 101 14 [1,3,0,0,6,5,10,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step414154 : Forces 13 101 15 [1,3,13,0,6,5,10,8,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step414155 : Forces 13 101 15 [1,3,13,14,6,5,10,8,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step414156 : Forces 13 101 15 [1,3,13,0,6,5,10,8,12,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step369079 : Forces 13 101 14 [1,3,13,0,6,5,10,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step414154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414157 : Forces 13 101 15 [1,3,0,13,6,5,10,8,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414158 : Forces 13 101 15 [1,3,14,13,6,5,10,8,12,0,7,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step414159 : Forces 13 101 15 [1,3,0,13,6,5,10,8,12,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step369080 : Forces 13 101 14 [1,3,0,13,6,5,10,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step414157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369081 : Forces 13 101 14 [1,3,0,0,6,5,10,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step289608 : Forces 13 101 13 [1,3,0,0,6,5,10,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step369078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369079⟩, step369080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289609 : Forces 13 101 13 [1,3,0,0,6,5,10,8,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step199648 : Forces 13 101 12 [1,3,0,0,6,5,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step289605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289606⟩, step289607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289608⟩, step289609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125585 : Forces 13 101 11 [1,3,0,0,6,5,10,8,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step199648
  decide +kernel

theorem step289610 : Forces 13 101 13 [1,3,0,0,6,5,0,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step369082 : Forces 13 101 14 [1,3,12,0,6,5,0,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step369083 : Forces 13 101 14 [1,3,12,13,6,5,0,8,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step369084 : Forces 13 101 14 [1,3,12,0,6,5,13,8,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step414160 : Forces 13 101 15 [1,3,12,0,6,5,0,8,10,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step414161 : Forces 13 101 15 [1,3,12,14,6,5,0,8,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step414162 : Forces 13 101 15 [1,3,12,0,6,5,14,8,10,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step369085 : Forces 13 101 14 [1,3,12,0,6,5,0,8,10,13,7,2] [] Required := by
  refine splitGap ?_ step414160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414161⟩, True.intro⟩, True.intro⟩, step414162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289611 : Forces 13 101 13 [1,3,12,0,6,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step369082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step369083⟩, True.intro⟩, True.intro⟩, step369084⟩, True.intro⟩, True.intro⟩, step369085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289612 : Forces 13 101 13 [1,3,0,12,6,5,0,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step369086 : Forces 13 101 14 [1,3,0,0,6,5,12,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369087 : Forces 13 101 14 [1,3,13,0,6,5,12,8,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step414163 : Forces 13 101 15 [1,3,0,13,6,5,12,8,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414164 : Forces 13 101 15 [1,3,14,13,6,5,12,8,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step414165 : Forces 13 101 15 [1,3,0,13,6,5,12,8,10,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step369088 : Forces 13 101 14 [1,3,0,13,6,5,12,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step414163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369089 : Forces 13 101 14 [1,3,0,0,6,5,12,8,10,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step289613 : Forces 13 101 13 [1,3,0,0,6,5,12,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step369086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369087⟩, step369088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369090 : Forces 13 101 14 [1,3,0,0,6,5,0,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step414166 : Forces 13 101 15 [1,3,13,0,6,5,0,8,10,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step414167 : Forces 13 101 15 [1,3,13,14,6,5,0,8,10,12,7,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step414168 : Forces 13 101 15 [1,3,13,0,6,5,14,8,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step369091 : Forces 13 101 14 [1,3,13,0,6,5,0,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step414166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414167⟩, True.intro⟩, True.intro⟩, step414168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369092 : Forces 13 101 14 [1,3,0,13,6,5,0,8,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step369093 : Forces 13 101 14 [1,3,0,0,6,5,13,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step289614 : Forces 13 101 13 [1,3,0,0,6,5,0,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step369090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369091⟩, step369092⟩, True.intro⟩, True.intro⟩, step369093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199649 : Forces 13 101 12 [1,3,0,0,6,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step289610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289611⟩, step289612⟩, True.intro⟩, True.intro⟩, step289613⟩, True.intro⟩, True.intro⟩, step289614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125586 : Forces 13 101 11 [1,3,0,0,6,5,0,8,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step199649
  decide +kernel

theorem step289615 : Forces 13 101 13 [1,3,0,0,6,5,0,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step369094 : Forces 13 101 14 [1,3,12,0,6,5,0,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step369095 : Forces 13 101 14 [1,3,12,13,6,5,0,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step369096 : Forces 13 101 14 [1,3,12,0,6,5,13,8,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step414169 : Forces 13 101 15 [1,3,12,0,6,5,0,8,13,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step414170 : Forces 13 101 15 [1,3,12,14,6,5,0,8,13,10,7,2] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step414171 : Forces 13 101 15 [1,3,12,0,6,5,14,8,13,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step369097 : Forces 13 101 14 [1,3,12,0,6,5,0,8,13,10,7,2] [] Required := by
  refine splitGap ?_ step414169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414170⟩, True.intro⟩, True.intro⟩, step414171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289616 : Forces 13 101 13 [1,3,12,0,6,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step369094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step369095⟩, True.intro⟩, True.intro⟩, step369096⟩, True.intro⟩, step369097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369098 : Forces 13 101 14 [1,3,0,12,6,5,0,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step369099 : Forces 13 101 14 [1,3,13,12,6,5,0,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369100 : Forces 13 101 14 [1,3,0,12,6,5,13,8,0,10,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step369101 : Forces 13 101 14 [1,3,0,12,6,5,0,8,13,10,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step289617 : Forces 13 101 13 [1,3,0,12,6,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step369098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369100⟩, True.intro⟩, step369101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289618 : Forces 13 101 13 [1,3,0,0,6,5,12,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step369102 : Forces 13 101 14 [1,3,0,0,6,5,0,8,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369103 : Forces 13 101 14 [1,3,13,0,6,5,0,8,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369104 : Forces 13 101 14 [1,3,0,13,6,5,0,8,12,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step414172 : Forces 13 101 15 [1,3,0,0,6,5,13,8,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step414173 : Forces 13 101 15 [1,3,14,0,6,5,13,8,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414174 : Forces 13 101 15 [1,3,0,14,6,5,13,8,12,10,7,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step369105 : Forces 13 101 14 [1,3,0,0,6,5,13,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step414172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414173⟩, step414174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289619 : Forces 13 101 13 [1,3,0,0,6,5,0,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step369102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369103⟩, step369104⟩, True.intro⟩, True.intro⟩, step369105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199650 : Forces 13 101 12 [1,3,0,0,6,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step289615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289616⟩, step289617⟩, True.intro⟩, True.intro⟩, step289618⟩, True.intro⟩, step289619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125587 : Forces 13 101 11 [1,3,0,0,6,5,0,8,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step199650
  decide +kernel

theorem step68780 : Forces 13 101 10 [1,3,0,0,6,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step125582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125583⟩, step125584⟩, True.intro⟩, True.intro⟩, step125585⟩, True.intro⟩, step125586⟩, step125587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32278 : Forces 13 101 9 [1,3,0,0,6,5,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68780
  decide +kernel

theorem step125588 : Forces 13 101 11 [1,3,0,0,6,5,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step125589 : Forces 13 101 11 [1,3,10,0,6,5,0,0,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step289620 : Forces 13 101 13 [1,3,0,10,6,5,0,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step289621 : Forces 13 101 13 [1,3,12,10,6,5,0,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step369106 : Forces 13 101 14 [1,3,0,10,6,5,12,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369107 : Forces 13 101 14 [1,3,13,10,6,5,12,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step369108 : Forces 13 101 14 [1,3,0,10,6,5,12,13,8,0,7,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step369109 : Forces 13 101 14 [1,3,0,10,6,5,12,0,8,13,7,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step289622 : Forces 13 101 13 [1,3,0,10,6,5,12,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step369106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369108⟩, True.intro⟩, step369109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369110 : Forces 13 101 14 [1,3,0,10,6,5,0,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step369111 : Forces 13 101 14 [1,3,13,10,6,5,0,12,8,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step414175 : Forces 13 101 15 [1,3,0,10,6,5,13,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414176 : Forces 13 101 15 [1,3,14,10,6,5,13,12,8,0,7,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step414177 : Forces 13 101 15 [1,3,0,10,6,5,13,12,8,14,7,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step369112 : Forces 13 101 14 [1,3,0,10,6,5,13,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step414175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369113 : Forces 13 101 14 [1,3,0,10,6,5,0,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step289623 : Forces 13 101 13 [1,3,0,10,6,5,0,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step369110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369112⟩, True.intro⟩, True.intro⟩, step369113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289624 : Forces 13 101 13 [1,3,0,10,6,5,0,0,8,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step199651 : Forces 13 101 12 [1,3,0,10,6,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step289620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289622⟩, step289623⟩, True.intro⟩, step289624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125590 : Forces 13 101 11 [1,3,0,10,6,5,0,0,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step199651
  decide +kernel

theorem step289625 : Forces 13 101 13 [1,3,0,0,6,5,10,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step289626 : Forces 13 101 13 [1,3,12,0,6,5,10,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step369114 : Forces 13 101 14 [1,3,0,12,6,5,10,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369115 : Forces 13 101 14 [1,3,13,12,6,5,10,0,8,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step369116 : Forces 13 101 14 [1,3,0,12,6,5,10,13,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step369117 : Forces 13 101 14 [1,3,0,12,6,5,10,0,8,13,7,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step289627 : Forces 13 101 13 [1,3,0,12,6,5,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step369114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369116⟩, True.intro⟩, step369117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369118 : Forces 13 101 14 [1,3,0,0,6,5,10,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step414178 : Forces 13 101 15 [1,3,13,0,6,5,10,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step414179 : Forces 13 101 15 [1,3,13,14,6,5,10,12,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step414180 : Forces 13 101 15 [1,3,13,0,6,5,10,12,8,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step369119 : Forces 13 101 14 [1,3,13,0,6,5,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step414178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414181 : Forces 13 101 15 [1,3,0,13,6,5,10,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414182 : Forces 13 101 15 [1,3,14,13,6,5,10,12,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step414183 : Forces 13 101 15 [1,3,0,13,6,5,10,12,8,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step369120 : Forces 13 101 14 [1,3,0,13,6,5,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step414181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369121 : Forces 13 101 14 [1,3,0,0,6,5,10,12,8,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step289628 : Forces 13 101 13 [1,3,0,0,6,5,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step369118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369119⟩, step369120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289629 : Forces 13 101 13 [1,3,0,0,6,5,10,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step199652 : Forces 13 101 12 [1,3,0,0,6,5,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step289625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289626⟩, step289627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289628⟩, True.intro⟩, step289629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125591 : Forces 13 101 11 [1,3,0,0,6,5,10,0,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step199652
  decide +kernel

theorem step289630 : Forces 13 101 13 [1,3,0,0,6,5,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step369122 : Forces 13 101 14 [1,3,12,0,6,5,0,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step369123 : Forces 13 101 14 [1,3,12,13,6,5,0,10,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step369124 : Forces 13 101 14 [1,3,12,0,6,5,13,10,8,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step414184 : Forces 13 101 15 [1,3,12,0,6,5,0,10,8,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step414185 : Forces 13 101 15 [1,3,12,14,6,5,0,10,8,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step449637 : Forces 13 101 18 [1,3,12,0,6,5,14,10,8,13,7,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449638 : Forces 13 101 18 [1,3,12,17,6,5,14,10,8,13,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step445935 : Forces 13 101 17 [1,3,12,0,6,5,14,10,8,13,7,2] [] Required := by
  refine splitGap ?_ step449637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436436 : Forces 13 101 16 [1,3,12,0,6,5,14,10,8,13,7,2] [] Required := by
  refine advance 0 3 ?_ step445935
  decide +kernel

theorem step414186 : Forces 13 101 15 [1,3,12,0,6,5,14,10,8,13,7,2] [] Required := by
  refine advance 1 3 ?_ step436436
  decide +kernel

theorem step369125 : Forces 13 101 14 [1,3,12,0,6,5,0,10,8,13,7,2] [] Required := by
  refine splitGap ?_ step414184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414185⟩, True.intro⟩, True.intro⟩, step414186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289631 : Forces 13 101 13 [1,3,12,0,6,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step369122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step369123⟩, True.intro⟩, True.intro⟩, step369124⟩, True.intro⟩, True.intro⟩, step369125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289632 : Forces 13 101 13 [1,3,0,12,6,5,0,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step369126 : Forces 13 101 14 [1,3,0,0,6,5,12,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369127 : Forces 13 101 14 [1,3,13,0,6,5,12,10,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step414187 : Forces 13 101 15 [1,3,0,13,6,5,12,10,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414188 : Forces 13 101 15 [1,3,14,13,6,5,12,10,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step414189 : Forces 13 101 15 [1,3,0,13,6,5,12,10,8,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step369128 : Forces 13 101 14 [1,3,0,13,6,5,12,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step414187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369129 : Forces 13 101 14 [1,3,0,0,6,5,12,10,8,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step289633 : Forces 13 101 13 [1,3,0,0,6,5,12,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step369126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369127⟩, step369128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369130 : Forces 13 101 14 [1,3,0,0,6,5,0,10,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step414190 : Forces 13 101 15 [1,3,13,0,6,5,0,10,8,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step414191 : Forces 13 101 15 [1,3,13,14,6,5,0,10,8,12,7,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step414192 : Forces 13 101 15 [1,3,13,0,6,5,14,10,8,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step369131 : Forces 13 101 14 [1,3,13,0,6,5,0,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step414190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414191⟩, True.intro⟩, True.intro⟩, step414192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369132 : Forces 13 101 14 [1,3,0,13,6,5,0,10,8,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step369133 : Forces 13 101 14 [1,3,0,0,6,5,13,10,8,12,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step289634 : Forces 13 101 13 [1,3,0,0,6,5,0,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step369130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369131⟩, step369132⟩, True.intro⟩, True.intro⟩, step369133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199653 : Forces 13 101 12 [1,3,0,0,6,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step289630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289631⟩, step289632⟩, True.intro⟩, True.intro⟩, step289633⟩, True.intro⟩, True.intro⟩, step289634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125592 : Forces 13 101 11 [1,3,0,0,6,5,0,10,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step199653
  decide +kernel

theorem step289635 : Forces 13 101 13 [1,3,0,0,6,5,0,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step289636 : Forces 13 101 13 [1,3,12,0,6,5,0,0,8,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x44739c2108)] ?_
  decide +kernel

theorem step289637 : Forces 13 101 13 [1,3,0,12,6,5,0,0,8,10,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step289638 : Forces 13 101 13 [1,3,0,0,6,5,12,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step369134 : Forces 13 101 14 [1,3,0,0,6,5,0,12,8,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369135 : Forces 13 101 14 [1,3,13,0,6,5,0,12,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369136 : Forces 13 101 14 [1,3,0,13,6,5,0,12,8,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step369137 : Forces 13 101 14 [1,3,0,0,6,5,13,12,8,10,7,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step289639 : Forces 13 101 13 [1,3,0,0,6,5,0,12,8,10,7,2] [] Required := by
  refine splitGap ?_ step369134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369135⟩, step369136⟩, True.intro⟩, True.intro⟩, step369137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199654 : Forces 13 101 12 [1,3,0,0,6,5,0,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step289635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289636⟩, step289637⟩, True.intro⟩, True.intro⟩, step289638⟩, step289639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125593 : Forces 13 101 11 [1,3,0,0,6,5,0,0,8,10,7,2] [] Required := by
  refine advance 4 6 ?_ step199654
  decide +kernel

theorem step68781 : Forces 13 101 10 [1,3,0,0,6,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step125588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125589⟩, step125590⟩, True.intro⟩, True.intro⟩, step125591⟩, step125592⟩, True.intro⟩, step125593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32279 : Forces 13 101 9 [1,3,0,0,6,5,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68781
  decide +kernel

theorem step125594 : Forces 13 101 11 [1,3,0,0,6,5,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step125595 : Forces 13 101 11 [1,3,10,0,6,5,0,0,0,8,7,2] [] Required := by
  refine priced 2 [(1,p 0x5513c73982908)] ?_
  decide +kernel

theorem step289640 : Forces 13 101 13 [1,3,0,10,6,5,0,0,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step289641 : Forces 13 101 13 [1,3,12,10,6,5,0,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289642 : Forces 13 101 13 [1,3,0,10,6,5,12,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step369138 : Forces 13 101 14 [1,3,0,10,6,5,0,12,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step369139 : Forces 13 101 14 [1,3,13,10,6,5,0,12,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step414193 : Forces 13 101 15 [1,3,0,10,6,5,13,12,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414194 : Forces 13 101 15 [1,3,14,10,6,5,13,12,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414195 : Forces 13 101 15 [1,3,0,10,6,5,13,12,14,8,7,2] [] Required := by
  refine collision 3 7 7 10 34 ?_
  decide +kernel

theorem step369140 : Forces 13 101 14 [1,3,0,10,6,5,13,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step414193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369141 : Forces 13 101 14 [1,3,0,10,6,5,0,12,13,8,7,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step289643 : Forces 13 101 13 [1,3,0,10,6,5,0,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step369138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369140⟩, True.intro⟩, step369141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369142 : Forces 13 101 14 [1,3,0,10,6,5,0,0,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step369143 : Forces 13 101 14 [1,3,13,10,6,5,0,0,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step414196 : Forces 13 101 15 [1,3,0,10,6,5,13,0,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414197 : Forces 13 101 15 [1,3,14,10,6,5,13,0,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414198 : Forces 13 101 15 [1,3,0,10,6,5,13,14,12,8,7,2] [] Required := by
  refine collision 6 8 8 11 27 ?_
  decide +kernel

theorem step369144 : Forces 13 101 14 [1,3,0,10,6,5,13,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step414196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414199 : Forces 13 101 15 [1,3,0,10,6,5,0,13,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step414200 : Forces 13 101 15 [1,3,14,10,6,5,0,13,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414201 : Forces 13 101 15 [1,3,0,10,6,5,14,13,12,8,7,2] [] Required := by
  refine collision 6 8 8 11 27 ?_
  decide +kernel

theorem step369145 : Forces 13 101 14 [1,3,0,10,6,5,0,13,12,8,7,2] [] Required := by
  refine splitGap ?_ step414199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289644 : Forces 13 101 13 [1,3,0,10,6,5,0,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step369142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369144⟩, step369145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199655 : Forces 13 101 12 [1,3,0,10,6,5,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step289640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289642⟩, step289643⟩, step289644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125596 : Forces 13 101 11 [1,3,0,10,6,5,0,0,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step199655
  decide +kernel

theorem step125597 : Forces 13 101 11 [1,3,0,0,6,5,10,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step289645 : Forces 13 101 13 [1,3,0,0,6,5,0,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step289646 : Forces 13 101 13 [1,3,12,0,6,5,0,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step369146 : Forces 13 101 14 [1,3,0,12,6,5,0,10,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step369147 : Forces 13 101 14 [1,3,13,12,6,5,0,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369148 : Forces 13 101 14 [1,3,0,12,6,5,13,10,0,8,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step369149 : Forces 13 101 14 [1,3,0,12,6,5,0,10,13,8,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step289647 : Forces 13 101 13 [1,3,0,12,6,5,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step369146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369148⟩, True.intro⟩, step369149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289648 : Forces 13 101 13 [1,3,0,0,6,5,12,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step369150 : Forces 13 101 14 [1,3,0,0,6,5,0,10,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369151 : Forces 13 101 14 [1,3,13,0,6,5,0,10,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step414202 : Forces 13 101 15 [1,3,0,13,6,5,0,10,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step414203 : Forces 13 101 15 [1,3,14,13,6,5,0,10,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414204 : Forces 13 101 15 [1,3,0,13,6,5,14,10,12,8,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step369152 : Forces 13 101 14 [1,3,0,13,6,5,0,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step414202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414205 : Forces 13 101 15 [1,3,0,0,6,5,13,10,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step414206 : Forces 13 101 15 [1,3,14,0,6,5,13,10,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414207 : Forces 13 101 15 [1,3,0,14,6,5,13,10,12,8,7,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step369153 : Forces 13 101 14 [1,3,0,0,6,5,13,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step414205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414206⟩, step414207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289649 : Forces 13 101 13 [1,3,0,0,6,5,0,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step369150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369151⟩, step369152⟩, True.intro⟩, True.intro⟩, step369153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199656 : Forces 13 101 12 [1,3,0,0,6,5,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step289645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289646⟩, step289647⟩, True.intro⟩, True.intro⟩, step289648⟩, True.intro⟩, step289649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125598 : Forces 13 101 11 [1,3,0,0,6,5,0,10,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step199656
  decide +kernel

theorem step289650 : Forces 13 101 13 [1,3,0,0,6,5,0,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step289651 : Forces 13 101 13 [1,3,12,0,6,5,0,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289652 : Forces 13 101 13 [1,3,0,12,6,5,0,0,10,8,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step289653 : Forces 13 101 13 [1,3,0,0,6,5,12,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step369154 : Forces 13 101 14 [1,3,0,0,6,5,0,12,10,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369155 : Forces 13 101 14 [1,3,13,0,6,5,0,12,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step414208 : Forces 13 101 15 [1,3,0,13,6,5,0,12,10,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step414209 : Forces 13 101 15 [1,3,14,13,6,5,0,12,10,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414210 : Forces 13 101 15 [1,3,0,13,6,5,14,12,10,8,7,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step369156 : Forces 13 101 14 [1,3,0,13,6,5,0,12,10,8,7,2] [] Required := by
  refine splitGap ?_ step414208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369157 : Forces 13 101 14 [1,3,0,0,6,5,13,12,10,8,7,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step289654 : Forces 13 101 13 [1,3,0,0,6,5,0,12,10,8,7,2] [] Required := by
  refine splitGap ?_ step369154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369155⟩, step369156⟩, True.intro⟩, True.intro⟩, step369157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199657 : Forces 13 101 12 [1,3,0,0,6,5,0,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step289650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289651⟩, step289652⟩, True.intro⟩, True.intro⟩, step289653⟩, step289654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125599 : Forces 13 101 11 [1,3,0,0,6,5,0,0,10,8,7,2] [] Required := by
  refine advance 4 6 ?_ step199657
  decide +kernel

theorem step68782 : Forces 13 101 10 [1,3,0,0,6,5,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step125594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125595⟩, step125596⟩, True.intro⟩, True.intro⟩, step125597⟩, step125598⟩, step125599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32280 : Forces 13 101 9 [1,3,0,0,6,5,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step68782
  decide +kernel

theorem step14466 : Forces 13 101 8 [1,3,0,0,6,5,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step32274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32275⟩, step32276⟩, True.intro⟩, True.intro⟩, step32277⟩, step32278⟩, step32279⟩, step32280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14467 : Forces 13 101 8 [1,3,0,0,0,5,6,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step14468 : Forces 13 101 8 [1,3,7,0,0,5,6,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

end Pure13L101
