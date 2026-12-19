import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93900 : Forces 13 101 10 [3,1,0,0,8,6,0,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step93901 : Forces 13 101 10 [3,1,9,0,8,6,0,0,0,0,2,5] [] Required := by
  refine priced 1 [(1,p 0x55344739c2108)] ?_
  decide +kernel

theorem step157743 : Forces 13 101 11 [3,1,0,9,8,6,0,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step157744 : Forces 13 101 11 [3,1,10,9,8,6,0,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step240617 : Forces 13 101 12 [3,1,0,9,8,6,10,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240618 : Forces 13 101 12 [3,1,11,9,8,6,10,0,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step336078 : Forces 13 101 13 [3,1,0,9,8,6,10,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336079 : Forces 13 101 13 [3,1,12,9,8,6,10,11,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step336080 : Forces 13 101 13 [3,1,0,9,8,6,10,11,12,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step336081 : Forces 13 101 13 [3,1,0,9,8,6,10,11,0,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240619 : Forces 13 101 12 [3,1,0,9,8,6,10,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step336078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336080⟩, step336081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336082 : Forces 13 101 13 [3,1,0,9,8,6,10,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336083 : Forces 13 101 13 [3,1,12,9,8,6,10,0,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336084 : Forces 13 101 13 [3,1,0,9,8,6,10,12,11,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step336085 : Forces 13 101 13 [3,1,0,9,8,6,10,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240620 : Forces 13 101 12 [3,1,0,9,8,6,10,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step336082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336084⟩, True.intro⟩, step336085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240621 : Forces 13 101 12 [3,1,0,9,8,6,10,0,0,11,2,5] [] Required := by
  refine priced 2 [(1,p 0x1321080e18c4),(1,p 0x264210)] ?_
  decide +kernel

theorem step157745 : Forces 13 101 11 [3,1,0,9,8,6,10,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240619⟩, step240620⟩, step240621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240622 : Forces 13 101 12 [3,1,0,9,8,6,0,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step240623 : Forces 13 101 12 [3,1,11,9,8,6,0,10,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step240624 : Forces 13 101 12 [3,1,0,9,8,6,11,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step240625 : Forces 13 101 12 [3,1,0,9,8,6,0,10,11,0,2,5] [] Required := by
  refine priced 9999 [(351,p 0xc98a48c520b92730939441c834618830c2),(526,p 0xc98a48c520992730839439c834618828c2),(702,p 0xb52839ce)] ?_
  decide +kernel

theorem step240626 : Forces 13 101 12 [3,1,0,9,8,6,0,10,0,11,2,5] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0992730839441c834618830c2),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step157746 : Forces 13 101 11 [3,1,0,9,8,6,0,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240624⟩, True.intro⟩, step240625⟩, step240626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240627 : Forces 13 101 12 [3,1,0,9,8,6,0,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step240628 : Forces 13 101 12 [3,1,11,9,8,6,0,0,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step240629 : Forces 13 101 12 [3,1,0,9,8,6,11,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step240630 : Forces 13 101 12 [3,1,0,9,8,6,0,11,10,0,2,5] [] Required := by
  refine priced 9999 [(351,p 0xc98a48c520b92730939441c834618830c2),(526,p 0xc98a48c520992730839439c834618828c2),(702,p 0xb52839ce)] ?_
  decide +kernel

theorem step240631 : Forces 13 101 12 [3,1,0,9,8,6,0,0,10,11,2,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step157747 : Forces 13 101 11 [3,1,0,9,8,6,0,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240629⟩, step240630⟩, True.intro⟩, step240631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157748 : Forces 13 101 11 [3,1,0,9,8,6,0,0,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step93902 : Forces 13 101 10 [3,1,0,9,8,6,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157745⟩, step157746⟩, step157747⟩, step157748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157749 : Forces 13 101 11 [3,1,0,0,8,6,9,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step157750 : Forces 13 101 11 [3,1,10,0,8,6,9,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step240632 : Forces 13 101 12 [3,1,0,10,8,6,9,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240633 : Forces 13 101 12 [3,1,11,10,8,6,9,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336086 : Forces 13 101 13 [3,1,0,10,8,6,9,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336087 : Forces 13 101 13 [3,1,12,10,8,6,9,11,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step336088 : Forces 13 101 13 [3,1,0,10,8,6,9,11,12,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step336089 : Forces 13 101 13 [3,1,0,10,8,6,9,11,0,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240634 : Forces 13 101 12 [3,1,0,10,8,6,9,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step336086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336088⟩, step336089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336090 : Forces 13 101 13 [3,1,0,10,8,6,9,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336091 : Forces 13 101 13 [3,1,12,10,8,6,9,0,11,0,2,5] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step336092 : Forces 13 101 13 [3,1,0,10,8,6,9,12,11,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step336093 : Forces 13 101 13 [3,1,0,10,8,6,9,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240635 : Forces 13 101 12 [3,1,0,10,8,6,9,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step336090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336092⟩, True.intro⟩, step336093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240636 : Forces 13 101 12 [3,1,0,10,8,6,9,0,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157751 : Forces 13 101 11 [3,1,0,10,8,6,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240634⟩, step240635⟩, step240636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240637 : Forces 13 101 12 [3,1,0,0,8,6,9,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240638 : Forces 13 101 12 [3,1,11,0,8,6,9,10,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step240639 : Forces 13 101 12 [3,1,0,11,8,6,9,10,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step336094 : Forces 13 101 13 [3,1,0,0,8,6,9,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336095 : Forces 13 101 13 [3,1,12,0,8,6,9,10,11,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step397312 : Forces 13 101 14 [3,1,0,12,8,6,9,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397313 : Forces 13 101 14 [3,1,13,12,8,6,9,10,11,0,2,5] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step397314 : Forces 13 101 14 [3,1,0,12,8,6,9,10,11,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step336096 : Forces 13 101 13 [3,1,0,12,8,6,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step397312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336097 : Forces 13 101 13 [3,1,0,0,8,6,9,10,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240640 : Forces 13 101 12 [3,1,0,0,8,6,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step336094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336095⟩, step336096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240641 : Forces 13 101 12 [3,1,0,0,8,6,9,10,0,11,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step157752 : Forces 13 101 11 [3,1,0,0,8,6,9,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240638⟩, step240639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240640⟩, step240641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240642 : Forces 13 101 12 [3,1,0,0,8,6,9,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step240643 : Forces 13 101 12 [3,1,11,0,8,6,9,0,10,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336098 : Forces 13 101 13 [3,1,0,11,8,6,9,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336099 : Forces 13 101 13 [3,1,12,11,8,6,9,0,10,0,2,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step397315 : Forces 13 101 14 [3,1,0,11,8,6,9,12,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397316 : Forces 13 101 14 [3,1,13,11,8,6,9,12,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step397317 : Forces 13 101 14 [3,1,0,11,8,6,9,12,10,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step336100 : Forces 13 101 13 [3,1,0,11,8,6,9,12,10,0,2,5] [] Required := by
  refine splitGap ?_ step397315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336101 : Forces 13 101 13 [3,1,0,11,8,6,9,0,10,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240644 : Forces 13 101 12 [3,1,0,11,8,6,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step336098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336100⟩, True.intro⟩, step336101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336102 : Forces 13 101 13 [3,1,0,0,8,6,9,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336103 : Forces 13 101 13 [3,1,12,0,8,6,9,11,10,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step336104 : Forces 13 101 13 [3,1,0,12,8,6,9,11,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step336105 : Forces 13 101 13 [3,1,0,0,8,6,9,11,10,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240645 : Forces 13 101 12 [3,1,0,0,8,6,9,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step336102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336103⟩, step336104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240646 : Forces 13 101 12 [3,1,0,0,8,6,9,0,10,11,2,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step157753 : Forces 13 101 11 [3,1,0,0,8,6,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240643⟩, step240644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240645⟩, True.intro⟩, step240646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157754 : Forces 13 101 11 [3,1,0,0,8,6,9,0,0,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x2e990838d1c318818c2),(1,p 0x2a890838d1c318818c2),(1,p 0x2a890838b1c318818c2),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step93903 : Forces 13 101 10 [3,1,0,0,8,6,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157750⟩, step157751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157752⟩, step157753⟩, step157754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157755 : Forces 13 101 11 [3,1,0,0,8,6,0,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step157756 : Forces 13 101 11 [3,1,10,0,8,6,0,9,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step240647 : Forces 13 101 12 [3,1,0,10,8,6,0,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step240648 : Forces 13 101 12 [3,1,11,10,8,6,0,9,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step336106 : Forces 13 101 13 [3,1,0,10,8,6,11,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336107 : Forces 13 101 13 [3,1,12,10,8,6,11,9,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step336108 : Forces 13 101 13 [3,1,0,10,8,6,11,9,12,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step336109 : Forces 13 101 13 [3,1,0,10,8,6,11,9,0,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240649 : Forces 13 101 12 [3,1,0,10,8,6,11,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step336106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336108⟩, step336109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336110 : Forces 13 101 13 [3,1,0,10,8,6,0,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step336111 : Forces 13 101 13 [3,1,12,10,8,6,0,9,11,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step336112 : Forces 13 101 13 [3,1,0,10,8,6,12,9,11,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step336113 : Forces 13 101 13 [3,1,0,10,8,6,0,9,11,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240650 : Forces 13 101 12 [3,1,0,10,8,6,0,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step336110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336112⟩, True.intro⟩, True.intro⟩, step336113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240651 : Forces 13 101 12 [3,1,0,10,8,6,0,9,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157757 : Forces 13 101 11 [3,1,0,10,8,6,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240649⟩, True.intro⟩, step240650⟩, step240651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240652 : Forces 13 101 12 [3,1,0,0,8,6,10,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240653 : Forces 13 101 12 [3,1,11,0,8,6,10,9,0,0,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step240654 : Forces 13 101 12 [3,1,0,11,8,6,10,9,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step336114 : Forces 13 101 13 [3,1,0,0,8,6,10,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336115 : Forces 13 101 13 [3,1,12,0,8,6,10,9,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336116 : Forces 13 101 13 [3,1,0,12,8,6,10,9,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336117 : Forces 13 101 13 [3,1,0,0,8,6,10,9,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240655 : Forces 13 101 12 [3,1,0,0,8,6,10,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step336114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336115⟩, step336116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240656 : Forces 13 101 12 [3,1,0,0,8,6,10,9,0,11,2,5] [] Required := by
  refine priced 10000 [(1667,p 0xb92940d1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step157758 : Forces 13 101 11 [3,1,0,0,8,6,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240653⟩, step240654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240655⟩, step240656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240657 : Forces 13 101 12 [3,1,0,0,8,6,0,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240658 : Forces 13 101 12 [3,1,11,0,8,6,0,9,10,0,2,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step240659 : Forces 13 101 12 [3,1,0,11,8,6,0,9,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step336118 : Forces 13 101 13 [3,1,0,0,8,6,11,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336119 : Forces 13 101 13 [3,1,12,0,8,6,11,9,10,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step336120 : Forces 13 101 13 [3,1,0,12,8,6,11,9,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step336121 : Forces 13 101 13 [3,1,0,0,8,6,11,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240660 : Forces 13 101 12 [3,1,0,0,8,6,11,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step336118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336119⟩, step336120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240661 : Forces 13 101 12 [3,1,0,0,8,6,0,9,10,11,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step157759 : Forces 13 101 11 [3,1,0,0,8,6,0,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step240657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240658⟩, step240659⟩, True.intro⟩, True.intro⟩, step240660⟩, True.intro⟩, True.intro⟩, step240661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240662 : Forces 13 101 12 [3,1,0,0,8,6,0,9,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step240663 : Forces 13 101 12 [3,1,11,0,8,6,0,9,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step397318 : Forces 13 101 14 [3,1,0,11,8,6,0,9,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397319 : Forces 13 101 14 [3,1,13,11,8,6,0,9,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397320 : Forces 13 101 14 [3,1,0,11,8,6,13,9,0,10,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step397321 : Forces 13 101 14 [3,1,0,11,8,6,0,9,13,10,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step336122 : Forces 13 101 13 [3,1,0,11,8,6,0,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step397318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397320⟩, True.intro⟩, step397321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240664 : Forces 13 101 12 [3,1,0,11,8,6,0,9,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step336122
  decide +kernel

theorem step240665 : Forces 13 101 12 [3,1,0,0,8,6,11,9,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step240666 : Forces 13 101 12 [3,1,0,0,8,6,0,9,11,10,2,5] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157760 : Forces 13 101 11 [3,1,0,0,8,6,0,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step240662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240663⟩, step240664⟩, True.intro⟩, True.intro⟩, step240665⟩, True.intro⟩, step240666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93904 : Forces 13 101 10 [3,1,0,0,8,6,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step157755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157756⟩, step157757⟩, True.intro⟩, True.intro⟩, step157758⟩, True.intro⟩, step157759⟩, step157760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157761 : Forces 13 101 11 [3,1,0,0,8,6,0,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step157762 : Forces 13 101 11 [3,1,10,0,8,6,0,0,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step240667 : Forces 13 101 12 [3,1,0,10,8,6,0,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step240668 : Forces 13 101 12 [3,1,11,10,8,6,0,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step336123 : Forces 13 101 13 [3,1,0,10,8,6,11,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336124 : Forces 13 101 13 [3,1,12,10,8,6,11,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step397322 : Forces 13 101 14 [3,1,0,10,8,6,11,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397323 : Forces 13 101 14 [3,1,13,10,8,6,11,12,9,0,2,5] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step397324 : Forces 13 101 14 [3,1,0,10,8,6,11,12,9,13,2,5] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step336125 : Forces 13 101 13 [3,1,0,10,8,6,11,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step397322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336126 : Forces 13 101 13 [3,1,0,10,8,6,11,0,9,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240669 : Forces 13 101 12 [3,1,0,10,8,6,11,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step336123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336125⟩, True.intro⟩, step336126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336127 : Forces 13 101 13 [3,1,0,10,8,6,0,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step336128 : Forces 13 101 13 [3,1,12,10,8,6,0,11,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step336129 : Forces 13 101 13 [3,1,0,10,8,6,12,11,9,0,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step336130 : Forces 13 101 13 [3,1,0,10,8,6,0,11,9,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240670 : Forces 13 101 12 [3,1,0,10,8,6,0,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step336127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336129⟩, True.intro⟩, True.intro⟩, step336130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240671 : Forces 13 101 12 [3,1,0,10,8,6,0,0,9,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157763 : Forces 13 101 11 [3,1,0,10,8,6,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240669⟩, step240670⟩, True.intro⟩, step240671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240672 : Forces 13 101 12 [3,1,0,0,8,6,10,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step240673 : Forces 13 101 12 [3,1,11,0,8,6,10,0,9,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x64c524992838841868841842082102),(1428,p 0x14a5084202108),(1429,p 0x4210)] ?_
  decide +kernel

theorem step336131 : Forces 13 101 13 [3,1,0,11,8,6,10,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336132 : Forces 13 101 13 [3,1,12,11,8,6,10,0,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step397325 : Forces 13 101 14 [3,1,0,11,8,6,10,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397326 : Forces 13 101 14 [3,1,13,11,8,6,10,12,9,0,2,5] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step397327 : Forces 13 101 14 [3,1,0,11,8,6,10,12,9,13,2,5] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step336133 : Forces 13 101 13 [3,1,0,11,8,6,10,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step397325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336134 : Forces 13 101 13 [3,1,0,11,8,6,10,0,9,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240674 : Forces 13 101 12 [3,1,0,11,8,6,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step336131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336133⟩, True.intro⟩, step336134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336135 : Forces 13 101 13 [3,1,0,0,8,6,10,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336136 : Forces 13 101 13 [3,1,12,0,8,6,10,11,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336137 : Forces 13 101 13 [3,1,0,12,8,6,10,11,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336138 : Forces 13 101 13 [3,1,0,0,8,6,10,11,9,12,2,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step240675 : Forces 13 101 12 [3,1,0,0,8,6,10,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step336135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336136⟩, step336137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240676 : Forces 13 101 12 [3,1,0,0,8,6,10,0,9,11,2,5] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step157764 : Forces 13 101 11 [3,1,0,0,8,6,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240673⟩, step240674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240675⟩, True.intro⟩, step240676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240677 : Forces 13 101 12 [3,1,0,0,8,6,0,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240678 : Forces 13 101 12 [3,1,11,0,8,6,0,10,9,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0xc98a48c520992730839478c41862082902),(2000,p 0x5a943c73982108)] ?_
  decide +kernel

theorem step240679 : Forces 13 101 12 [3,1,0,11,8,6,0,10,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step336139 : Forces 13 101 13 [3,1,0,0,8,6,11,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336140 : Forces 13 101 13 [3,1,12,0,8,6,11,10,9,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step397328 : Forces 13 101 14 [3,1,0,12,8,6,11,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397329 : Forces 13 101 14 [3,1,13,12,8,6,11,10,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step397330 : Forces 13 101 14 [3,1,0,12,8,6,11,10,9,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step336141 : Forces 13 101 13 [3,1,0,12,8,6,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step397328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336142 : Forces 13 101 13 [3,1,0,0,8,6,11,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240680 : Forces 13 101 12 [3,1,0,0,8,6,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step336139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336140⟩, step336141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240681 : Forces 13 101 12 [3,1,0,0,8,6,0,10,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157765 : Forces 13 101 11 [3,1,0,0,8,6,0,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step240677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240678⟩, step240679⟩, True.intro⟩, True.intro⟩, step240680⟩, True.intro⟩, True.intro⟩, step240681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157766 : Forces 13 101 11 [3,1,0,0,8,6,0,0,9,10,2,5] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step93905 : Forces 13 101 10 [3,1,0,0,8,6,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step157761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157762⟩, step157763⟩, True.intro⟩, True.intro⟩, step157764⟩, step157765⟩, True.intro⟩, step157766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93906 : Forces 13 101 10 [3,1,0,0,8,6,0,0,0,9,2,5] [] Required := by
  refine priced 10000 [(909,p 0xba688e730b1c318818c2),(909,p 0x9a278e730b1c318818c2),(909,p 0x2688e738b1c318818c2),(909,p 0x1344739c48e18c4),(3637,p 0x1344739c2108)] ?_
  decide +kernel

theorem step45784 : Forces 13 101 9 [3,1,0,0,8,6,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step93900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93901⟩, step93902⟩, True.intro⟩, True.intro⟩, step93903⟩, step93904⟩, step93905⟩, step93906⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
