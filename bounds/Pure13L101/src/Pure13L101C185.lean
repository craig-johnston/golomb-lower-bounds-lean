import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24552 : Forces 13 101 9 [1,2,0,0,7,6,0,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step24553 : Forces 13 101 9 [1,2,8,0,7,6,0,0,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x55344739c2108)] ?_
  decide +kernel

theorem step106425 : Forces 13 101 11 [1,2,0,8,7,6,0,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step106426 : Forces 13 101 11 [1,2,10,8,7,6,0,0,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step172114 : Forces 13 101 12 [1,2,0,8,7,6,10,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step172115 : Forces 13 101 12 [1,2,11,8,7,6,10,0,0,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step172116 : Forces 13 101 12 [1,2,0,8,7,6,10,11,0,0,5,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step260008 : Forces 13 101 13 [1,2,0,8,7,6,10,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260009 : Forces 13 101 13 [1,2,12,8,7,6,10,0,11,0,5,4] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step260010 : Forces 13 101 13 [1,2,0,8,7,6,10,12,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step260011 : Forces 13 101 13 [1,2,0,8,7,6,10,0,11,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step172117 : Forces 13 101 12 [1,2,0,8,7,6,10,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step260008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260010⟩, True.intro⟩, step260011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172118 : Forces 13 101 12 [1,2,0,8,7,6,10,0,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106427 : Forces 13 101 11 [1,2,0,8,7,6,10,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step172114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172116⟩, step172117⟩, step172118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172119 : Forces 13 101 12 [1,2,0,8,7,6,0,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step172120 : Forces 13 101 12 [1,2,11,8,7,6,0,10,0,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step172121 : Forces 13 101 12 [1,2,0,8,7,6,11,10,0,0,5,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step172122 : Forces 13 101 12 [1,2,0,8,7,6,0,10,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step260012 : Forces 13 101 13 [1,2,0,8,7,6,0,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step260013 : Forces 13 101 13 [1,2,12,8,7,6,0,10,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step405308 : Forces 13 101 15 [1,2,0,8,7,6,12,10,0,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405309 : Forces 13 101 15 [1,2,14,8,7,6,12,10,0,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step405310 : Forces 13 101 15 [1,2,0,8,7,6,12,10,14,11,5,4] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step352011 : Forces 13 101 14 [1,2,0,8,7,6,12,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step405308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260014 : Forces 13 101 13 [1,2,0,8,7,6,12,10,0,11,5,4] [] Required := by
  refine advance 4 6 ?_ step352011
  decide +kernel

theorem step405311 : Forces 13 101 15 [1,2,0,8,7,6,0,10,12,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step405312 : Forces 13 101 15 [1,2,14,8,7,6,0,10,12,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step405313 : Forces 13 101 15 [1,2,0,8,7,6,14,10,12,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step352012 : Forces 13 101 14 [1,2,0,8,7,6,0,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step405311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260015 : Forces 13 101 13 [1,2,0,8,7,6,0,10,12,11,5,4] [] Required := by
  refine advance 4 6 ?_ step352012
  decide +kernel

theorem step172123 : Forces 13 101 12 [1,2,0,8,7,6,0,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step260012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260014⟩, True.intro⟩, step260015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106428 : Forces 13 101 11 [1,2,0,8,7,6,0,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step172119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172121⟩, True.intro⟩, step172122⟩, step172123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172124 : Forces 13 101 12 [1,2,0,8,7,6,0,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step172125 : Forces 13 101 12 [1,2,11,8,7,6,0,0,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step260016 : Forces 13 101 13 [1,2,0,8,7,6,11,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260017 : Forces 13 101 13 [1,2,12,8,7,6,11,0,10,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step260018 : Forces 13 101 13 [1,2,0,8,7,6,11,12,10,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step260019 : Forces 13 101 13 [1,2,0,8,7,6,11,0,10,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step172126 : Forces 13 101 12 [1,2,0,8,7,6,11,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step260016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260018⟩, True.intro⟩, step260019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172127 : Forces 13 101 12 [1,2,0,8,7,6,0,11,10,0,5,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step172128 : Forces 13 101 12 [1,2,0,8,7,6,0,0,10,11,5,4] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step106429 : Forces 13 101 11 [1,2,0,8,7,6,0,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step172124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172126⟩, step172127⟩, True.intro⟩, step172128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106430 : Forces 13 101 11 [1,2,0,8,7,6,0,0,0,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step54988 : Forces 13 101 10 [1,2,0,8,7,6,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106427⟩, step106428⟩, step106429⟩, step106430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24554 : Forces 13 101 9 [1,2,0,8,7,6,0,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54988
  decide +kernel

theorem step106431 : Forces 13 101 11 [1,2,0,0,7,6,8,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step106432 : Forces 13 101 11 [1,2,10,0,7,6,8,0,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step172129 : Forces 13 101 12 [1,2,0,10,7,6,8,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step172130 : Forces 13 101 12 [1,2,11,10,7,6,8,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260020 : Forces 13 101 13 [1,2,0,10,7,6,8,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260021 : Forces 13 101 13 [1,2,12,10,7,6,8,11,0,0,5,4] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step260022 : Forces 13 101 13 [1,2,0,10,7,6,8,11,12,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step260023 : Forces 13 101 13 [1,2,0,10,7,6,8,11,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step172131 : Forces 13 101 12 [1,2,0,10,7,6,8,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step260020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260022⟩, step260023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260024 : Forces 13 101 13 [1,2,0,10,7,6,8,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260025 : Forces 13 101 13 [1,2,12,10,7,6,8,0,11,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260026 : Forces 13 101 13 [1,2,0,10,7,6,8,12,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step260027 : Forces 13 101 13 [1,2,0,10,7,6,8,0,11,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step172132 : Forces 13 101 12 [1,2,0,10,7,6,8,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step260024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260026⟩, True.intro⟩, step260027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260028 : Forces 13 101 13 [1,2,0,10,7,6,8,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step260029 : Forces 13 101 13 [1,2,12,10,7,6,8,0,0,11,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260030 : Forces 13 101 13 [1,2,0,10,7,6,8,12,0,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step260031 : Forces 13 101 13 [1,2,0,10,7,6,8,0,12,11,5,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step172133 : Forces 13 101 12 [1,2,0,10,7,6,8,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step260028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260030⟩, step260031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106433 : Forces 13 101 11 [1,2,0,10,7,6,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step172129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172131⟩, step172132⟩, step172133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172134 : Forces 13 101 12 [1,2,0,0,7,6,8,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172135 : Forces 13 101 12 [1,2,11,0,7,6,8,10,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step172136 : Forces 13 101 12 [1,2,0,11,7,6,8,10,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step172137 : Forces 13 101 12 [1,2,0,0,7,6,8,10,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step172138 : Forces 13 101 12 [1,2,0,0,7,6,8,10,0,11,5,4] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step106434 : Forces 13 101 11 [1,2,0,0,7,6,8,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step172134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172135⟩, step172136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172137⟩, step172138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172139 : Forces 13 101 12 [1,2,0,0,7,6,8,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step172140 : Forces 13 101 12 [1,2,11,0,7,6,8,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260032 : Forces 13 101 13 [1,2,0,11,7,6,8,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260033 : Forces 13 101 13 [1,2,12,11,7,6,8,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step432707 : Forces 13 101 16 [1,2,0,11,7,6,8,12,10,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432708 : Forces 13 101 16 [1,2,15,11,7,6,8,12,10,0,5,4] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step432709 : Forces 13 101 16 [1,2,0,11,7,6,8,12,10,15,5,4] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step405314 : Forces 13 101 15 [1,2,0,11,7,6,8,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step432707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352013 : Forces 13 101 14 [1,2,0,11,7,6,8,12,10,0,5,4] [] Required := by
  refine advance 5 7 ?_ step405314
  decide +kernel

theorem step260034 : Forces 13 101 13 [1,2,0,11,7,6,8,12,10,0,5,4] [] Required := by
  refine advance 4 6 ?_ step352013
  decide +kernel

theorem step260035 : Forces 13 101 13 [1,2,0,11,7,6,8,0,10,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step172141 : Forces 13 101 12 [1,2,0,11,7,6,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step260032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260034⟩, True.intro⟩, step260035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172142 : Forces 13 101 12 [1,2,0,0,7,6,8,11,10,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step172143 : Forces 13 101 12 [1,2,0,0,7,6,8,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step106435 : Forces 13 101 11 [1,2,0,0,7,6,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step172139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172140⟩, step172141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172142⟩, True.intro⟩, step172143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106436 : Forces 13 101 11 [1,2,0,0,7,6,8,0,0,10,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step54989 : Forces 13 101 10 [1,2,0,0,7,6,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106432⟩, step106433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106434⟩, step106435⟩, step106436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24555 : Forces 13 101 9 [1,2,0,0,7,6,8,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54989
  decide +kernel

theorem step106437 : Forces 13 101 11 [1,2,0,0,7,6,0,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step106438 : Forces 13 101 11 [1,2,10,0,7,6,0,8,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step172144 : Forces 13 101 12 [1,2,0,10,7,6,0,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step172145 : Forces 13 101 12 [1,2,11,10,7,6,0,8,0,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step172146 : Forces 13 101 12 [1,2,0,10,7,6,11,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step260036 : Forces 13 101 13 [1,2,0,10,7,6,0,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260037 : Forces 13 101 13 [1,2,12,10,7,6,0,8,11,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step260038 : Forces 13 101 13 [1,2,0,10,7,6,12,8,11,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step260039 : Forces 13 101 13 [1,2,0,10,7,6,0,8,11,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step172147 : Forces 13 101 12 [1,2,0,10,7,6,0,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step260036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260038⟩, True.intro⟩, True.intro⟩, step260039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260040 : Forces 13 101 13 [1,2,0,10,7,6,0,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step260041 : Forces 13 101 13 [1,2,12,10,7,6,0,8,0,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step260042 : Forces 13 101 13 [1,2,0,10,7,6,12,8,0,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step260043 : Forces 13 101 13 [1,2,0,10,7,6,0,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step172148 : Forces 13 101 12 [1,2,0,10,7,6,0,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step260040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260042⟩, True.intro⟩, step260043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106439 : Forces 13 101 11 [1,2,0,10,7,6,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step172144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172146⟩, True.intro⟩, step172147⟩, step172148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172149 : Forces 13 101 12 [1,2,0,0,7,6,10,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172150 : Forces 13 101 12 [1,2,11,0,7,6,10,8,0,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step172151 : Forces 13 101 12 [1,2,0,11,7,6,10,8,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step260044 : Forces 13 101 13 [1,2,0,0,7,6,10,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260045 : Forces 13 101 13 [1,2,12,0,7,6,10,8,11,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step260046 : Forces 13 101 13 [1,2,0,12,7,6,10,8,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step260047 : Forces 13 101 13 [1,2,0,0,7,6,10,8,11,12,5,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step172152 : Forces 13 101 12 [1,2,0,0,7,6,10,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step260044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260045⟩, step260046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172153 : Forces 13 101 12 [1,2,0,0,7,6,10,8,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106440 : Forces 13 101 11 [1,2,0,0,7,6,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step172149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172150⟩, step172151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172152⟩, step172153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172154 : Forces 13 101 12 [1,2,0,0,7,6,0,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step172155 : Forces 13 101 12 [1,2,11,0,7,6,0,8,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step172156 : Forces 13 101 12 [1,2,0,11,7,6,0,8,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step260048 : Forces 13 101 13 [1,2,0,0,7,6,11,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260049 : Forces 13 101 13 [1,2,12,0,7,6,11,8,10,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step260050 : Forces 13 101 13 [1,2,0,12,7,6,11,8,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step260051 : Forces 13 101 13 [1,2,0,0,7,6,11,8,10,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172157 : Forces 13 101 12 [1,2,0,0,7,6,11,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step260048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260049⟩, step260050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260052 : Forces 13 101 13 [1,2,0,0,7,6,0,8,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step260053 : Forces 13 101 13 [1,2,12,0,7,6,0,8,10,11,5,4] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step405315 : Forces 13 101 15 [1,2,0,12,7,6,0,8,10,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step405316 : Forces 13 101 15 [1,2,14,12,7,6,0,8,10,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step405317 : Forces 13 101 15 [1,2,0,12,7,6,14,8,10,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step352014 : Forces 13 101 14 [1,2,0,12,7,6,0,8,10,11,5,4] [] Required := by
  refine splitGap ?_ step405315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260054 : Forces 13 101 13 [1,2,0,12,7,6,0,8,10,11,5,4] [] Required := by
  refine advance 4 6 ?_ step352014
  decide +kernel

theorem step260055 : Forces 13 101 13 [1,2,0,0,7,6,12,8,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step172158 : Forces 13 101 12 [1,2,0,0,7,6,0,8,10,11,5,4] [] Required := by
  refine splitGap ?_ step260052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260053⟩, step260054⟩, True.intro⟩, True.intro⟩, step260055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106441 : Forces 13 101 11 [1,2,0,0,7,6,0,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step172154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172155⟩, step172156⟩, True.intro⟩, True.intro⟩, step172157⟩, True.intro⟩, True.intro⟩, step172158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172159 : Forces 13 101 12 [1,2,0,0,7,6,0,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step172160 : Forces 13 101 12 [1,2,11,0,7,6,0,8,0,10,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step260056 : Forces 13 101 13 [1,2,0,11,7,6,0,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step260057 : Forces 13 101 13 [1,2,12,11,7,6,0,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260058 : Forces 13 101 13 [1,2,0,11,7,6,12,8,0,10,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step405318 : Forces 13 101 15 [1,2,0,11,7,6,0,8,12,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step405319 : Forces 13 101 15 [1,2,14,11,7,6,0,8,12,10,5,4] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step405320 : Forces 13 101 15 [1,2,0,11,7,6,14,8,12,10,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step352015 : Forces 13 101 14 [1,2,0,11,7,6,0,8,12,10,5,4] [] Required := by
  refine splitGap ?_ step405318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260059 : Forces 13 101 13 [1,2,0,11,7,6,0,8,12,10,5,4] [] Required := by
  refine advance 4 6 ?_ step352015
  decide +kernel

theorem step172161 : Forces 13 101 12 [1,2,0,11,7,6,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step260056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260058⟩, True.intro⟩, step260059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172162 : Forces 13 101 12 [1,2,0,0,7,6,11,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step172163 : Forces 13 101 12 [1,2,0,0,7,6,0,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106442 : Forces 13 101 11 [1,2,0,0,7,6,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step172159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172160⟩, step172161⟩, True.intro⟩, True.intro⟩, step172162⟩, True.intro⟩, step172163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54990 : Forces 13 101 10 [1,2,0,0,7,6,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step106437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106438⟩, step106439⟩, True.intro⟩, True.intro⟩, step106440⟩, True.intro⟩, step106441⟩, step106442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24556 : Forces 13 101 9 [1,2,0,0,7,6,0,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54990
  decide +kernel

theorem step106443 : Forces 13 101 11 [1,2,0,0,7,6,0,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step106444 : Forces 13 101 11 [1,2,10,0,7,6,0,0,8,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step172164 : Forces 13 101 12 [1,2,0,10,7,6,0,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step172165 : Forces 13 101 12 [1,2,11,10,7,6,0,0,8,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step172166 : Forces 13 101 12 [1,2,0,10,7,6,11,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step260060 : Forces 13 101 13 [1,2,0,10,7,6,0,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260061 : Forces 13 101 13 [1,2,12,10,7,6,0,11,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step260062 : Forces 13 101 13 [1,2,0,10,7,6,12,11,8,0,5,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step260063 : Forces 13 101 13 [1,2,0,10,7,6,0,11,8,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step172167 : Forces 13 101 12 [1,2,0,10,7,6,0,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step260060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260062⟩, True.intro⟩, True.intro⟩, step260063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260064 : Forces 13 101 13 [1,2,0,10,7,6,0,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step260065 : Forces 13 101 13 [1,2,12,10,7,6,0,0,8,11,5,4] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step405321 : Forces 13 101 15 [1,2,0,10,7,6,12,0,8,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405322 : Forces 13 101 15 [1,2,14,10,7,6,12,0,8,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step432710 : Forces 13 101 16 [1,2,0,10,7,6,12,14,8,11,5,4] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step432711 : Forces 13 101 16 [1,2,15,10,7,6,12,14,8,11,5,4] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step405323 : Forces 13 101 15 [1,2,0,10,7,6,12,14,8,11,5,4] [] Required := by
  refine splitGap ?_ step432710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352016 : Forces 13 101 14 [1,2,0,10,7,6,12,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step405321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260066 : Forces 13 101 13 [1,2,0,10,7,6,12,0,8,11,5,4] [] Required := by
  refine advance 4 6 ?_ step352016
  decide +kernel

theorem step260067 : Forces 13 101 13 [1,2,0,10,7,6,0,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step172168 : Forces 13 101 12 [1,2,0,10,7,6,0,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step260064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260066⟩, step260067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106445 : Forces 13 101 11 [1,2,0,10,7,6,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step172164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172166⟩, step172167⟩, True.intro⟩, step172168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172169 : Forces 13 101 12 [1,2,0,0,7,6,10,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step172170 : Forces 13 101 12 [1,2,11,0,7,6,10,0,8,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step260068 : Forces 13 101 13 [1,2,0,11,7,6,10,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260069 : Forces 13 101 13 [1,2,12,11,7,6,10,0,8,0,5,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step405324 : Forces 13 101 15 [1,2,0,11,7,6,10,12,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405325 : Forces 13 101 15 [1,2,14,11,7,6,10,12,8,0,5,4] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step405326 : Forces 13 101 15 [1,2,0,11,7,6,10,12,8,14,5,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step352017 : Forces 13 101 14 [1,2,0,11,7,6,10,12,8,0,5,4] [] Required := by
  refine splitGap ?_ step405324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260070 : Forces 13 101 13 [1,2,0,11,7,6,10,12,8,0,5,4] [] Required := by
  refine advance 4 6 ?_ step352017
  decide +kernel

theorem step405327 : Forces 13 101 15 [1,2,0,11,7,6,10,0,8,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405328 : Forces 13 101 15 [1,2,14,11,7,6,10,0,8,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step405329 : Forces 13 101 15 [1,2,0,11,7,6,10,14,8,12,5,4] [] Required := by
  refine collision 3 7 7 10 34 ?_
  decide +kernel

theorem step352018 : Forces 13 101 14 [1,2,0,11,7,6,10,0,8,12,5,4] [] Required := by
  refine splitGap ?_ step405327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260071 : Forces 13 101 13 [1,2,0,11,7,6,10,0,8,12,5,4] [] Required := by
  refine advance 4 6 ?_ step352018
  decide +kernel

theorem step172171 : Forces 13 101 12 [1,2,0,11,7,6,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step260068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260070⟩, True.intro⟩, step260071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260072 : Forces 13 101 13 [1,2,0,0,7,6,10,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260073 : Forces 13 101 13 [1,2,12,0,7,6,10,11,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step260074 : Forces 13 101 13 [1,2,0,12,7,6,10,11,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step260075 : Forces 13 101 13 [1,2,0,0,7,6,10,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step172172 : Forces 13 101 12 [1,2,0,0,7,6,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step260072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260073⟩, step260074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172173 : Forces 13 101 12 [1,2,0,0,7,6,10,0,8,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106446 : Forces 13 101 11 [1,2,0,0,7,6,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step172169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172170⟩, step172171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172172⟩, True.intro⟩, step172173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172174 : Forces 13 101 12 [1,2,0,0,7,6,0,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step172175 : Forces 13 101 12 [1,2,11,0,7,6,0,10,8,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step172176 : Forces 13 101 12 [1,2,0,11,7,6,0,10,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step260076 : Forces 13 101 13 [1,2,0,0,7,6,11,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260077 : Forces 13 101 13 [1,2,12,0,7,6,11,10,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step405330 : Forces 13 101 15 [1,2,0,12,7,6,11,10,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405331 : Forces 13 101 15 [1,2,14,12,7,6,11,10,8,0,5,4] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step405332 : Forces 13 101 15 [1,2,0,12,7,6,11,10,8,14,5,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step352019 : Forces 13 101 14 [1,2,0,12,7,6,11,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step405330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260078 : Forces 13 101 13 [1,2,0,12,7,6,11,10,8,0,5,4] [] Required := by
  refine advance 4 6 ?_ step352019
  decide +kernel

theorem step260079 : Forces 13 101 13 [1,2,0,0,7,6,11,10,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step172177 : Forces 13 101 12 [1,2,0,0,7,6,11,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step260076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260077⟩, step260078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260080 : Forces 13 101 13 [1,2,0,0,7,6,0,10,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step260081 : Forces 13 101 13 [1,2,12,0,7,6,0,10,8,11,5,4] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step260082 : Forces 13 101 13 [1,2,0,12,7,6,0,10,8,11,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step260083 : Forces 13 101 13 [1,2,0,0,7,6,12,10,8,11,5,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step172178 : Forces 13 101 12 [1,2,0,0,7,6,0,10,8,11,5,4] [] Required := by
  refine splitGap ?_ step260080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260081⟩, step260082⟩, True.intro⟩, True.intro⟩, step260083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106447 : Forces 13 101 11 [1,2,0,0,7,6,0,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step172174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172175⟩, step172176⟩, True.intro⟩, True.intro⟩, step172177⟩, True.intro⟩, True.intro⟩, step172178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172179 : Forces 13 101 12 [1,2,0,0,7,6,0,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step172180 : Forces 13 101 12 [1,2,11,0,7,6,0,0,8,10,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step172181 : Forces 13 101 12 [1,2,0,11,7,6,0,0,8,10,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step172182 : Forces 13 101 12 [1,2,0,0,7,6,11,0,8,10,5,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step172183 : Forces 13 101 12 [1,2,0,0,7,6,0,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106448 : Forces 13 101 11 [1,2,0,0,7,6,0,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step172179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172180⟩, step172181⟩, True.intro⟩, True.intro⟩, step172182⟩, step172183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54991 : Forces 13 101 10 [1,2,0,0,7,6,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step106443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106444⟩, step106445⟩, True.intro⟩, True.intro⟩, step106446⟩, step106447⟩, True.intro⟩, step106448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24557 : Forces 13 101 9 [1,2,0,0,7,6,0,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54991
  decide +kernel

theorem step24558 : Forces 13 101 9 [1,2,0,0,7,6,0,0,0,8,5,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step11056 : Forces 13 101 8 [1,2,0,0,7,6,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step24552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24553⟩, step24554⟩, True.intro⟩, True.intro⟩, step24555⟩, step24556⟩, step24557⟩, step24558⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
