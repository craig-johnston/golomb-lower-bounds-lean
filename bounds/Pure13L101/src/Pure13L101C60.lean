import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22830 : Forces 13 101 9 [1,2,0,0,6,0,0,0,7,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step22831 : Forces 13 101 9 [1,2,8,0,6,0,0,0,7,0,4,5] [] Required := by
  refine priced 80 [(2,p 0x3262926554c931478c41862083102),(1,p 0x3262925d54c831468a41852082902),(5,p 0x32629255344731468a41852082902),(16,p 0xa52889e318c)] ?_
  decide +kernel

theorem step101618 : Forces 13 101 11 [1,2,0,8,6,0,0,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step101619 : Forces 13 101 11 [1,2,10,8,6,0,0,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step167011 : Forces 13 101 12 [1,2,0,8,6,10,0,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step167012 : Forces 13 101 12 [1,2,11,8,6,10,0,0,7,0,4,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step254127 : Forces 13 101 13 [1,2,0,8,6,10,11,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254128 : Forces 13 101 13 [1,2,12,8,6,10,11,0,7,0,4,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step349645 : Forces 13 101 14 [1,2,0,8,6,10,11,12,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349646 : Forces 13 101 14 [1,2,13,8,6,10,11,12,7,0,4,5] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step349647 : Forces 13 101 14 [1,2,0,8,6,10,11,12,7,13,4,5] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step254129 : Forces 13 101 13 [1,2,0,8,6,10,11,12,7,0,4,5] [] Required := by
  refine splitGap ?_ step349645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254130 : Forces 13 101 13 [1,2,0,8,6,10,11,0,7,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step167013 : Forces 13 101 12 [1,2,0,8,6,10,11,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step254127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254129⟩, True.intro⟩, step254130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167014 : Forces 13 101 12 [1,2,0,8,6,10,0,11,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step254131 : Forces 13 101 13 [1,2,0,8,6,10,0,0,7,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step254132 : Forces 13 101 13 [1,2,12,8,6,10,0,0,7,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step254133 : Forces 13 101 13 [1,2,0,8,6,10,12,0,7,11,4,5] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step349648 : Forces 13 101 14 [1,2,0,8,6,10,0,12,7,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step349649 : Forces 13 101 14 [1,2,13,8,6,10,0,12,7,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step449272 : Forces 13 101 18 [1,2,0,8,6,10,13,12,7,11,4,5] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449273 : Forces 13 101 18 [1,2,17,8,6,10,13,12,7,11,4,5] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step444557 : Forces 13 101 17 [1,2,0,8,6,10,13,12,7,11,4,5] [] Required := by
  refine splitGap ?_ step449272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432301 : Forces 13 101 16 [1,2,0,8,6,10,13,12,7,11,4,5] [] Required := by
  refine advance 4 6 ?_ step444557
  decide +kernel

theorem step404216 : Forces 13 101 15 [1,2,0,8,6,10,13,12,7,11,4,5] [] Required := by
  refine advance 9 11 ?_ step432301
  decide +kernel

theorem step349650 : Forces 13 101 14 [1,2,0,8,6,10,13,12,7,11,4,5] [] Required := by
  refine advance 3 5 ?_ step404216
  decide +kernel

theorem step254134 : Forces 13 101 13 [1,2,0,8,6,10,0,12,7,11,4,5] [] Required := by
  refine splitGap ?_ step349648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167015 : Forces 13 101 12 [1,2,0,8,6,10,0,0,7,11,4,5] [] Required := by
  refine splitGap ?_ step254131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254133⟩, step254134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101620 : Forces 13 101 11 [1,2,0,8,6,10,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167013⟩, step167014⟩, True.intro⟩, step167015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167016 : Forces 13 101 12 [1,2,0,8,6,0,10,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step167017 : Forces 13 101 12 [1,2,11,8,6,0,10,0,7,0,4,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step254135 : Forces 13 101 13 [1,2,0,8,6,11,10,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254136 : Forces 13 101 13 [1,2,12,8,6,11,10,0,7,0,4,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step349651 : Forces 13 101 14 [1,2,0,8,6,11,10,12,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349652 : Forces 13 101 14 [1,2,13,8,6,11,10,12,7,0,4,5] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step349653 : Forces 13 101 14 [1,2,0,8,6,11,10,12,7,13,4,5] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step254137 : Forces 13 101 13 [1,2,0,8,6,11,10,12,7,0,4,5] [] Required := by
  refine splitGap ?_ step349651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254138 : Forces 13 101 13 [1,2,0,8,6,11,10,0,7,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step167018 : Forces 13 101 12 [1,2,0,8,6,11,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step254135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254137⟩, True.intro⟩, step254138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167019 : Forces 13 101 12 [1,2,0,8,6,0,10,11,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step254139 : Forces 13 101 13 [1,2,0,8,6,0,10,0,7,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step254140 : Forces 13 101 13 [1,2,12,8,6,0,10,0,7,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step254141 : Forces 13 101 13 [1,2,0,8,6,12,10,0,7,11,4,5] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step254142 : Forces 13 101 13 [1,2,0,8,6,0,10,12,7,11,4,5] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step167020 : Forces 13 101 12 [1,2,0,8,6,0,10,0,7,11,4,5] [] Required := by
  refine splitGap ?_ step254139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254140⟩, True.intro⟩, True.intro⟩, step254141⟩, True.intro⟩, step254142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101621 : Forces 13 101 11 [1,2,0,8,6,0,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167017⟩, True.intro⟩, True.intro⟩, step167018⟩, True.intro⟩, step167019⟩, True.intro⟩, step167020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101622 : Forces 13 101 11 [1,2,0,8,6,0,0,10,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step101623 : Forces 13 101 11 [1,2,0,8,6,0,0,0,7,10,4,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step51268 : Forces 13 101 10 [1,2,0,8,6,0,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step101618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101619⟩, True.intro⟩, True.intro⟩, step101620⟩, step101621⟩, step101622⟩, True.intro⟩, step101623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22832 : Forces 13 101 9 [1,2,0,8,6,0,0,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51268
  decide +kernel

theorem step101624 : Forces 13 101 11 [1,2,0,0,6,8,0,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step101625 : Forces 13 101 11 [1,2,10,0,6,8,0,0,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step167021 : Forces 13 101 12 [1,2,0,10,6,8,0,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step167022 : Forces 13 101 12 [1,2,11,10,6,8,0,0,7,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step254143 : Forces 13 101 13 [1,2,0,10,6,8,11,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254144 : Forces 13 101 13 [1,2,12,10,6,8,11,0,7,0,4,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step254145 : Forces 13 101 13 [1,2,0,10,6,8,11,12,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step254146 : Forces 13 101 13 [1,2,0,10,6,8,11,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step167023 : Forces 13 101 12 [1,2,0,10,6,8,11,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step254143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254145⟩, True.intro⟩, step254146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254147 : Forces 13 101 13 [1,2,0,10,6,8,0,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step254148 : Forces 13 101 13 [1,2,12,10,6,8,0,11,7,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step349654 : Forces 13 101 14 [1,2,0,10,6,8,12,11,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349655 : Forces 13 101 14 [1,2,13,10,6,8,12,11,7,0,4,5] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step349656 : Forces 13 101 14 [1,2,0,10,6,8,12,11,7,13,4,5] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step254149 : Forces 13 101 13 [1,2,0,10,6,8,12,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step349654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254150 : Forces 13 101 13 [1,2,0,10,6,8,0,11,7,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step167024 : Forces 13 101 12 [1,2,0,10,6,8,0,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step254147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254149⟩, True.intro⟩, True.intro⟩, step254150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254151 : Forces 13 101 13 [1,2,0,10,6,8,0,0,7,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step254152 : Forces 13 101 13 [1,2,12,10,6,8,0,0,7,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254153 : Forces 13 101 13 [1,2,0,10,6,8,12,0,7,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step349657 : Forces 13 101 14 [1,2,0,10,6,8,0,12,7,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step349658 : Forces 13 101 14 [1,2,13,10,6,8,0,12,7,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349659 : Forces 13 101 14 [1,2,0,10,6,8,13,12,7,11,4,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step254154 : Forces 13 101 13 [1,2,0,10,6,8,0,12,7,11,4,5] [] Required := by
  refine splitGap ?_ step349657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167025 : Forces 13 101 12 [1,2,0,10,6,8,0,0,7,11,4,5] [] Required := by
  refine splitGap ?_ step254151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254153⟩, step254154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101626 : Forces 13 101 11 [1,2,0,10,6,8,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167023⟩, step167024⟩, True.intro⟩, step167025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167026 : Forces 13 101 12 [1,2,0,0,6,8,10,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step167027 : Forces 13 101 12 [1,2,11,0,6,8,10,0,7,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step254155 : Forces 13 101 13 [1,2,0,11,6,8,10,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254156 : Forces 13 101 13 [1,2,12,11,6,8,10,0,7,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step349660 : Forces 13 101 14 [1,2,0,11,6,8,10,12,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349661 : Forces 13 101 14 [1,2,13,11,6,8,10,12,7,0,4,5] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step349662 : Forces 13 101 14 [1,2,0,11,6,8,10,12,7,13,4,5] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step254157 : Forces 13 101 13 [1,2,0,11,6,8,10,12,7,0,4,5] [] Required := by
  refine splitGap ?_ step349660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349663 : Forces 13 101 14 [1,2,0,11,6,8,10,0,7,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step349664 : Forces 13 101 14 [1,2,13,11,6,8,10,0,7,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step349665 : Forces 13 101 14 [1,2,0,11,6,8,10,13,7,12,4,5] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step254158 : Forces 13 101 13 [1,2,0,11,6,8,10,0,7,12,4,5] [] Required := by
  refine splitGap ?_ step349663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167028 : Forces 13 101 12 [1,2,0,11,6,8,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step254155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254157⟩, True.intro⟩, step254158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167029 : Forces 13 101 12 [1,2,0,0,6,8,10,11,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step167030 : Forces 13 101 12 [1,2,0,0,6,8,10,0,7,11,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step101627 : Forces 13 101 11 [1,2,0,0,6,8,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167027⟩, step167028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167029⟩, True.intro⟩, step167030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167031 : Forces 13 101 12 [1,2,0,0,6,8,0,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step167032 : Forces 13 101 12 [1,2,11,0,6,8,0,10,7,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step167033 : Forces 13 101 12 [1,2,0,11,6,8,0,10,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step254159 : Forces 13 101 13 [1,2,0,0,6,8,11,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254160 : Forces 13 101 13 [1,2,12,0,6,8,11,10,7,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step254161 : Forces 13 101 13 [1,2,0,12,6,8,11,10,7,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step254162 : Forces 13 101 13 [1,2,0,0,6,8,11,10,7,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step167034 : Forces 13 101 12 [1,2,0,0,6,8,11,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step254159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254160⟩, step254161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254163 : Forces 13 101 13 [1,2,0,0,6,8,0,10,7,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step254164 : Forces 13 101 13 [1,2,12,0,6,8,0,10,7,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254165 : Forces 13 101 13 [1,2,0,12,6,8,0,10,7,11,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step254166 : Forces 13 101 13 [1,2,0,0,6,8,12,10,7,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step167035 : Forces 13 101 12 [1,2,0,0,6,8,0,10,7,11,4,5] [] Required := by
  refine splitGap ?_ step254163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254164⟩, step254165⟩, True.intro⟩, True.intro⟩, step254166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101628 : Forces 13 101 11 [1,2,0,0,6,8,0,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step167031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167032⟩, step167033⟩, True.intro⟩, True.intro⟩, step167034⟩, True.intro⟩, True.intro⟩, step167035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101629 : Forces 13 101 11 [1,2,0,0,6,8,0,0,7,10,4,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step51269 : Forces 13 101 10 [1,2,0,0,6,8,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step101624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101625⟩, step101626⟩, True.intro⟩, True.intro⟩, step101627⟩, step101628⟩, True.intro⟩, step101629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22833 : Forces 13 101 9 [1,2,0,0,6,8,0,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51269
  decide +kernel

theorem step101630 : Forces 13 101 11 [1,2,0,0,6,0,8,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step167036 : Forces 13 101 12 [1,2,10,0,6,0,8,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step167037 : Forces 13 101 12 [1,2,10,11,6,0,8,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step404217 : Forces 13 101 15 [1,2,10,0,6,11,8,0,7,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404218 : Forces 13 101 15 [1,2,10,14,6,11,8,0,7,0,4,5] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step432302 : Forces 13 101 16 [1,2,10,0,6,11,8,14,7,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432303 : Forces 13 101 16 [1,2,10,15,6,11,8,14,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step432304 : Forces 13 101 16 [1,2,10,0,6,11,8,14,7,15,4,5] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step404219 : Forces 13 101 15 [1,2,10,0,6,11,8,14,7,0,4,5] [] Required := by
  refine splitGap ?_ step432302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404220 : Forces 13 101 15 [1,2,10,0,6,11,8,0,7,14,4,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step349666 : Forces 13 101 14 [1,2,10,0,6,11,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step404217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404219⟩, True.intro⟩, step404220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254167 : Forces 13 101 13 [1,2,10,0,6,11,8,0,7,0,4,5] [] Required := by
  refine advance 0 3 ?_ step349666
  decide +kernel

theorem step167038 : Forces 13 101 12 [1,2,10,0,6,11,8,0,7,0,4,5] [] Required := by
  refine advance 1 3 ?_ step254167
  decide +kernel

theorem step404221 : Forces 13 101 15 [1,2,10,0,6,0,8,11,7,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step404222 : Forces 13 101 15 [1,2,10,14,6,0,8,11,7,0,4,5] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step432305 : Forces 13 101 16 [1,2,10,0,6,14,8,11,7,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432306 : Forces 13 101 16 [1,2,10,15,6,14,8,11,7,0,4,5] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step432307 : Forces 13 101 16 [1,2,10,0,6,14,8,11,7,15,4,5] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step404223 : Forces 13 101 15 [1,2,10,0,6,14,8,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step432305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404224 : Forces 13 101 15 [1,2,10,0,6,0,8,11,7,14,4,5] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step349667 : Forces 13 101 14 [1,2,10,0,6,0,8,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step404221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404222⟩, True.intro⟩, step404223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254168 : Forces 13 101 13 [1,2,10,0,6,0,8,11,7,0,4,5] [] Required := by
  refine advance 0 3 ?_ step349667
  decide +kernel

theorem step167039 : Forces 13 101 12 [1,2,10,0,6,0,8,11,7,0,4,5] [] Required := by
  refine advance 1 3 ?_ step254168
  decide +kernel

theorem step167040 : Forces 13 101 12 [1,2,10,0,6,0,8,0,7,11,4,5] [] Required := by
  refine priced 10003 [(230,p 0x324a0e3c731468c41852082902),(115,p 0x324a0e3c731468a41852082902),(230,p 0x26420e3c731468a41852082902),(2299,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step101631 : Forces 13 101 11 [1,2,10,0,6,0,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167037⟩, True.intro⟩, step167038⟩, True.intro⟩, step167039⟩, True.intro⟩, step167040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167041 : Forces 13 101 12 [1,2,0,10,6,0,8,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step167042 : Forces 13 101 12 [1,2,11,10,6,0,8,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step254169 : Forces 13 101 13 [1,2,0,10,6,11,8,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254170 : Forces 13 101 13 [1,2,12,10,6,11,8,0,7,0,4,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step254171 : Forces 13 101 13 [1,2,0,10,6,11,8,12,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step254172 : Forces 13 101 13 [1,2,0,10,6,11,8,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step167043 : Forces 13 101 12 [1,2,0,10,6,11,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step254169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254171⟩, True.intro⟩, step254172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254173 : Forces 13 101 13 [1,2,0,10,6,0,8,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step254174 : Forces 13 101 13 [1,2,12,10,6,0,8,11,7,0,4,5] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c83143988),(666,p 0x3262924473143188)] ?_
  decide +kernel

theorem step254175 : Forces 13 101 13 [1,2,0,10,6,12,8,11,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step254176 : Forces 13 101 13 [1,2,0,10,6,0,8,11,7,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step167044 : Forces 13 101 12 [1,2,0,10,6,0,8,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step254173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254174⟩, True.intro⟩, True.intro⟩, step254175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254177 : Forces 13 101 13 [1,2,0,10,6,0,8,0,7,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step254178 : Forces 13 101 13 [1,2,12,10,6,0,8,0,7,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254179 : Forces 13 101 13 [1,2,0,10,6,12,8,0,7,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step254180 : Forces 13 101 13 [1,2,0,10,6,0,8,12,7,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step167045 : Forces 13 101 12 [1,2,0,10,6,0,8,0,7,11,4,5] [] Required := by
  refine splitGap ?_ step254177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254178⟩, True.intro⟩, True.intro⟩, step254179⟩, True.intro⟩, step254180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101632 : Forces 13 101 11 [1,2,0,10,6,0,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167042⟩, True.intro⟩, True.intro⟩, step167043⟩, True.intro⟩, step167044⟩, True.intro⟩, step167045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167046 : Forces 13 101 12 [1,2,0,0,6,10,8,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step254181 : Forces 13 101 13 [1,2,11,0,6,10,8,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step254182 : Forces 13 101 13 [1,2,11,12,6,10,8,0,7,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step432308 : Forces 13 101 16 [1,2,11,0,6,10,8,12,7,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449274 : Forces 13 101 18 [1,2,11,15,6,10,8,12,7,0,4,5] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449275 : Forces 13 101 18 [1,2,11,15,6,10,8,12,7,17,4,5] [] Required := by
  refine collision 2 4 9 12 26 ?_
  decide +kernel

theorem step444558 : Forces 13 101 17 [1,2,11,15,6,10,8,12,7,0,4,5] [] Required := by
  refine splitGap ?_ step449274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432309 : Forces 13 101 16 [1,2,11,15,6,10,8,12,7,0,4,5] [] Required := by
  refine advance 4 6 ?_ step444558
  decide +kernel

theorem step432310 : Forces 13 101 16 [1,2,11,0,6,10,8,12,7,15,4,5] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step404225 : Forces 13 101 15 [1,2,11,0,6,10,8,12,7,0,4,5] [] Required := by
  refine splitGap ?_ step432308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349668 : Forces 13 101 14 [1,2,11,0,6,10,8,12,7,0,4,5] [] Required := by
  refine advance 0 3 ?_ step404225
  decide +kernel

theorem step254183 : Forces 13 101 13 [1,2,11,0,6,10,8,12,7,0,4,5] [] Required := by
  refine advance 1 3 ?_ step349668
  decide +kernel

theorem step254184 : Forces 13 101 13 [1,2,11,0,6,10,8,0,7,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step167047 : Forces 13 101 12 [1,2,11,0,6,10,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step254181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step254182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254183⟩, True.intro⟩, step254184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254185 : Forces 13 101 13 [1,2,0,11,6,10,8,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254186 : Forces 13 101 13 [1,2,12,11,6,10,8,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step254187 : Forces 13 101 13 [1,2,0,11,6,10,8,12,7,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254188 : Forces 13 101 13 [1,2,0,11,6,10,8,0,7,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step167048 : Forces 13 101 12 [1,2,0,11,6,10,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step254185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254187⟩, True.intro⟩, step254188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167049 : Forces 13 101 12 [1,2,0,0,6,10,8,11,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step167050 : Forces 13 101 12 [1,2,0,0,6,10,8,0,7,11,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step101633 : Forces 13 101 11 [1,2,0,0,6,10,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step167046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167047⟩, step167048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167049⟩, True.intro⟩, step167050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167051 : Forces 13 101 12 [1,2,0,0,6,0,8,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step254189 : Forces 13 101 13 [1,2,11,0,6,0,8,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step254190 : Forces 13 101 13 [1,2,11,12,6,0,8,10,7,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step254191 : Forces 13 101 13 [1,2,11,0,6,12,8,10,7,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254192 : Forces 13 101 13 [1,2,11,0,6,0,8,10,7,12,4,5] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step167052 : Forces 13 101 12 [1,2,11,0,6,0,8,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step254189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step254190⟩, True.intro⟩, step254191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167053 : Forces 13 101 12 [1,2,0,11,6,0,8,10,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step167054 : Forces 13 101 12 [1,2,0,0,6,11,8,10,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step167055 : Forces 13 101 12 [1,2,0,0,6,0,8,10,7,11,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step101634 : Forces 13 101 11 [1,2,0,0,6,0,8,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step167051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167052⟩, step167053⟩, True.intro⟩, step167054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167056 : Forces 13 101 12 [1,2,0,0,6,0,8,0,7,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step167057 : Forces 13 101 12 [1,2,11,0,6,0,8,0,7,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step167058 : Forces 13 101 12 [1,2,0,11,6,0,8,0,7,10,4,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step167059 : Forces 13 101 12 [1,2,0,0,6,11,8,0,7,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step167060 : Forces 13 101 12 [1,2,0,0,6,0,8,11,7,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step101635 : Forces 13 101 11 [1,2,0,0,6,0,8,0,7,10,4,5] [] Required := by
  refine splitGap ?_ step167056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167057⟩, step167058⟩, True.intro⟩, step167059⟩, True.intro⟩, step167060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51270 : Forces 13 101 10 [1,2,0,0,6,0,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step101630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101631⟩, step101632⟩, True.intro⟩, step101633⟩, True.intro⟩, step101634⟩, True.intro⟩, step101635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22834 : Forces 13 101 9 [1,2,0,0,6,0,8,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51270
  decide +kernel

theorem step101636 : Forces 13 101 11 [1,2,0,0,6,0,0,8,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step101637 : Forces 13 101 11 [1,2,10,0,6,0,0,8,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step101638 : Forces 13 101 11 [1,2,0,10,6,0,0,8,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step167061 : Forces 13 101 12 [1,2,0,0,6,10,0,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step167062 : Forces 13 101 12 [1,2,11,0,6,10,0,8,7,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step167063 : Forces 13 101 12 [1,2,0,11,6,10,0,8,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step254193 : Forces 13 101 13 [1,2,0,0,6,10,11,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254194 : Forces 13 101 13 [1,2,12,0,6,10,11,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step254195 : Forces 13 101 13 [1,2,0,12,6,10,11,8,7,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step254196 : Forces 13 101 13 [1,2,0,0,6,10,11,8,7,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step167064 : Forces 13 101 12 [1,2,0,0,6,10,11,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step254193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254194⟩, step254195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167065 : Forces 13 101 12 [1,2,0,0,6,10,0,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101639 : Forces 13 101 11 [1,2,0,0,6,10,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step167061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167062⟩, step167063⟩, True.intro⟩, True.intro⟩, step167064⟩, True.intro⟩, True.intro⟩, step167065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167066 : Forces 13 101 12 [1,2,0,0,6,0,10,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step254197 : Forces 13 101 13 [1,2,11,0,6,0,10,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step254198 : Forces 13 101 13 [1,2,11,12,6,0,10,8,7,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step254199 : Forces 13 101 13 [1,2,11,0,6,12,10,8,7,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254200 : Forces 13 101 13 [1,2,11,0,6,0,10,8,7,12,4,5] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step167067 : Forces 13 101 12 [1,2,11,0,6,0,10,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step254197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step254198⟩, True.intro⟩, step254199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167068 : Forces 13 101 12 [1,2,0,11,6,0,10,8,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step254201 : Forces 13 101 13 [1,2,0,0,6,11,10,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254202 : Forces 13 101 13 [1,2,12,0,6,11,10,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step254203 : Forces 13 101 13 [1,2,0,12,6,11,10,8,7,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254204 : Forces 13 101 13 [1,2,0,0,6,11,10,8,7,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step167069 : Forces 13 101 12 [1,2,0,0,6,11,10,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step254201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254202⟩, step254203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167070 : Forces 13 101 12 [1,2,0,0,6,0,10,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101640 : Forces 13 101 11 [1,2,0,0,6,0,10,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step167066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167067⟩, step167068⟩, True.intro⟩, step167069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101641 : Forces 13 101 11 [1,2,0,0,6,0,0,8,7,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step51271 : Forces 13 101 10 [1,2,0,0,6,0,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step101636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101637⟩, step101638⟩, True.intro⟩, step101639⟩, step101640⟩, True.intro⟩, True.intro⟩, step101641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22835 : Forces 13 101 9 [1,2,0,0,6,0,0,8,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51271
  decide +kernel

theorem step22836 : Forces 13 101 9 [1,2,0,0,6,0,0,0,7,8,4,5] [] Required := by
  refine priced 9998 [(533,p 0xcaa990628f2c518828c2),(400,p 0xaa678e628d2c418820c2),(267,p 0x9a278e628d1c318818c2),(267,p 0x9a278e628b1c318818c2),(266,p 0x99e78c628b1c318818c2)] ?_
  decide +kernel

theorem step10635 : Forces 13 101 8 [1,2,0,0,6,0,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step22830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22831⟩, step22832⟩, True.intro⟩, step22833⟩, step22834⟩, step22835⟩, True.intro⟩, step22836⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
