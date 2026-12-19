import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22599 : Forces 13 101 9 [1,2,0,0,5,0,0,0,7,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step22600 : Forces 13 101 9 [1,2,8,0,5,0,0,0,7,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22601 : Forces 13 101 9 [1,2,0,8,5,0,0,0,7,0,4,6] [] Required := by
  refine priced 9999 [(370,p 0x3262926554c831439882c518828c2),(741,p 0x3262925d34c731439882c518828c2),(370,p 0x294a1e318c)] ?_
  decide +kernel

theorem step50801 : Forces 13 101 10 [1,2,0,0,5,8,0,0,7,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step50802 : Forces 13 101 10 [1,2,9,0,5,8,0,0,7,0,4,6] [] Required := by
  refine priced 10001 [(455,p 0x19314932a92730839478c41862083102),(454,p 0x1931492e990730739468a41852082902),(1818,p 0x294a2239ce)] ?_
  decide +kernel

theorem step50803 : Forces 13 101 10 [1,2,0,9,5,8,0,0,7,0,4,6] [] Required := by
  refine priced 9997 [(238,p 0x19314932a94730939441c834618830c2),(476,p 0x19314932a92730939439c834618830c2),(476,p 0xc96a4933c739839ca1c318818c2),(239,p 0xa52839ce)] ?_
  decide +kernel

theorem step166164 : Forces 13 101 12 [1,2,0,0,5,8,9,0,7,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166165 : Forces 13 101 12 [1,2,11,0,5,8,9,0,7,0,4,6] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step166166 : Forces 13 101 12 [1,2,0,11,5,8,9,0,7,0,4,6] [] Required := by
  refine priced 10001 [(952,p 0x64c524b928389418420a2c518828c2),(477,p 0x192d4926420e1c318818c2)] ?_
  decide +kernel

theorem step166167 : Forces 13 101 12 [1,2,0,0,5,8,9,11,7,0,4,6] [] Required := by
  refine priced 10003 [(667,p 0x326292314816a38f34618830c2),(666,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step166168 : Forces 13 101 12 [1,2,0,0,5,8,9,0,7,11,4,6] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step101315 : Forces 13 101 11 [1,2,0,0,5,8,9,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step166164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166165⟩, step166166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166167⟩, True.intro⟩, step166168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50804 : Forces 13 101 10 [1,2,0,0,5,8,9,0,7,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101315
  decide +kernel

theorem step50805 : Forces 13 101 10 [1,2,0,0,5,8,0,9,7,0,4,6] [] Required := by
  refine priced 9997 [(317,p 0x19314918a41724e612728f34618830c2),(477,p 0x19314918a41524e612728d2c518828c2),(158,p 0x19314918a41324e610728d2c518828c2),(159,p 0x2d4a0e73891c318818c2)] ?_
  decide +kernel

theorem step50806 : Forces 13 101 10 [1,2,0,0,5,8,0,0,7,9,4,6] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step22602 : Forces 13 101 9 [1,2,0,0,5,8,0,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step50801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50802⟩, step50803⟩, True.intro⟩, True.intro⟩, step50804⟩, step50805⟩, True.intro⟩, step50806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50807 : Forces 13 101 10 [1,2,0,0,5,0,8,0,7,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50808 : Forces 13 101 10 [1,2,9,0,5,0,8,0,7,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1931492a4a0e44731468a41852082902),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step50809 : Forces 13 101 10 [1,2,0,9,5,0,8,0,7,0,4,6] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step166169 : Forces 13 101 12 [1,2,0,0,5,9,8,0,7,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166170 : Forces 13 101 12 [1,2,11,0,5,9,8,0,7,0,4,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step166171 : Forces 13 101 12 [1,2,0,11,5,9,8,0,7,0,4,6] [] Required := by
  refine priced 10001 [(952,p 0x64c524b928389418420a2c518828c2),(477,p 0x192d4926420e1c318818c2)] ?_
  decide +kernel

theorem step166172 : Forces 13 101 12 [1,2,0,0,5,9,8,11,7,0,4,6] [] Required := by
  refine priced 10000 [(926,p 0x3262922d4814a38f2c518828c2),(185,p 0xc96a48b1c318818c2),(370,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step166173 : Forces 13 101 12 [1,2,0,0,5,9,8,0,7,11,4,6] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step101316 : Forces 13 101 11 [1,2,0,0,5,9,8,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step166169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166170⟩, step166171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166172⟩, True.intro⟩, step166173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50810 : Forces 13 101 10 [1,2,0,0,5,9,8,0,7,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101316
  decide +kernel

theorem step50811 : Forces 13 101 10 [1,2,0,0,5,0,8,9,7,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step50812 : Forces 13 101 10 [1,2,0,0,5,0,8,0,7,9,4,6] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22603 : Forces 13 101 9 [1,2,0,0,5,0,8,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step50807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50808⟩, step50809⟩, True.intro⟩, step50810⟩, True.intro⟩, step50811⟩, True.intro⟩, step50812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22604 : Forces 13 101 9 [1,2,0,0,5,0,0,8,7,0,4,6] [] Required := by
  refine priced 10000 [(270,p 0x32629231482a992628f34618830c2),(451,p 0x32629231482a992628d2c518828c2),(270,p 0x32629231482a990628d2c518828c2),(90,p 0xa52879a318a1c318818c2)] ?_
  decide +kernel

theorem step22605 : Forces 13 101 9 [1,2,0,0,5,0,0,0,7,8,4,6] [] Required := by
  refine priced 9998 [(533,p 0xcaa990628f2c518828c2),(400,p 0xaa678e628d2c418820c2),(267,p 0x9a278e628d1c318818c2),(267,p 0x9a278e628b1c318818c2),(266,p 0x99e78c628b1c318818c2)] ?_
  decide +kernel

theorem step10555 : Forces 13 101 8 [1,2,0,0,5,0,0,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step22599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22600⟩, step22601⟩, True.intro⟩, step22602⟩, step22603⟩, step22604⟩, True.intro⟩, step22605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22606 : Forces 13 101 9 [1,2,0,0,5,0,0,0,0,7,4,6] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step22607 : Forces 13 101 9 [1,2,8,0,5,0,0,0,0,7,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22608 : Forces 13 101 9 [1,2,0,8,5,0,0,0,0,7,4,6] [] Required := by
  refine priced 9 [(1,p 0x195d344731439882c518828c2),(1,p 0x2689e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step50813 : Forces 13 101 10 [1,2,0,0,5,8,0,0,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step50814 : Forces 13 101 10 [1,2,9,0,5,8,0,0,0,7,4,6] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step50815 : Forces 13 101 10 [1,2,0,9,5,8,0,0,0,7,4,6] [] Required := by
  refine priced 9 [(1,p 0xcae990730839439c82c518828c2),(1,p 0x9a239ce)] ?_
  decide +kernel

theorem step50816 : Forces 13 101 10 [1,2,0,0,5,8,9,0,0,7,4,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step253429 : Forces 13 101 13 [1,2,0,0,5,8,0,9,0,7,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step253430 : Forces 13 101 13 [1,2,12,0,5,8,0,9,0,7,4,6] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step253431 : Forces 13 101 13 [1,2,0,12,5,8,0,9,0,7,4,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step253432 : Forces 13 101 13 [1,2,0,0,5,8,12,9,0,7,4,6] [] Required := by
  refine priced 10000 [(1667,p 0xb92940b1c318818c2),(1666,p 0x14948b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step253433 : Forces 13 101 13 [1,2,0,0,5,8,0,9,12,7,4,6] [] Required := by
  refine priced 9999 [(833,p 0x1324e610728f2c518828c2),(834,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step166174 : Forces 13 101 12 [1,2,0,0,5,8,0,9,0,7,4,6] [] Required := by
  refine splitGap ?_ step253429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253430⟩, step253431⟩, True.intro⟩, True.intro⟩, step253432⟩, True.intro⟩, step253433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101317 : Forces 13 101 11 [1,2,0,0,5,8,0,9,0,7,4,6] [] Required := by
  refine advance 9 11 ?_ step166174
  decide +kernel

theorem step50817 : Forces 13 101 10 [1,2,0,0,5,8,0,9,0,7,4,6] [] Required := by
  refine advance 10 12 ?_ step101317
  decide +kernel

theorem step50818 : Forces 13 101 10 [1,2,0,0,5,8,0,0,9,7,4,6] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step22609 : Forces 13 101 9 [1,2,0,0,5,8,0,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step50813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50814⟩, step50815⟩, True.intro⟩, True.intro⟩, step50816⟩, step50817⟩, step50818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50819 : Forces 13 101 10 [1,2,0,0,5,0,8,0,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50820 : Forces 13 101 10 [1,2,9,0,5,0,8,0,0,7,4,6] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step50821 : Forces 13 101 10 [1,2,0,9,5,0,8,0,0,7,4,6] [] Required := by
  refine priced 9 [(1,p 0xcae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step50822 : Forces 13 101 10 [1,2,0,0,5,9,8,0,0,7,4,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step50823 : Forces 13 101 10 [1,2,0,0,5,0,8,9,0,7,4,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step50824 : Forces 13 101 10 [1,2,0,0,5,0,8,0,9,7,4,6] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22610 : Forces 13 101 9 [1,2,0,0,5,0,8,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step50819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50820⟩, step50821⟩, True.intro⟩, step50822⟩, True.intro⟩, step50823⟩, step50824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50825 : Forces 13 101 10 [1,2,0,0,5,0,0,8,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step50826 : Forces 13 101 10 [1,2,9,0,5,0,0,8,0,7,4,6] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step50827 : Forces 13 101 10 [1,2,0,9,5,0,0,8,0,7,4,6] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step253434 : Forces 13 101 13 [1,2,0,0,5,9,0,8,0,7,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step253435 : Forces 13 101 13 [1,2,12,0,5,9,0,8,0,7,4,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step253436 : Forces 13 101 13 [1,2,0,12,5,9,0,8,0,7,4,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step349349 : Forces 13 101 14 [1,2,0,0,5,9,12,8,0,7,4,6] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step349350 : Forces 13 101 14 [1,2,13,0,5,9,12,8,0,7,4,6] [] Required := by
  refine priced 5 [(1,p 0x5494a03108),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step432256 : Forces 13 101 16 [1,2,0,13,5,9,12,8,0,7,4,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432257 : Forces 13 101 16 [1,2,15,13,5,9,12,8,0,7,4,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432258 : Forces 13 101 16 [1,2,0,13,5,9,12,8,15,7,4,6] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step404115 : Forces 13 101 15 [1,2,0,13,5,9,12,8,0,7,4,6] [] Required := by
  refine splitGap ?_ step432256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349351 : Forces 13 101 14 [1,2,0,13,5,9,12,8,0,7,4,6] [] Required := by
  refine advance 4 6 ?_ step404115
  decide +kernel

theorem step349352 : Forces 13 101 14 [1,2,0,0,5,9,12,8,13,7,4,6] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step253437 : Forces 13 101 13 [1,2,0,0,5,9,12,8,0,7,4,6] [] Required := by
  refine splitGap ?_ step349349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349350⟩, step349351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253438 : Forces 13 101 13 [1,2,0,0,5,9,0,8,12,7,4,6] [] Required := by
  refine priced 9999 [(833,p 0x1324e610728f2c518828c2),(834,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step166175 : Forces 13 101 12 [1,2,0,0,5,9,0,8,0,7,4,6] [] Required := by
  refine splitGap ?_ step253434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253435⟩, step253436⟩, True.intro⟩, True.intro⟩, step253437⟩, True.intro⟩, step253438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101318 : Forces 13 101 11 [1,2,0,0,5,9,0,8,0,7,4,6] [] Required := by
  refine advance 9 11 ?_ step166175
  decide +kernel

theorem step50828 : Forces 13 101 10 [1,2,0,0,5,9,0,8,0,7,4,6] [] Required := by
  refine advance 10 12 ?_ step101318
  decide +kernel

theorem step50829 : Forces 13 101 10 [1,2,0,0,5,0,9,8,0,7,4,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step50830 : Forces 13 101 10 [1,2,0,0,5,0,0,8,9,7,4,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step22611 : Forces 13 101 9 [1,2,0,0,5,0,0,8,0,7,4,6] [] Required := by
  refine splitGap ?_ step50825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50826⟩, step50827⟩, True.intro⟩, step50828⟩, step50829⟩, True.intro⟩, step50830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22612 : Forces 13 101 9 [1,2,0,0,5,0,0,0,8,7,4,6] [] Required := by
  refine priced 9998 [(533,p 0xcaa990628f2c518828c2),(400,p 0xaa678e628d2c418820c2),(267,p 0x9a278e628d1c318818c2),(267,p 0x9a278e628b1c318818c2),(266,p 0x99e78c628b1c318818c2)] ?_
  decide +kernel

theorem step10556 : Forces 13 101 8 [1,2,0,0,5,0,0,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step22606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22607⟩, step22608⟩, True.intro⟩, step22609⟩, step22610⟩, step22611⟩, step22612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4239 : Forces 13 101 7 [1,2,0,0,0,5,0,0,0,0,4,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca649cc44f2c518828c2),(1,p 0x64c62ccb29a641cc3cd24418820c2),(1,p 0x64c62cca69a239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4240 : Forces 13 101 7 [1,2,6,0,0,5,0,0,0,0,4,0] [] Required := by
  refine priced 9999 [(72,p 0x32631665965524e62678e41872083102),(290,p 0x32631665965324e62268c41862083102),(73,p 0x3263166595d324e62268c41862083102),(579,p 0x3263166594d320e61e68841842082102),(508,p 0xc98c5995534483986922106),(72,p 0x3263165d34d11ce61a2108),(435,p 0x32631655344739c294a)] ?_
  decide +kernel

theorem step4241 : Forces 13 101 7 [1,2,0,6,0,5,0,0,0,0,4,0] [] Required := by
  refine priced 10000 [(256,p 0x32631665965728e622414834618830c2),(257,p 0x32631665965324e62239482c518828c2),(513,p 0x3263166594d320e61e314824418820c2),(256,p 0x3263166574d120e61e314824418820c2),(256,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step4242 : Forces 13 101 7 [1,2,0,0,6,5,0,0,0,0,4,0] [] Required := by
  refine priced 10002 [(131,p 0x32631665965728e612729134618830c2),(499,p 0x32631665965524e610728f34618830c2),(105,p 0x3263166574d120e60e728d1c318818c2),(367,p 0x3263166574d11ce60e728b1c318818c2),(105,p 0x3263166554d11ce60e728b1c318818c2),(53,p 0x3263166534d11ce60e728b1c318818c2),(131,p 0x19318b329a688e730b1c318818c2),(53,p 0x19318b2e9a688e73091c318818c2)] ?_
  decide +kernel

theorem step4243 : Forces 13 101 7 [1,2,0,0,0,5,6,0,0,0,4,0] [] Required := by
  refine priced 9999 [(286,p 0x32631665964c41c5a0c4d13c718838c2),(17,p 0x3263166595ca41c4a0c44f24418820c2),(758,p 0x3263166594c941c420c3cd24418820c2),(117,p 0x3263166574c841c420c3cb1c318818c2),(236,p 0x32631665344841c420c3491c318818c2)] ?_
  decide +kernel

theorem step10557 : Forces 13 101 8 [1,2,0,0,0,5,0,6,0,0,4,0] [7] Required := by
  refine priced 18 [(1,p 0x32631665931282649cc44f2c518828c2),(1,p 0x32631665925282641cc3cd24418820c2),(1,p 0x32631665325282239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step10558 : Forces 13 101 8 [1,2,7,0,0,5,0,6,0,0,4,0] [] Required := by
  refine priced 10002 [(411,p 0x19318b32c98941524e62268c41852082902),(222,p 0x19318b32c98941324e62268c41852082902),(126,p 0x19318b32c96941320e62268a41852082902),(159,p 0x19318b32b94941320e62258a41852082902),(601,p 0x64c62cca64a504483986922106),(32,p 0x19318b32992940839c5922106),(31,p 0x64c62ca92948839c294a),(665,p 0x6318)] ?_
  decide +kernel

theorem step10559 : Forces 13 101 8 [1,2,0,7,0,5,0,6,0,0,4,0] [] Required := by
  refine priced 10000 [(268,p 0x19318b32c98941928e622414834518828c2),(17,p 0x19318b32c98941324e622394834518828c2),(453,p 0x19318b32c98941324e62239482c518828c2),(17,p 0x19318b32c98941120e61e31482c518828c2),(470,p 0x19318b32a92941120e61a314824418820c2),(25,p 0x326316314a10738b14a41220c4),(59,p 0x64c62c6294),(4178,p 0x6318)] ?_
  decide +kernel

theorem step10560 : Forces 13 101 8 [1,2,0,0,7,5,0,6,0,0,4,0] [] Required := by
  refine priced 10000 [(833,p 0x19318b32c98941324e610728f2c518828c2),(834,p 0xc98c5994c94a088e730b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step10561 : Forces 13 101 8 [1,2,0,0,0,5,7,6,0,0,4,0] [] Required := by
  refine priced 9999 [(86,p 0x19318b32c98940c49c624c65344818840c2),(29,p 0x19318b32c98940c49c624c4d344818840c2),(86,p 0x19318b32c98940c49c624c4cf3c718838c2),(891,p 0xc98c5996494a04a4e3cd24418820c2),(431,p 0x64c62cca64a5034b1c318818c2),(3621,p 0x6318)] ?_
  decide +kernel

theorem step10562 : Forces 13 101 8 [1,2,0,0,0,5,0,6,7,0,4,0] [] Required := by
  refine priced 73 [(1,p 0x19318b32629231482e51cc4cf2c518828c2),(5,p 0x19318b32629231482649cc44f2c518828c2),(1,p 0x19318b32629231482649cc44d2c518828c2),(1,p 0x19318b325a9229482649cc3c924418820c2)] ?_
  decide +kernel

theorem step10563 : Forces 13 101 8 [1,2,0,0,0,5,0,6,0,7,4,0] [] Required := by
  refine priced 9997 [(45,p 0x19318b18c51931282e59cc4d13c618830c2),(128,p 0x19318b18c51931282e59cc45134618830c2),(45,p 0x19318b18c51931282a51cc44f34618830c2),(21,p 0x19318b18c51931282241cc44f34418820c2),(12,p 0x19318b18c51931282241cc44d24418820c2),(145,p 0x19318b18c51931282241cc3cd24418820c2),(160,p 0x19318b18c51929282241cc3cd24418820c2),(602,p 0x19318b18c51729282241cc3cd24418820c2),(21,p 0x19318b18c51729282241cc3cd24318818c2),(157,p 0x19318b18c51729282241cc3cd1c318818c2),(20,p 0x19318b18c51725282241cc3cd1c318818c2),(140,p 0x64c62c63142d292241cc3cd1c318818c2),(66,p 0x64c62c631425292241cc3491c318818c2),(140,p 0x64c62c631425291e39cc3491c318818c2),(3298,p 0x6318)] ?_
  decide +kernel

theorem step22613 : Forces 13 101 9 [1,2,0,0,0,5,0,6,0,0,4,7] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22614 : Forces 13 101 9 [1,2,8,0,0,5,0,6,0,0,4,7] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step22615 : Forces 13 101 9 [1,2,0,8,0,5,0,6,0,0,4,7] [] Required := by
  refine priced 10003 [(417,p 0x32c98941728e622414834618830c2),(416,p 0x32b94941320e61e314824418820c2),(417,p 0x32b94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step22616 : Forces 13 101 9 [1,2,0,0,8,5,0,6,0,0,4,7] [] Required := by
  refine priced 33 [(1,p 0x32c98941728e612729134618830c2),(1,p 0x32c98941524e610728f34618830c2),(2,p 0x195494a088e730b1c318818c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step22617 : Forces 13 101 9 [1,2,0,0,0,5,8,6,0,0,4,7] [] Required := by
  refine priced 6 [(1,p 0x195ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step22618 : Forces 13 101 9 [1,2,0,0,0,5,0,6,8,0,4,7] [] Required := by
  refine priced 33 [(1,p 0x32629231482a49cc4cd2c518828c2),(2,p 0x3262922d482649cc44d2c518828c2),(1,p 0x32629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step50831 : Forces 13 101 10 [1,2,0,0,0,5,0,6,0,8,4,7] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50832 : Forces 13 101 10 [1,2,9,0,0,5,0,6,0,8,4,7] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50833 : Forces 13 101 10 [1,2,0,9,0,5,0,6,0,8,4,7] [] Required := by
  refine priced 10003 [(417,p 0xc98941728e622414834618830c2),(416,p 0xb94941320e61e314824418820c2),(417,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step101319 : Forces 13 101 11 [1,2,0,0,9,5,0,6,0,8,4,7] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101320 : Forces 13 101 11 [1,2,10,0,9,5,0,6,0,8,4,7] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step101321 : Forces 13 101 11 [1,2,0,10,9,5,0,6,0,8,4,7] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step101322 : Forces 13 101 11 [1,2,0,0,9,5,10,6,0,8,4,7] [] Required := by
  refine priced 10006 [(556,p 0x3262502d2714931134618830c2),(833,p 0xa92940b1c318818c2),(278,p 0x12948b1c318818c2)] ?_
  decide +kernel

theorem step101323 : Forces 13 101 11 [1,2,0,0,9,5,0,6,10,8,4,7] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step50834 : Forces 13 101 10 [1,2,0,0,9,5,0,6,0,8,4,7] [] Required := by
  refine splitGap ?_ step101319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101320⟩, step101321⟩, True.intro⟩, True.intro⟩, step101322⟩, True.intro⟩, step101323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50835 : Forces 13 101 10 [1,2,0,0,0,5,9,6,0,8,4,7] [] Required := by
  refine priced 33 [(1,p 0xc96940949c4a4c44f24418820c2),(3,p 0x2e52503cd24418820c2),(3,p 0x2a4a5034b1c318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step50836 : Forces 13 101 10 [1,2,0,0,0,5,0,6,9,8,4,7] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22619 : Forces 13 101 9 [1,2,0,0,0,5,0,6,0,8,4,7] [] Required := by
  refine splitGap ?_ step50831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50832⟩, step50833⟩, step50834⟩, True.intro⟩, step50835⟩, True.intro⟩, step50836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10564 : Forces 13 101 8 [1,2,0,0,0,5,0,6,0,0,4,7] [] Required := by
  refine splitGap ?_ step22613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22614⟩, step22615⟩, step22616⟩, True.intro⟩, step22617⟩, True.intro⟩, step22618⟩, step22619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4244 : Forces 13 101 7 [1,2,0,0,0,5,0,6,0,0,4,0] [] Required := by
  refine splitGap ?_ step10557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10558⟩, step10559⟩, step10560⟩, True.intro⟩, step10561⟩, True.intro⟩, step10562⟩, step10563⟩, True.intro⟩, step10564⟩
  decide +kernel

theorem step4245 : Forces 13 101 7 [1,2,0,0,0,5,0,0,6,0,4,0] [] Required := by
  refine priced 9997 [(222,p 0x32631664c524cae59cc4cf34618830c2),(222,p 0x32631664c524caa49cc4cf34618830c2),(223,p 0x32631664c524aa641cc3cd24418820c2),(444,p 0x32631664c5249a641cc3cd24418820c2),(222,p 0x3263165ca52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step4246 : Forces 13 101 7 [1,2,0,0,0,5,0,0,0,6,4,0] [] Required := by
  refine priced 10001 [(185,p 0x326316318a32ba641cc44d24418820c2),(371,p 0x326316318a32aa241cc44d24418820c2),(555,p 0x326316318a32aa241cc3cd24418820c2),(370,p 0x326316318a2eaa241cc3cd24418820c2),(371,p 0x326316318a2a9a241cc3cd1c318818c2),(185,p 0x18c608420294a)] ?_
  decide +kernel

theorem step10565 : Forces 13 101 8 [1,2,0,0,0,5,0,0,0,0,4,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10566 : Forces 13 101 8 [1,2,7,0,0,5,0,0,0,0,4,6] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

end Pure13L101
