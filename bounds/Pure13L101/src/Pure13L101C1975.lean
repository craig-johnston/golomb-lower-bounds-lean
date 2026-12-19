import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46932 : Forces 13 101 9 [3,1,0,0,7,6,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step46933 : Forces 13 101 9 [3,1,8,0,7,6,0,0,5,0,0,2] [] Required := by
  refine priced 10004 [(185,p 0x659314932a94730939478e41872083102),(371,p 0x659314932a94730939478c41862083102),(185,p 0x65931492a992730839478c41862083102),(1296,p 0x65529492239ce)] ?_
  decide +kernel

theorem step46934 : Forces 13 101 9 [3,1,0,8,7,6,0,0,5,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step96273 : Forces 13 101 10 [3,1,0,0,7,6,8,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step96274 : Forces 13 101 10 [3,1,9,0,7,6,8,0,5,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step96275 : Forces 13 101 10 [3,1,0,9,7,6,8,0,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step96276 : Forces 13 101 10 [3,1,0,0,7,6,8,9,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step96277 : Forces 13 101 10 [3,1,0,0,7,6,8,0,5,9,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step161121 : Forces 13 101 11 [3,1,0,0,7,6,8,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step161122 : Forces 13 101 11 [3,1,10,0,7,6,8,0,5,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342021 : Forces 13 101 13 [3,1,0,10,7,6,8,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342022 : Forces 13 101 13 [3,1,12,10,7,6,8,0,5,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step342023 : Forces 13 101 13 [3,1,0,10,7,6,8,12,5,0,9,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step342024 : Forces 13 101 13 [3,1,0,10,7,6,8,0,5,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step245994 : Forces 13 101 12 [3,1,0,10,7,6,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step342021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342023⟩, True.intro⟩, step342024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161123 : Forces 13 101 11 [3,1,0,10,7,6,8,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step245994
  decide +kernel

theorem step161124 : Forces 13 101 11 [3,1,0,0,7,6,8,10,5,0,9,2] [] Required := by
  refine priced 20 [(1,p 0x326292314814a38f2c518828c2),(1,p 0x326292314814a38d2c518828c2),(1,p 0x48e18c4)] ?_
  decide +kernel

theorem step161125 : Forces 13 101 11 [3,1,0,0,7,6,8,0,5,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step96278 : Forces 13 101 10 [3,1,0,0,7,6,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step161121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161122⟩, step161123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161124⟩, True.intro⟩, step161125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46935 : Forces 13 101 9 [3,1,0,0,7,6,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step96273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96274⟩, step96275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96276⟩, True.intro⟩, step96277⟩, step96278⟩, True.intro⟩
  decide +kernel

theorem step46936 : Forces 13 101 9 [3,1,0,0,7,6,0,8,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step46937 : Forces 13 101 9 [3,1,0,0,7,6,0,0,5,8,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step96279 : Forces 13 101 10 [3,1,0,0,7,6,0,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step96280 : Forces 13 101 10 [3,1,9,0,7,6,0,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step245995 : Forces 13 101 12 [3,1,0,9,7,6,0,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step245996 : Forces 13 101 12 [3,1,11,9,7,6,0,0,5,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step342025 : Forces 13 101 13 [3,1,0,9,7,6,11,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342026 : Forces 13 101 13 [3,1,12,9,7,6,11,0,5,0,8,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step342027 : Forces 13 101 13 [3,1,0,9,7,6,11,12,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step342028 : Forces 13 101 13 [3,1,0,9,7,6,11,0,5,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step245997 : Forces 13 101 12 [3,1,0,9,7,6,11,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step342025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342027⟩, True.intro⟩, step342028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245998 : Forces 13 101 12 [3,1,0,9,7,6,0,11,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step245999 : Forces 13 101 12 [3,1,0,9,7,6,0,0,5,11,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161126 : Forces 13 101 11 [3,1,0,9,7,6,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step245995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245997⟩, step245998⟩, True.intro⟩, step245999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96281 : Forces 13 101 10 [3,1,0,9,7,6,0,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161126
  decide +kernel

theorem step246000 : Forces 13 101 12 [3,1,0,0,7,6,9,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step246001 : Forces 13 101 12 [3,1,11,0,7,6,9,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step342029 : Forces 13 101 13 [3,1,0,11,7,6,9,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342030 : Forces 13 101 13 [3,1,12,11,7,6,9,0,5,0,8,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step342031 : Forces 13 101 13 [3,1,0,11,7,6,9,12,5,0,8,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step342032 : Forces 13 101 13 [3,1,0,11,7,6,9,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step246002 : Forces 13 101 12 [3,1,0,11,7,6,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step342029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342031⟩, True.intro⟩, step342032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342033 : Forces 13 101 13 [3,1,0,0,7,6,9,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342034 : Forces 13 101 13 [3,1,12,0,7,6,9,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342035 : Forces 13 101 13 [3,1,0,12,7,6,9,11,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step342036 : Forces 13 101 13 [3,1,0,0,7,6,9,11,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step246003 : Forces 13 101 12 [3,1,0,0,7,6,9,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step342033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342034⟩, step342035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246004 : Forces 13 101 12 [3,1,0,0,7,6,9,0,5,11,8,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step161127 : Forces 13 101 11 [3,1,0,0,7,6,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step246000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246001⟩, step246002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246003⟩, True.intro⟩, step246004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96282 : Forces 13 101 10 [3,1,0,0,7,6,9,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161127
  decide +kernel

theorem step246005 : Forces 13 101 12 [3,1,0,0,7,6,0,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step246006 : Forces 13 101 12 [3,1,11,0,7,6,0,9,5,0,8,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520a92730939478c41862083102),(715,p 0x16a50739c2108),(1428,p 0xa52839ce)] ?_
  decide +kernel

theorem step246007 : Forces 13 101 12 [3,1,0,11,7,6,0,9,5,0,8,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step246008 : Forces 13 101 12 [3,1,0,0,7,6,11,9,5,0,8,2] [] Required := by
  refine priced 10004 [(435,p 0x64c5246290294714a30f34618828c2),(435,p 0x326292314814a38f2c518828c2),(434,p 0xa94a4891c318818c2)] ?_
  decide +kernel

theorem step342037 : Forces 13 101 13 [3,1,0,0,7,6,0,9,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step342038 : Forces 13 101 13 [3,1,12,0,7,6,0,9,5,11,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step342039 : Forces 13 101 13 [3,1,0,12,7,6,0,9,5,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step342040 : Forces 13 101 13 [3,1,0,0,7,6,12,9,5,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step246009 : Forces 13 101 12 [3,1,0,0,7,6,0,9,5,11,8,2] [] Required := by
  refine splitGap ?_ step342037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342038⟩, step342039⟩, True.intro⟩, True.intro⟩, step342040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161128 : Forces 13 101 11 [3,1,0,0,7,6,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step246005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246006⟩, step246007⟩, True.intro⟩, True.intro⟩, step246008⟩, True.intro⟩, True.intro⟩, step246009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96283 : Forces 13 101 10 [3,1,0,0,7,6,0,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161128
  decide +kernel

theorem step96284 : Forces 13 101 10 [3,1,0,0,7,6,0,0,5,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x5511ce60e728d1c318818c2),(1,p 0x54f1ce60e728d1c318818c2),(1,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46938 : Forces 13 101 9 [3,1,0,0,7,6,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96280⟩, step96281⟩, True.intro⟩, True.intro⟩, step96282⟩, step96283⟩, True.intro⟩, step96284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20478 : Forces 13 101 8 [3,1,0,0,7,6,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step46932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46933⟩, step46934⟩, True.intro⟩, True.intro⟩, step46935⟩, step46936⟩, True.intro⟩, step46937⟩, step46938⟩, True.intro⟩
  decide +kernel

theorem step46939 : Forces 13 101 9 [3,1,0,0,0,6,7,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step46940 : Forces 13 101 9 [3,1,8,0,0,6,7,0,5,0,0,2] [] Required := by
  refine priced 10001 [(256,p 0x659314932520e29062678e41872083102),(513,p 0x65931492a4a0e25061e68841842082102),(257,p 0x6592d49264a0e21061e58841842082102),(512,p 0xcaa529221081a2108),(1283,p 0x3252942108162108)] ?_
  decide +kernel

theorem step46941 : Forces 13 101 9 [3,1,0,8,0,6,7,0,5,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step96285 : Forces 13 101 10 [3,1,0,0,8,6,7,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step96286 : Forces 13 101 10 [3,1,9,0,8,6,7,0,5,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step96287 : Forces 13 101 10 [3,1,0,9,8,6,7,0,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step96288 : Forces 13 101 10 [3,1,0,0,8,6,7,9,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step96289 : Forces 13 101 10 [3,1,0,0,8,6,7,0,5,9,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step161129 : Forces 13 101 11 [3,1,0,0,8,6,7,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step161130 : Forces 13 101 11 [3,1,10,0,8,6,7,0,5,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342041 : Forces 13 101 13 [3,1,0,10,8,6,7,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342042 : Forces 13 101 13 [3,1,12,10,8,6,7,0,5,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step342043 : Forces 13 101 13 [3,1,0,10,8,6,7,12,5,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step342044 : Forces 13 101 13 [3,1,0,10,8,6,7,0,5,12,9,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step246010 : Forces 13 101 12 [3,1,0,10,8,6,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step342041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342043⟩, True.intro⟩, step342044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161131 : Forces 13 101 11 [3,1,0,10,8,6,7,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step246010
  decide +kernel

theorem step161132 : Forces 13 101 11 [3,1,0,0,8,6,7,10,5,0,9,2] [] Required := by
  refine priced 20 [(1,p 0x326292314814a38f2c518828c2),(1,p 0x326292314814a38d2c518828c2),(1,p 0x48e18c4)] ?_
  decide +kernel

theorem step161133 : Forces 13 101 11 [3,1,0,0,8,6,7,0,5,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step96290 : Forces 13 101 10 [3,1,0,0,8,6,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step161129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161130⟩, step161131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161132⟩, True.intro⟩, step161133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46942 : Forces 13 101 9 [3,1,0,0,8,6,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step96285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96286⟩, step96287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96288⟩, True.intro⟩, step96289⟩, step96290⟩, True.intro⟩
  decide +kernel

theorem step46943 : Forces 13 101 9 [3,1,0,0,0,6,7,8,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step46944 : Forces 13 101 9 [3,1,0,0,0,6,7,0,5,8,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step96291 : Forces 13 101 10 [3,1,0,0,0,6,7,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step96292 : Forces 13 101 10 [3,1,9,0,0,6,7,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step246011 : Forces 13 101 12 [3,1,0,9,0,6,7,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step246012 : Forces 13 101 12 [3,1,11,9,0,6,7,0,5,0,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step342045 : Forces 13 101 13 [3,1,0,9,11,6,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342046 : Forces 13 101 13 [3,1,12,9,11,6,7,0,5,0,8,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step342047 : Forces 13 101 13 [3,1,0,9,11,6,7,12,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step342048 : Forces 13 101 13 [3,1,0,9,11,6,7,0,5,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step246013 : Forces 13 101 12 [3,1,0,9,11,6,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step342045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342047⟩, True.intro⟩, step342048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246014 : Forces 13 101 12 [3,1,0,9,0,6,7,11,5,0,8,2] [] Required := by
  refine priced 10002 [(556,p 0x326292294822394824418820c2),(555,p 0x32629229481e394824418820c2),(556,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step246015 : Forces 13 101 12 [3,1,0,9,0,6,7,0,5,11,8,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step161134 : Forces 13 101 11 [3,1,0,9,0,6,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step246011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246012⟩, True.intro⟩, step246013⟩, True.intro⟩, True.intro⟩, step246014⟩, True.intro⟩, step246015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96293 : Forces 13 101 10 [3,1,0,9,0,6,7,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161134
  decide +kernel

theorem step246016 : Forces 13 101 12 [3,1,0,0,9,6,7,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step246017 : Forces 13 101 12 [3,1,11,0,9,6,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step342049 : Forces 13 101 13 [3,1,0,11,9,6,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342050 : Forces 13 101 13 [3,1,12,11,9,6,7,0,5,0,8,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step342051 : Forces 13 101 13 [3,1,0,11,9,6,7,12,5,0,8,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step342052 : Forces 13 101 13 [3,1,0,11,9,6,7,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step246018 : Forces 13 101 12 [3,1,0,11,9,6,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step342049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342051⟩, True.intro⟩, step342052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246019 : Forces 13 101 12 [3,1,0,0,9,6,7,11,5,0,8,2] [] Required := by
  refine priced 9996 [(317,p 0xc98a48c520628e314614a2933c718838c2),(635,p 0x19314914a40d24418820c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step342053 : Forces 13 101 13 [3,1,0,0,9,6,7,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step342054 : Forces 13 101 13 [3,1,12,0,9,6,7,0,5,11,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step342055 : Forces 13 101 13 [3,1,0,12,9,6,7,0,5,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step342056 : Forces 13 101 13 [3,1,0,0,9,6,7,12,5,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step246020 : Forces 13 101 12 [3,1,0,0,9,6,7,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step342053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342054⟩, step342055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161135 : Forces 13 101 11 [3,1,0,0,9,6,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step246016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246017⟩, step246018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246019⟩, True.intro⟩, step246020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96294 : Forces 13 101 10 [3,1,0,0,9,6,7,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161135
  decide +kernel

theorem step96295 : Forces 13 101 10 [3,1,0,0,0,6,7,9,5,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step96296 : Forces 13 101 10 [3,1,0,0,0,6,7,0,5,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46945 : Forces 13 101 9 [3,1,0,0,0,6,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96292⟩, step96293⟩, step96294⟩, True.intro⟩, True.intro⟩, step96295⟩, True.intro⟩, step96296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20479 : Forces 13 101 8 [3,1,0,0,0,6,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step46939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46940⟩, step46941⟩, step46942⟩, True.intro⟩, True.intro⟩, step46943⟩, True.intro⟩, step46944⟩, step46945⟩, True.intro⟩
  decide +kernel

theorem step46946 : Forces 13 101 9 [3,1,0,0,0,6,0,7,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46947 : Forces 13 101 9 [3,1,8,0,0,6,0,7,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step46948 : Forces 13 101 9 [3,1,0,8,0,6,0,7,5,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314918a41524e622394834618828c2),(1,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step46949 : Forces 13 101 9 [3,1,0,0,8,6,0,7,5,0,0,2] [] Required := by
  refine priced 25 [(2,p 0x659314918a41528e612728f34618828c2),(1,p 0x65729490e73891c318818c2)] ?_
  decide +kernel

theorem step46950 : Forces 13 101 9 [3,1,0,0,0,6,8,7,5,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step46951 : Forces 13 101 9 [3,1,0,0,0,6,0,7,5,8,0,2] [] Required := by
  refine priced 10000 [(312,p 0x64c5a862d231682a51cc4cd34618830c2),(313,p 0x64c5a862d231682a49cc44d2c518820c2),(625,p 0x64c5a862d231682641cc3cd24418820c2)] ?_
  decide +kernel

theorem step96297 : Forces 13 101 10 [3,1,0,0,0,6,0,7,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96298 : Forces 13 101 10 [3,1,9,0,0,6,0,7,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step246021 : Forces 13 101 12 [3,1,0,9,0,6,0,7,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246022 : Forces 13 101 12 [3,1,11,9,0,6,0,7,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step246023 : Forces 13 101 12 [3,1,0,9,11,6,0,7,5,0,8,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step246024 : Forces 13 101 12 [3,1,0,9,0,6,11,7,5,0,8,2] [] Required := by
  refine priced 10001 [(472,p 0x64c5246290294726394834618828c2),(754,p 0x32629229481e314824418820c2),(95,p 0x294a1c318818c2)] ?_
  decide +kernel

theorem step246025 : Forces 13 101 12 [3,1,0,9,0,6,0,7,5,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161136 : Forces 13 101 11 [3,1,0,9,0,6,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step246021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246022⟩, True.intro⟩, step246023⟩, True.intro⟩, step246024⟩, True.intro⟩, True.intro⟩, step246025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96299 : Forces 13 101 10 [3,1,0,9,0,6,0,7,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161136
  decide +kernel

theorem step246026 : Forces 13 101 12 [3,1,0,0,9,6,0,7,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step246027 : Forces 13 101 12 [3,1,11,0,9,6,0,7,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step246028 : Forces 13 101 12 [3,1,0,11,9,6,0,7,5,0,8,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step246029 : Forces 13 101 12 [3,1,0,0,9,6,11,7,5,0,8,2] [] Required := by
  refine priced 10004 [(435,p 0x64c5246290294714a30f34618828c2),(435,p 0x326292314814a38f2c518828c2),(434,p 0xa94a4891c318818c2)] ?_
  decide +kernel

theorem step246030 : Forces 13 101 12 [3,1,0,0,9,6,0,7,5,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step161137 : Forces 13 101 11 [3,1,0,0,9,6,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step246026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246027⟩, step246028⟩, True.intro⟩, True.intro⟩, step246029⟩, True.intro⟩, True.intro⟩, step246030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96300 : Forces 13 101 10 [3,1,0,0,9,6,0,7,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161137
  decide +kernel

theorem step96301 : Forces 13 101 10 [3,1,0,0,0,6,9,7,5,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step96302 : Forces 13 101 10 [3,1,0,0,0,6,0,7,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46952 : Forces 13 101 9 [3,1,0,0,0,6,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step96297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96298⟩, step96299⟩, step96300⟩, True.intro⟩, step96301⟩, True.intro⟩, True.intro⟩, step96302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20480 : Forces 13 101 8 [3,1,0,0,0,6,0,7,5,0,0,2] [] Required := by
  refine splitGap ?_ step46946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46947⟩, step46948⟩, step46949⟩, True.intro⟩, step46950⟩, True.intro⟩, True.intro⟩, step46951⟩, step46952⟩, True.intro⟩
  decide +kernel

theorem step20481 : Forces 13 101 8 [3,1,0,0,0,6,0,0,5,7,0,2] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a4aa641cc3cd24418820c2)] ?_
  decide +kernel

end Pure13L101
