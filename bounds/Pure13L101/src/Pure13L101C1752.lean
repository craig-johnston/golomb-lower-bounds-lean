import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44038 : Forces 13 101 9 [2,1,0,6,0,0,0,0,7,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step44039 : Forces 13 101 9 [2,1,8,6,0,0,0,0,7,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44040 : Forces 13 101 9 [2,1,0,6,8,0,0,0,7,0,4,5] [] Required := by
  refine priced 9999 [(833,p 0x3262926534c831439882c518828c2),(278,p 0x32629255344731439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step154260 : Forces 13 101 11 [2,1,0,6,0,8,0,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154261 : Forces 13 101 11 [2,1,10,6,0,8,0,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step235599 : Forces 13 101 12 [2,1,0,6,10,8,0,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step235600 : Forces 13 101 12 [2,1,11,6,10,8,0,0,7,0,4,5] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step331243 : Forces 13 101 13 [2,1,0,6,10,8,11,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331244 : Forces 13 101 13 [2,1,12,6,10,8,11,0,7,0,4,5] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step331245 : Forces 13 101 13 [2,1,0,6,10,8,11,12,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step331246 : Forces 13 101 13 [2,1,0,6,10,8,11,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step235601 : Forces 13 101 12 [2,1,0,6,10,8,11,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331245⟩, True.intro⟩, step331246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235602 : Forces 13 101 12 [2,1,0,6,10,8,0,11,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step235603 : Forces 13 101 12 [2,1,0,6,10,8,0,0,7,11,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step154262 : Forces 13 101 11 [2,1,0,6,10,8,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step235599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235601⟩, step235602⟩, True.intro⟩, step235603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235604 : Forces 13 101 12 [2,1,0,6,0,8,10,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step235605 : Forces 13 101 12 [2,1,11,6,0,8,10,0,7,0,4,5] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step331247 : Forces 13 101 13 [2,1,0,6,11,8,10,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331248 : Forces 13 101 13 [2,1,12,6,11,8,10,0,7,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step331249 : Forces 13 101 13 [2,1,0,6,11,8,10,12,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step331250 : Forces 13 101 13 [2,1,0,6,11,8,10,0,7,12,4,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step235606 : Forces 13 101 12 [2,1,0,6,11,8,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331249⟩, True.intro⟩, step331250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235607 : Forces 13 101 12 [2,1,0,6,0,8,10,11,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step235608 : Forces 13 101 12 [2,1,0,6,0,8,10,0,7,11,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step154263 : Forces 13 101 11 [2,1,0,6,0,8,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step235604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235605⟩, True.intro⟩, step235606⟩, True.intro⟩, True.intro⟩, step235607⟩, True.intro⟩, step235608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235609 : Forces 13 101 12 [2,1,0,6,0,8,0,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235610 : Forces 13 101 12 [2,1,11,6,0,8,0,10,7,0,4,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step235611 : Forces 13 101 12 [2,1,0,6,11,8,0,10,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step331251 : Forces 13 101 13 [2,1,0,6,0,8,11,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331252 : Forces 13 101 13 [2,1,12,6,0,8,11,10,7,0,4,5] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step331253 : Forces 13 101 13 [2,1,0,6,12,8,11,10,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step331254 : Forces 13 101 13 [2,1,0,6,0,8,11,10,7,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step235612 : Forces 13 101 12 [2,1,0,6,0,8,11,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step331251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331252⟩, True.intro⟩, step331253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235613 : Forces 13 101 12 [2,1,0,6,0,8,0,10,7,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154264 : Forces 13 101 11 [2,1,0,6,0,8,0,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step235609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235610⟩, True.intro⟩, step235611⟩, True.intro⟩, step235612⟩, True.intro⟩, True.intro⟩, step235613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154265 : Forces 13 101 11 [2,1,0,6,0,8,0,0,7,10,4,5] [] Required := by
  refine priced 10002 [(1250,p 0x5d320e61e394824418820c2),(417,p 0x4d11ce61a314824418820c2)] ?_
  decide +kernel

theorem step91162 : Forces 13 101 10 [2,1,0,6,0,8,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step154260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154261⟩, True.intro⟩, step154262⟩, True.intro⟩, step154263⟩, step154264⟩, True.intro⟩, step154265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44041 : Forces 13 101 9 [2,1,0,6,0,8,0,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91162
  decide +kernel

theorem step44042 : Forces 13 101 9 [2,1,0,6,0,0,8,0,7,0,4,5] [] Required := by
  refine priced 33 [(1,p 0x32629264a41c9a239482c518828c2),(2,p 0x3262925c941c99e39482c518828c2),(1,p 0x32629254941c89e314824418820c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step44043 : Forces 13 101 9 [2,1,0,6,0,0,0,8,7,0,4,5] [] Required := by
  refine priced 10002 [(641,p 0x3262923148269a239482c518828c2),(128,p 0x32629231482699e31482c518828c2),(257,p 0x3262922d482699e31482c518828c2),(128,p 0x3262922d482699a314824418820c2),(769,p 0x1e318c)] ?_
  decide +kernel

theorem step44044 : Forces 13 101 9 [2,1,0,6,0,0,0,0,7,8,4,5] [] Required := by
  refine priced 3 [(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step19654 : Forces 13 101 8 [2,1,0,6,0,0,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step44038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44039⟩, True.intro⟩, step44040⟩, step44041⟩, step44042⟩, step44043⟩, True.intro⟩, step44044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44045 : Forces 13 101 9 [2,1,0,6,0,0,0,0,0,7,4,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step44046 : Forces 13 101 9 [2,1,8,6,0,0,0,0,0,7,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44047 : Forces 13 101 9 [2,1,0,6,8,0,0,0,0,7,4,5] [] Required := by
  refine priced 9 [(1,p 0x195d344731439882c518828c2),(1,p 0x2689e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step44048 : Forces 13 101 9 [2,1,0,6,0,8,0,0,0,7,4,5] [] Required := by
  refine priced 10002 [(833,p 0x1955120e61e314824418820c2),(834,p 0x174d120e61a314824418820c2),(1666,p 0x1344739c294a),(834,p 0x44739c294a)] ?_
  decide +kernel

theorem step154266 : Forces 13 101 11 [2,1,0,6,0,0,8,0,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step154267 : Forces 13 101 11 [2,1,10,6,0,0,8,0,0,7,4,5] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step154268 : Forces 13 101 11 [2,1,0,6,10,0,8,0,0,7,4,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step154269 : Forces 13 101 11 [2,1,0,6,0,10,8,0,0,7,4,5] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e21061e314824418820c2),(834,p 0xca6420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step331255 : Forces 13 101 13 [2,1,0,6,0,0,8,10,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step331256 : Forces 13 101 13 [2,1,12,6,0,0,8,10,0,7,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step331257 : Forces 13 101 13 [2,1,0,6,12,0,8,10,0,7,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331258 : Forces 13 101 13 [2,1,0,6,0,12,8,10,0,7,4,5] [] Required := by
  refine priced 10002 [(1111,p 0x32525025271e314824418820c2),(556,p 0x1725281a294824418820c2)] ?_
  decide +kernel

theorem step331259 : Forces 13 101 13 [2,1,0,6,0,0,8,10,12,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step235614 : Forces 13 101 12 [2,1,0,6,0,0,8,10,0,7,4,5] [] Required := by
  refine splitGap ?_ step331255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331256⟩, True.intro⟩, step331257⟩, step331258⟩, True.intro⟩, True.intro⟩, step331259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154270 : Forces 13 101 11 [2,1,0,6,0,0,8,10,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step235614
  decide +kernel

theorem step154271 : Forces 13 101 11 [2,1,0,6,0,0,8,0,10,7,4,5] [] Required := by
  refine priced 4 [(1,p 0x4c841c79a294824318818c2),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step91163 : Forces 13 101 10 [2,1,0,6,0,0,8,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step154266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154267⟩, True.intro⟩, step154268⟩, step154269⟩, True.intro⟩, step154270⟩, step154271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44049 : Forces 13 101 9 [2,1,0,6,0,0,8,0,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step91163
  decide +kernel

theorem step44050 : Forces 13 101 9 [2,1,0,6,0,0,0,8,0,7,4,5] [] Required := by
  refine priced 8 [(1,p 0x192d282689e31482c518820c2),(1,p 0x79a294a),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step44051 : Forces 13 101 9 [2,1,0,6,0,0,0,0,8,7,4,5] [] Required := by
  refine priced 9999 [(588,p 0xcaa8a239482c518820c2),(588,p 0xaa289e314824418820c2),(589,p 0x8a279a29481c318818c2)] ?_
  decide +kernel

theorem step19655 : Forces 13 101 8 [2,1,0,6,0,0,0,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step44045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44046⟩, True.intro⟩, step44047⟩, step44048⟩, step44049⟩, step44050⟩, step44051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19656 : Forces 13 101 8 [2,1,0,0,6,0,0,0,0,0,4,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19657 : Forces 13 101 8 [2,1,7,0,6,0,0,0,0,0,4,5] [] Required := by
  refine priced 11 [(1,p 0x6595d344731468a41852082902),(1,p 0x6534d13c63142908),(1,p 0x9a279a318a)] ?_
  decide +kernel

theorem step19658 : Forces 13 101 8 [2,1,0,7,6,0,0,0,0,0,4,5] [] Required := by
  refine priced 10001 [(556,p 0x6596534c831439882c518828c2),(555,p 0x65955344831439882c518828c2),(556,p 0xba689e318c)] ?_
  decide +kernel

theorem step44052 : Forces 13 101 9 [2,1,0,0,6,7,0,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step44053 : Forces 13 101 9 [2,1,8,0,6,7,0,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44054 : Forces 13 101 9 [2,1,0,8,6,7,0,0,0,0,4,5] [] Required := by
  refine priced 10002 [(208,p 0x32cb2992730839439c834618830c2),(625,p 0x32cae992730839439c82c518828c2),(209,p 0x32caa990730839439c82c518828c2),(833,p 0x2e9a239ce)] ?_
  decide +kernel

theorem step154272 : Forces 13 101 11 [2,1,0,0,6,7,8,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step154273 : Forces 13 101 11 [2,1,10,0,6,7,8,0,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step235615 : Forces 13 101 12 [2,1,0,10,6,7,8,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step235616 : Forces 13 101 12 [2,1,11,10,6,7,8,0,0,0,4,5] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step235617 : Forces 13 101 12 [2,1,0,10,6,7,8,11,0,0,4,5] [] Required := by
  refine priced 10005 [(556,p 0x65931281693894984a4a34618830c2),(555,p 0xcaa4a501c318818c2),(556,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331260 : Forces 13 101 13 [2,1,0,10,6,7,8,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331261 : Forces 13 101 13 [2,1,12,10,6,7,8,0,11,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step331262 : Forces 13 101 13 [2,1,0,10,6,7,8,12,11,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step331263 : Forces 13 101 13 [2,1,0,10,6,7,8,0,11,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step235618 : Forces 13 101 12 [2,1,0,10,6,7,8,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step331260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331262⟩, True.intro⟩, step331263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235619 : Forces 13 101 12 [2,1,0,10,6,7,8,0,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154274 : Forces 13 101 11 [2,1,0,10,6,7,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step235615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235617⟩, step235618⟩, step235619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235620 : Forces 13 101 12 [2,1,0,0,6,7,8,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step235621 : Forces 13 101 12 [2,1,11,0,6,7,8,10,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step235622 : Forces 13 101 12 [2,1,0,11,6,7,8,10,0,0,4,5] [] Required := by
  refine priced 10005 [(556,p 0x65931281693894984a4a34618830c2),(555,p 0xcaa4a501c318818c2),(556,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step235623 : Forces 13 101 12 [2,1,0,0,6,7,8,10,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step235624 : Forces 13 101 12 [2,1,0,0,6,7,8,10,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154275 : Forces 13 101 11 [2,1,0,0,6,7,8,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step235620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235621⟩, step235622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235623⟩, step235624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235625 : Forces 13 101 12 [2,1,0,0,6,7,8,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235626 : Forces 13 101 12 [2,1,11,0,6,7,8,0,10,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step331264 : Forces 13 101 13 [2,1,0,11,6,7,8,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331265 : Forces 13 101 13 [2,1,12,11,6,7,8,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step331266 : Forces 13 101 13 [2,1,0,11,6,7,8,12,10,0,4,5] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c5205a8e34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step331267 : Forces 13 101 13 [2,1,0,11,6,7,8,0,10,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step235627 : Forces 13 101 12 [2,1,0,11,6,7,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step331264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331266⟩, True.intro⟩, step331267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235628 : Forces 13 101 12 [2,1,0,0,6,7,8,11,10,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step235629 : Forces 13 101 12 [2,1,0,0,6,7,8,0,10,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154276 : Forces 13 101 11 [2,1,0,0,6,7,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step235625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235626⟩, step235627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235628⟩, True.intro⟩, step235629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154277 : Forces 13 101 11 [2,1,0,0,6,7,8,0,0,10,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step91164 : Forces 13 101 10 [2,1,0,0,6,7,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154273⟩, step154274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154275⟩, step154276⟩, step154277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44055 : Forces 13 101 9 [2,1,0,0,6,7,8,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91164
  decide +kernel

theorem step154278 : Forces 13 101 11 [2,1,0,0,6,7,0,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step154279 : Forces 13 101 11 [2,1,10,0,6,7,0,8,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step154280 : Forces 13 101 11 [2,1,0,10,6,7,0,8,0,0,4,5] [] Required := by
  refine priced 11 [(1,p 0x1964c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step235630 : Forces 13 101 12 [2,1,0,0,6,7,10,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step235631 : Forces 13 101 12 [2,1,11,0,6,7,10,8,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step235632 : Forces 13 101 12 [2,1,0,11,6,7,10,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step331268 : Forces 13 101 13 [2,1,0,0,6,7,10,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331269 : Forces 13 101 13 [2,1,12,0,6,7,10,8,11,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step331270 : Forces 13 101 13 [2,1,0,12,6,7,10,8,11,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331271 : Forces 13 101 13 [2,1,0,0,6,7,10,8,11,12,4,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step235633 : Forces 13 101 12 [2,1,0,0,6,7,10,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step331268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331269⟩, step331270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235634 : Forces 13 101 12 [2,1,0,0,6,7,10,8,0,11,4,5] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step154281 : Forces 13 101 11 [2,1,0,0,6,7,10,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step235630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235631⟩, step235632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235633⟩, step235634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235635 : Forces 13 101 12 [2,1,0,0,6,7,0,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step235636 : Forces 13 101 12 [2,1,11,0,6,7,0,8,10,0,4,5] [] Required := by
  refine priced 9998 [(588,p 0xc98a48c520992730939478c41862083102),(2353,p 0x16a50739c2108),(1765,p 0x39ce)] ?_
  decide +kernel

theorem step235637 : Forces 13 101 12 [2,1,0,11,6,7,0,8,10,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step235638 : Forces 13 101 12 [2,1,0,0,6,7,11,8,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step331272 : Forces 13 101 13 [2,1,0,0,6,7,0,8,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step331273 : Forces 13 101 13 [2,1,12,0,6,7,0,8,10,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331274 : Forces 13 101 13 [2,1,0,12,6,7,0,8,10,11,4,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step331275 : Forces 13 101 13 [2,1,0,0,6,7,12,8,10,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step235639 : Forces 13 101 12 [2,1,0,0,6,7,0,8,10,11,4,5] [] Required := by
  refine splitGap ?_ step331272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331273⟩, step331274⟩, True.intro⟩, True.intro⟩, step331275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154282 : Forces 13 101 11 [2,1,0,0,6,7,0,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step235635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235636⟩, step235637⟩, True.intro⟩, True.intro⟩, step235638⟩, True.intro⟩, True.intro⟩, step235639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235640 : Forces 13 101 12 [2,1,0,0,6,7,0,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step235641 : Forces 13 101 12 [2,1,11,0,6,7,0,8,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step331276 : Forces 13 101 13 [2,1,0,11,6,7,0,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step331277 : Forces 13 101 13 [2,1,12,11,6,7,0,8,0,10,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step331278 : Forces 13 101 13 [2,1,0,11,6,7,12,8,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step443117 : Forces 13 101 16 [2,1,0,11,6,7,0,8,12,10,4,5] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step443118 : Forces 13 101 16 [2,1,15,11,6,7,0,8,12,10,4,5] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step443119 : Forces 13 101 16 [2,1,0,11,6,7,15,8,12,10,4,5] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step428840 : Forces 13 101 15 [2,1,0,11,6,7,0,8,12,10,4,5] [] Required := by
  refine splitGap ?_ step443117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395435 : Forces 13 101 14 [2,1,0,11,6,7,0,8,12,10,4,5] [] Required := by
  refine advance 9 11 ?_ step428840
  decide +kernel

theorem step331279 : Forces 13 101 13 [2,1,0,11,6,7,0,8,12,10,4,5] [] Required := by
  refine advance 4 6 ?_ step395435
  decide +kernel

theorem step235642 : Forces 13 101 12 [2,1,0,11,6,7,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step331276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331278⟩, True.intro⟩, step331279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235643 : Forces 13 101 12 [2,1,0,0,6,7,11,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step235644 : Forces 13 101 12 [2,1,0,0,6,7,0,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step154283 : Forces 13 101 11 [2,1,0,0,6,7,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step235640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235641⟩, step235642⟩, True.intro⟩, True.intro⟩, step235643⟩, True.intro⟩, step235644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91165 : Forces 13 101 10 [2,1,0,0,6,7,0,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step154278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154279⟩, step154280⟩, True.intro⟩, True.intro⟩, step154281⟩, True.intro⟩, step154282⟩, step154283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44056 : Forces 13 101 9 [2,1,0,0,6,7,0,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91165
  decide +kernel

theorem step154284 : Forces 13 101 11 [2,1,0,0,6,7,0,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step154285 : Forces 13 101 11 [2,1,10,0,6,7,0,0,8,0,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step235645 : Forces 13 101 12 [2,1,0,10,6,7,0,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step235646 : Forces 13 101 12 [2,1,11,10,6,7,0,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step331280 : Forces 13 101 13 [2,1,0,10,6,7,11,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331281 : Forces 13 101 13 [2,1,12,10,6,7,11,0,8,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step331282 : Forces 13 101 13 [2,1,0,10,6,7,11,12,8,0,4,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step331283 : Forces 13 101 13 [2,1,0,10,6,7,11,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step235647 : Forces 13 101 12 [2,1,0,10,6,7,11,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331282⟩, True.intro⟩, step331283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235648 : Forces 13 101 12 [2,1,0,10,6,7,0,11,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step235649 : Forces 13 101 12 [2,1,0,10,6,7,0,0,8,11,4,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step154286 : Forces 13 101 11 [2,1,0,10,6,7,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235647⟩, step235648⟩, True.intro⟩, step235649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235650 : Forces 13 101 12 [2,1,0,0,6,7,10,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235651 : Forces 13 101 12 [2,1,11,0,6,7,10,0,8,0,4,5] [] Required := by
  refine priced 16 [(1,p 0xc98a499290712830941478c41862083102),(3,p 0x16a5084202108)] ?_
  decide +kernel

theorem step235652 : Forces 13 101 12 [2,1,0,11,6,7,10,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step331284 : Forces 13 101 13 [2,1,0,0,6,7,10,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331285 : Forces 13 101 13 [2,1,12,0,6,7,10,11,8,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step331286 : Forces 13 101 13 [2,1,0,12,6,7,10,11,8,0,4,5] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step331287 : Forces 13 101 13 [2,1,0,0,6,7,10,11,8,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step235653 : Forces 13 101 12 [2,1,0,0,6,7,10,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step331284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331285⟩, step331286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235654 : Forces 13 101 12 [2,1,0,0,6,7,10,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step154287 : Forces 13 101 11 [2,1,0,0,6,7,10,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235651⟩, step235652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235653⟩, True.intro⟩, step235654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235655 : Forces 13 101 12 [2,1,0,0,6,7,0,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step235656 : Forces 13 101 12 [2,1,11,0,6,7,0,10,8,0,4,5] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520a92730939478c41862083102),(3,p 0x16a50739c2108)] ?_
  decide +kernel

theorem step235657 : Forces 13 101 12 [2,1,0,11,6,7,0,10,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step235658 : Forces 13 101 12 [2,1,0,0,6,7,11,10,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step331288 : Forces 13 101 13 [2,1,0,0,6,7,0,10,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step331289 : Forces 13 101 13 [2,1,12,0,6,7,0,10,8,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331290 : Forces 13 101 13 [2,1,0,12,6,7,0,10,8,11,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step331291 : Forces 13 101 13 [2,1,0,0,6,7,12,10,8,11,4,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step235659 : Forces 13 101 12 [2,1,0,0,6,7,0,10,8,11,4,5] [] Required := by
  refine splitGap ?_ step331288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331289⟩, step331290⟩, True.intro⟩, True.intro⟩, step331291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154288 : Forces 13 101 11 [2,1,0,0,6,7,0,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step235655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235656⟩, step235657⟩, True.intro⟩, True.intro⟩, step235658⟩, True.intro⟩, True.intro⟩, step235659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154289 : Forces 13 101 11 [2,1,0,0,6,7,0,0,8,10,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step91166 : Forces 13 101 10 [2,1,0,0,6,7,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step154284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154285⟩, step154286⟩, True.intro⟩, True.intro⟩, step154287⟩, step154288⟩, True.intro⟩, step154289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44057 : Forces 13 101 9 [2,1,0,0,6,7,0,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91166
  decide +kernel

theorem step154290 : Forces 13 101 11 [2,1,0,0,6,7,0,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step154291 : Forces 13 101 11 [2,1,10,0,6,7,0,0,0,8,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step154292 : Forces 13 101 11 [2,1,0,10,6,7,0,0,0,8,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x9a239ce1c318818c2),(6667,p 0x9a239ce)] ?_
  decide +kernel

theorem step154293 : Forces 13 101 11 [2,1,0,0,6,7,10,0,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235660 : Forces 13 101 12 [2,1,0,0,6,7,0,10,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step235661 : Forces 13 101 12 [2,1,11,0,6,7,0,10,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step235662 : Forces 13 101 12 [2,1,0,11,6,7,0,10,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step235663 : Forces 13 101 12 [2,1,0,0,6,7,11,10,0,8,4,5] [] Required := by
  refine priced 10000 [(1111,p 0xb92940b1c318818c2),(2222,p 0x12948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step235664 : Forces 13 101 12 [2,1,0,0,6,7,0,10,11,8,4,5] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step154294 : Forces 13 101 11 [2,1,0,0,6,7,0,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step235660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235661⟩, step235662⟩, True.intro⟩, True.intro⟩, step235663⟩, True.intro⟩, step235664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154295 : Forces 13 101 11 [2,1,0,0,6,7,0,0,10,8,4,5] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step91167 : Forces 13 101 10 [2,1,0,0,6,7,0,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step154290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154291⟩, step154292⟩, True.intro⟩, True.intro⟩, step154293⟩, step154294⟩, step154295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44058 : Forces 13 101 9 [2,1,0,0,6,7,0,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step91167
  decide +kernel

theorem step19659 : Forces 13 101 8 [2,1,0,0,6,7,0,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step44052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44053⟩, step44054⟩, True.intro⟩, True.intro⟩, step44055⟩, step44056⟩, step44057⟩, step44058⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
