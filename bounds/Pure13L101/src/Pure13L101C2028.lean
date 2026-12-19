import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97088 : Forces 13 101 10 [3,1,0,0,0,0,8,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step97089 : Forces 13 101 10 [3,1,9,0,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58841842082102),(1666,p 0x84206962108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step162738 : Forces 13 101 11 [3,1,0,9,0,0,8,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step162739 : Forces 13 101 11 [3,1,10,9,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e44f18a40a51852882942),(833,p 0x3252924c941c79a2948),(278,p 0x21081a294a)] ?_
  decide +kernel

theorem step249122 : Forces 13 101 12 [3,1,0,9,10,0,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step249123 : Forces 13 101 12 [3,1,11,9,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step249124 : Forces 13 101 12 [3,1,0,9,10,11,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step249125 : Forces 13 101 12 [3,1,0,9,10,0,8,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step346267 : Forces 13 101 13 [3,1,0,9,10,0,8,0,6,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step346268 : Forces 13 101 13 [3,1,12,9,10,0,8,0,6,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step346269 : Forces 13 101 13 [3,1,0,9,10,12,8,0,6,11,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step346270 : Forces 13 101 13 [3,1,0,9,10,0,8,12,6,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step249126 : Forces 13 101 12 [3,1,0,9,10,0,8,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step346267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346268⟩, True.intro⟩, True.intro⟩, step346269⟩, True.intro⟩, step346270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162740 : Forces 13 101 11 [3,1,0,9,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249123⟩, True.intro⟩, True.intro⟩, step249124⟩, True.intro⟩, step249125⟩, True.intro⟩, step249126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249127 : Forces 13 101 12 [3,1,0,9,0,10,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step402569 : Forces 13 101 14 [3,1,11,9,0,10,8,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step431485 : Forces 13 101 15 [3,1,11,9,13,10,8,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431486 : Forces 13 101 15 [3,1,11,9,13,10,8,14,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step431487 : Forces 13 101 15 [3,1,11,9,13,10,8,0,6,14,5,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step402570 : Forces 13 101 14 [3,1,11,9,13,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step431485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431486⟩, True.intro⟩, step431487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402571 : Forces 13 101 14 [3,1,11,9,0,10,8,13,6,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step402572 : Forces 13 101 14 [3,1,11,9,0,10,8,0,6,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step346271 : Forces 13 101 13 [3,1,11,9,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402570⟩, True.intro⟩, True.intro⟩, step402571⟩, True.intro⟩, step402572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249128 : Forces 13 101 12 [3,1,11,9,0,10,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346271
  decide +kernel

theorem step346272 : Forces 13 101 13 [3,1,0,9,11,10,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346273 : Forces 13 101 13 [3,1,12,9,11,10,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step346274 : Forces 13 101 13 [3,1,0,9,11,10,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step346275 : Forces 13 101 13 [3,1,0,9,11,10,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step249129 : Forces 13 101 12 [3,1,0,9,11,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346274⟩, True.intro⟩, step346275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346276 : Forces 13 101 13 [3,1,0,9,0,10,8,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346277 : Forces 13 101 13 [3,1,12,9,0,10,8,11,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step402573 : Forces 13 101 14 [3,1,0,9,12,10,8,11,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402574 : Forces 13 101 14 [3,1,13,9,12,10,8,11,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402575 : Forces 13 101 14 [3,1,0,9,12,10,8,11,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step346278 : Forces 13 101 13 [3,1,0,9,12,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step402573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346279 : Forces 13 101 13 [3,1,0,9,0,10,8,11,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step249130 : Forces 13 101 12 [3,1,0,9,0,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step346276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346277⟩, True.intro⟩, step346278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249131 : Forces 13 101 12 [3,1,0,9,0,10,8,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162741 : Forces 13 101 11 [3,1,0,9,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249128⟩, True.intro⟩, step249129⟩, True.intro⟩, True.intro⟩, step249130⟩, True.intro⟩, step249131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249132 : Forces 13 101 12 [3,1,0,9,0,0,8,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step249133 : Forces 13 101 12 [3,1,11,9,0,0,8,10,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step346280 : Forces 13 101 13 [3,1,0,9,11,0,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346281 : Forces 13 101 13 [3,1,12,9,11,0,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346282 : Forces 13 101 13 [3,1,0,9,11,12,8,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step346283 : Forces 13 101 13 [3,1,0,9,11,0,8,10,6,12,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step249134 : Forces 13 101 12 [3,1,0,9,11,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346281⟩, True.intro⟩, True.intro⟩, step346282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346284 : Forces 13 101 13 [3,1,0,9,0,11,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346285 : Forces 13 101 13 [3,1,12,9,0,11,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step402576 : Forces 13 101 14 [3,1,0,9,12,11,8,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402577 : Forces 13 101 14 [3,1,13,9,12,11,8,10,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step402578 : Forces 13 101 14 [3,1,0,9,12,11,8,10,6,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step346286 : Forces 13 101 13 [3,1,0,9,12,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step402576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346287 : Forces 13 101 13 [3,1,0,9,0,11,8,10,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249135 : Forces 13 101 12 [3,1,0,9,0,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346285⟩, True.intro⟩, step346286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249136 : Forces 13 101 12 [3,1,0,9,0,0,8,10,6,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162742 : Forces 13 101 11 [3,1,0,9,0,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step249132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249133⟩, True.intro⟩, step249134⟩, step249135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249137 : Forces 13 101 12 [3,1,0,9,0,0,8,0,6,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step249138 : Forces 13 101 12 [3,1,11,9,0,0,8,0,6,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step346288 : Forces 13 101 13 [3,1,0,9,11,0,8,0,6,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step346289 : Forces 13 101 13 [3,1,12,9,11,0,8,0,6,10,5,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step346290 : Forces 13 101 13 [3,1,0,9,11,12,8,0,6,10,5,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step346291 : Forces 13 101 13 [3,1,0,9,11,0,8,12,6,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step249139 : Forces 13 101 12 [3,1,0,9,11,0,8,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step346288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346289⟩, True.intro⟩, True.intro⟩, step346290⟩, True.intro⟩, step346291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249140 : Forces 13 101 12 [3,1,0,9,0,11,8,0,6,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step249141 : Forces 13 101 12 [3,1,0,9,0,0,8,11,6,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step162743 : Forces 13 101 11 [3,1,0,9,0,0,8,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step249137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249138⟩, True.intro⟩, step249139⟩, step249140⟩, True.intro⟩, step249141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97090 : Forces 13 101 10 [3,1,0,9,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step162738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162739⟩, True.intro⟩, step162740⟩, step162741⟩, True.intro⟩, step162742⟩, True.intro⟩, step162743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162744 : Forces 13 101 11 [3,1,0,0,9,0,8,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step346292 : Forces 13 101 13 [3,1,10,0,9,0,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step346293 : Forces 13 101 13 [3,1,10,12,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071e398a),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step402579 : Forces 13 101 14 [3,1,10,0,9,12,8,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444196 : Forces 13 101 16 [3,1,10,13,9,12,8,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444197 : Forces 13 101 16 [3,1,10,13,9,12,8,15,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step444198 : Forces 13 101 16 [3,1,10,13,9,12,8,0,6,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step431488 : Forces 13 101 15 [3,1,10,13,9,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step444196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444197⟩, True.intro⟩, step444198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402580 : Forces 13 101 14 [3,1,10,13,9,12,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431488
  decide +kernel

theorem step402581 : Forces 13 101 14 [3,1,10,0,9,12,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step402582 : Forces 13 101 14 [3,1,10,0,9,12,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step346294 : Forces 13 101 13 [3,1,10,0,9,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402581⟩, True.intro⟩, step402582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402583 : Forces 13 101 14 [3,1,10,0,9,0,8,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step444199 : Forces 13 101 16 [3,1,10,13,9,0,8,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step444200 : Forces 13 101 16 [3,1,10,13,9,15,8,12,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step444201 : Forces 13 101 16 [3,1,10,13,9,0,8,12,6,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step431489 : Forces 13 101 15 [3,1,10,13,9,0,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step444199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402584 : Forces 13 101 14 [3,1,10,13,9,0,8,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431489
  decide +kernel

theorem step444202 : Forces 13 101 16 [3,1,10,0,9,13,8,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444203 : Forces 13 101 16 [3,1,10,15,9,13,8,12,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step444204 : Forces 13 101 16 [3,1,10,0,9,13,8,12,6,15,5,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step431490 : Forces 13 101 15 [3,1,10,0,9,13,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step444202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402585 : Forces 13 101 14 [3,1,10,0,9,13,8,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431490
  decide +kernel

theorem step402586 : Forces 13 101 14 [3,1,10,0,9,0,8,12,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step346295 : Forces 13 101 13 [3,1,10,0,9,0,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step402583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402584⟩, True.intro⟩, step402585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346296 : Forces 13 101 13 [3,1,10,0,9,0,8,0,6,12,5,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step249142 : Forces 13 101 12 [3,1,10,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346293⟩, True.intro⟩, step346294⟩, True.intro⟩, step346295⟩, True.intro⟩, step346296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162745 : Forces 13 101 11 [3,1,10,0,9,0,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step249142
  decide +kernel

theorem step249143 : Forces 13 101 12 [3,1,0,10,9,0,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step249144 : Forces 13 101 12 [3,1,11,10,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step249145 : Forces 13 101 12 [3,1,0,10,9,11,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step249146 : Forces 13 101 12 [3,1,0,10,9,0,8,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step346297 : Forces 13 101 13 [3,1,0,10,9,0,8,0,6,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step346298 : Forces 13 101 13 [3,1,12,10,9,0,8,0,6,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step402587 : Forces 13 101 14 [3,1,0,10,9,12,8,0,6,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step402588 : Forces 13 101 14 [3,1,13,10,9,12,8,0,6,11,5,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step402589 : Forces 13 101 14 [3,1,0,10,9,12,8,13,6,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step346299 : Forces 13 101 13 [3,1,0,10,9,12,8,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step402587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346300 : Forces 13 101 13 [3,1,0,10,9,0,8,12,6,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step249147 : Forces 13 101 12 [3,1,0,10,9,0,8,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step346297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346298⟩, True.intro⟩, True.intro⟩, step346299⟩, True.intro⟩, step346300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162746 : Forces 13 101 11 [3,1,0,10,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249144⟩, True.intro⟩, True.intro⟩, step249145⟩, True.intro⟩, step249146⟩, True.intro⟩, step249147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249148 : Forces 13 101 12 [3,1,0,0,9,10,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step402590 : Forces 13 101 14 [3,1,11,0,9,10,8,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431491 : Forces 13 101 15 [3,1,11,13,9,10,8,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431492 : Forces 13 101 15 [3,1,11,13,9,10,8,14,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step431493 : Forces 13 101 15 [3,1,11,13,9,10,8,0,6,14,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step402591 : Forces 13 101 14 [3,1,11,13,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step431491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431492⟩, True.intro⟩, step431493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402592 : Forces 13 101 14 [3,1,11,0,9,10,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step402593 : Forces 13 101 14 [3,1,11,0,9,10,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step346301 : Forces 13 101 13 [3,1,11,0,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402592⟩, True.intro⟩, step402593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249149 : Forces 13 101 12 [3,1,11,0,9,10,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346301
  decide +kernel

theorem step346302 : Forces 13 101 13 [3,1,0,11,9,10,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346303 : Forces 13 101 13 [3,1,12,11,9,10,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step346304 : Forces 13 101 13 [3,1,0,11,9,10,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step346305 : Forces 13 101 13 [3,1,0,11,9,10,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step249150 : Forces 13 101 12 [3,1,0,11,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346304⟩, True.intro⟩, step346305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249151 : Forces 13 101 12 [3,1,0,0,9,10,8,11,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step249152 : Forces 13 101 12 [3,1,0,0,9,10,8,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162747 : Forces 13 101 11 [3,1,0,0,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249149⟩, step249150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249151⟩, True.intro⟩, step249152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249153 : Forces 13 101 12 [3,1,0,0,9,0,8,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step402594 : Forces 13 101 14 [3,1,11,0,9,0,8,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402595 : Forces 13 101 14 [3,1,11,13,9,0,8,10,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step431494 : Forces 13 101 15 [3,1,11,0,9,13,8,10,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450493 : Forces 13 101 18 [3,1,11,14,9,13,8,10,6,0,5,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450494 : Forces 13 101 18 [3,1,11,14,9,13,8,10,6,17,5,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step449113 : Forces 13 101 17 [3,1,11,14,9,13,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step450493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444205 : Forces 13 101 16 [3,1,11,14,9,13,8,10,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step449113
  decide +kernel

theorem step431495 : Forces 13 101 15 [3,1,11,14,9,13,8,10,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step444205
  decide +kernel

theorem step431496 : Forces 13 101 15 [3,1,11,0,9,13,8,10,6,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step402596 : Forces 13 101 14 [3,1,11,0,9,13,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step431494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402597 : Forces 13 101 14 [3,1,11,0,9,0,8,10,6,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step346306 : Forces 13 101 13 [3,1,11,0,9,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step402594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402595⟩, True.intro⟩, step402596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249154 : Forces 13 101 12 [3,1,11,0,9,0,8,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346306
  decide +kernel

theorem step346307 : Forces 13 101 13 [3,1,0,11,9,0,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346308 : Forces 13 101 13 [3,1,12,11,9,0,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346309 : Forces 13 101 13 [3,1,0,11,9,12,8,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step346310 : Forces 13 101 13 [3,1,0,11,9,0,8,10,6,12,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step249155 : Forces 13 101 12 [3,1,0,11,9,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346308⟩, True.intro⟩, True.intro⟩, step346309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346311 : Forces 13 101 13 [3,1,0,0,9,11,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step346312 : Forces 13 101 13 [3,1,12,0,9,11,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step402598 : Forces 13 101 14 [3,1,0,12,9,11,8,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402599 : Forces 13 101 14 [3,1,13,12,9,11,8,10,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step402600 : Forces 13 101 14 [3,1,0,12,9,11,8,10,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step346313 : Forces 13 101 13 [3,1,0,12,9,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step402598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346314 : Forces 13 101 13 [3,1,0,0,9,11,8,10,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249156 : Forces 13 101 12 [3,1,0,0,9,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346312⟩, step346313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249157 : Forces 13 101 12 [3,1,0,0,9,0,8,10,6,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162748 : Forces 13 101 11 [3,1,0,0,9,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step249153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249154⟩, step249155⟩, True.intro⟩, step249156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162749 : Forces 13 101 11 [3,1,0,0,9,0,8,0,6,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step97091 : Forces 13 101 10 [3,1,0,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step162744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162745⟩, step162746⟩, True.intro⟩, step162747⟩, True.intro⟩, step162748⟩, True.intro⟩, step162749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162750 : Forces 13 101 11 [3,1,0,0,0,9,8,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step346315 : Forces 13 101 13 [3,1,10,0,0,9,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step402601 : Forces 13 101 14 [3,1,10,12,0,9,8,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step402602 : Forces 13 101 14 [3,1,10,12,13,9,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step402603 : Forces 13 101 14 [3,1,10,12,0,9,8,13,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1931491a2948),(5000,p 0x294a)] ?_
  decide +kernel

theorem step402604 : Forces 13 101 14 [3,1,10,12,0,9,8,0,6,13,5,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step346316 : Forces 13 101 13 [3,1,10,12,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402602⟩, True.intro⟩, True.intro⟩, step402603⟩, True.intro⟩, step402604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402605 : Forces 13 101 14 [3,1,10,0,12,9,8,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444206 : Forces 13 101 16 [3,1,10,13,12,9,8,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444207 : Forces 13 101 16 [3,1,10,13,12,9,8,15,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step444208 : Forces 13 101 16 [3,1,10,13,12,9,8,0,6,15,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step431497 : Forces 13 101 15 [3,1,10,13,12,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step444206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444207⟩, True.intro⟩, step444208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402606 : Forces 13 101 14 [3,1,10,13,12,9,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431497
  decide +kernel

theorem step402607 : Forces 13 101 14 [3,1,10,0,12,9,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step402608 : Forces 13 101 14 [3,1,10,0,12,9,8,0,6,13,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x4c841c58841842082102),(2857,p 0x94202108)] ?_
  decide +kernel

theorem step346317 : Forces 13 101 13 [3,1,10,0,12,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402607⟩, True.intro⟩, step402608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402609 : Forces 13 101 14 [3,1,10,0,0,9,8,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step402610 : Forces 13 101 14 [3,1,10,13,0,9,8,12,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e2948),(4285,p 0x294a)] ?_
  decide +kernel

theorem step444209 : Forces 13 101 16 [3,1,10,0,13,9,8,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444210 : Forces 13 101 16 [3,1,10,15,13,9,8,12,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step444211 : Forces 13 101 16 [3,1,10,0,13,9,8,12,6,15,5,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step431498 : Forces 13 101 15 [3,1,10,0,13,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step444209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402611 : Forces 13 101 14 [3,1,10,0,13,9,8,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431498
  decide +kernel

theorem step402612 : Forces 13 101 14 [3,1,10,0,0,9,8,12,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step346318 : Forces 13 101 13 [3,1,10,0,0,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step402609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402610⟩, step402611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346319 : Forces 13 101 13 [3,1,10,0,0,9,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step249158 : Forces 13 101 12 [3,1,10,0,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346316⟩, step346317⟩, True.intro⟩, True.intro⟩, step346318⟩, True.intro⟩, step346319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162751 : Forces 13 101 11 [3,1,10,0,0,9,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step249158
  decide +kernel

theorem step249159 : Forces 13 101 12 [3,1,0,10,0,9,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step402613 : Forces 13 101 14 [3,1,11,10,0,9,8,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step402614 : Forces 13 101 14 [3,1,11,10,13,9,8,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step402615 : Forces 13 101 14 [3,1,11,10,0,9,8,13,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step402616 : Forces 13 101 14 [3,1,11,10,0,9,8,0,6,13,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x1321071a2948),(5000,p 0x8420294a)] ?_
  decide +kernel

theorem step346320 : Forces 13 101 13 [3,1,11,10,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402614⟩, True.intro⟩, True.intro⟩, step402615⟩, True.intro⟩, step402616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249160 : Forces 13 101 12 [3,1,11,10,0,9,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346320
  decide +kernel

theorem step346321 : Forces 13 101 13 [3,1,0,10,11,9,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step431499 : Forces 13 101 15 [3,1,12,10,11,9,8,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431500 : Forces 13 101 15 [3,1,12,10,11,9,8,14,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step431501 : Forces 13 101 15 [3,1,12,10,11,9,8,0,6,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step402617 : Forces 13 101 14 [3,1,12,10,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step431499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431500⟩, True.intro⟩, step431501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346322 : Forces 13 101 13 [3,1,12,10,11,9,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402617
  decide +kernel

theorem step346323 : Forces 13 101 13 [3,1,0,10,11,9,8,12,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step346324 : Forces 13 101 13 [3,1,0,10,11,9,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step249161 : Forces 13 101 12 [3,1,0,10,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346323⟩, True.intro⟩, step346324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249162 : Forces 13 101 12 [3,1,0,10,0,9,8,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step249163 : Forces 13 101 12 [3,1,0,10,0,9,8,0,6,11,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step162752 : Forces 13 101 11 [3,1,0,10,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249160⟩, True.intro⟩, step249161⟩, True.intro⟩, True.intro⟩, step249162⟩, True.intro⟩, step249163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249164 : Forces 13 101 12 [3,1,0,0,10,9,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step402618 : Forces 13 101 14 [3,1,11,0,10,9,8,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431502 : Forces 13 101 15 [3,1,11,13,10,9,8,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431503 : Forces 13 101 15 [3,1,11,13,10,9,8,14,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step431504 : Forces 13 101 15 [3,1,11,13,10,9,8,0,6,14,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step402619 : Forces 13 101 14 [3,1,11,13,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step431502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431503⟩, True.intro⟩, step431504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402620 : Forces 13 101 14 [3,1,11,0,10,9,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step402621 : Forces 13 101 14 [3,1,11,0,10,9,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step346325 : Forces 13 101 13 [3,1,11,0,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402620⟩, True.intro⟩, step402621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249165 : Forces 13 101 12 [3,1,11,0,10,9,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346325
  decide +kernel

theorem step346326 : Forces 13 101 13 [3,1,0,11,10,9,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346327 : Forces 13 101 13 [3,1,12,11,10,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step402622 : Forces 13 101 14 [3,1,0,11,10,9,8,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402623 : Forces 13 101 14 [3,1,13,11,10,9,8,12,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step402624 : Forces 13 101 14 [3,1,0,11,10,9,8,12,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step346328 : Forces 13 101 13 [3,1,0,11,10,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step402622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346329 : Forces 13 101 13 [3,1,0,11,10,9,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step249166 : Forces 13 101 12 [3,1,0,11,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346328⟩, True.intro⟩, step346329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249167 : Forces 13 101 12 [3,1,0,0,10,9,8,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step249168 : Forces 13 101 12 [3,1,0,0,10,9,8,0,6,11,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step162753 : Forces 13 101 11 [3,1,0,0,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249165⟩, step249166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249167⟩, True.intro⟩, step249168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249169 : Forces 13 101 12 [3,1,0,0,0,9,8,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step249170 : Forces 13 101 12 [3,1,11,0,0,9,8,10,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step346330 : Forces 13 101 13 [3,1,0,11,0,9,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346331 : Forces 13 101 13 [3,1,12,11,0,9,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step402625 : Forces 13 101 14 [3,1,0,11,12,9,8,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402626 : Forces 13 101 14 [3,1,13,11,12,9,8,10,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step402627 : Forces 13 101 14 [3,1,0,11,12,9,8,10,6,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step346332 : Forces 13 101 13 [3,1,0,11,12,9,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step402625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346333 : Forces 13 101 13 [3,1,0,11,0,9,8,10,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step249171 : Forces 13 101 12 [3,1,0,11,0,9,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346331⟩, True.intro⟩, step346332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346334 : Forces 13 101 13 [3,1,0,0,11,9,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step346335 : Forces 13 101 13 [3,1,12,0,11,9,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step402628 : Forces 13 101 14 [3,1,0,12,11,9,8,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402629 : Forces 13 101 14 [3,1,13,12,11,9,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step402630 : Forces 13 101 14 [3,1,0,12,11,9,8,10,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step346336 : Forces 13 101 13 [3,1,0,12,11,9,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step402628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346337 : Forces 13 101 13 [3,1,0,0,11,9,8,10,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step249172 : Forces 13 101 12 [3,1,0,0,11,9,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346335⟩, step346336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249173 : Forces 13 101 12 [3,1,0,0,0,9,8,10,6,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162754 : Forces 13 101 11 [3,1,0,0,0,9,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step249169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249170⟩, step249171⟩, step249172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162755 : Forces 13 101 11 [3,1,0,0,0,9,8,0,6,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step97092 : Forces 13 101 10 [3,1,0,0,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step162750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162751⟩, step162752⟩, step162753⟩, True.intro⟩, True.intro⟩, step162754⟩, True.intro⟩, step162755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162756 : Forces 13 101 11 [3,1,0,0,0,0,8,9,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step162757 : Forces 13 101 11 [3,1,10,0,0,0,8,9,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step249174 : Forces 13 101 12 [3,1,0,10,0,0,8,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step249175 : Forces 13 101 12 [3,1,11,10,0,0,8,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step346338 : Forces 13 101 13 [3,1,0,10,11,0,8,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346339 : Forces 13 101 13 [3,1,12,10,11,0,8,9,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step346340 : Forces 13 101 13 [3,1,0,10,11,12,8,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step346341 : Forces 13 101 13 [3,1,0,10,11,0,8,9,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step249176 : Forces 13 101 12 [3,1,0,10,11,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346339⟩, True.intro⟩, True.intro⟩, step346340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346342 : Forces 13 101 13 [3,1,0,10,0,11,8,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346343 : Forces 13 101 13 [3,1,12,10,0,11,8,9,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step346344 : Forces 13 101 13 [3,1,0,10,12,11,8,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step346345 : Forces 13 101 13 [3,1,0,10,0,11,8,9,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249177 : Forces 13 101 12 [3,1,0,10,0,11,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346343⟩, True.intro⟩, step346344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249178 : Forces 13 101 12 [3,1,0,10,0,0,8,9,6,11,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step162758 : Forces 13 101 11 [3,1,0,10,0,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step249174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249175⟩, True.intro⟩, step249176⟩, step249177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249179 : Forces 13 101 12 [3,1,0,0,10,0,8,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step249180 : Forces 13 101 12 [3,1,11,0,10,0,8,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step346346 : Forces 13 101 13 [3,1,0,11,10,0,8,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346347 : Forces 13 101 13 [3,1,12,11,10,0,8,9,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step402631 : Forces 13 101 14 [3,1,0,11,10,12,8,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402632 : Forces 13 101 14 [3,1,13,11,10,12,8,9,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step402633 : Forces 13 101 14 [3,1,0,11,10,12,8,9,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step346348 : Forces 13 101 13 [3,1,0,11,10,12,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step402631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346349 : Forces 13 101 13 [3,1,0,11,10,0,8,9,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step249181 : Forces 13 101 12 [3,1,0,11,10,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346347⟩, True.intro⟩, True.intro⟩, step346348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346350 : Forces 13 101 13 [3,1,0,0,10,11,8,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431505 : Forces 13 101 15 [3,1,12,0,10,11,8,9,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450878 : Forces 13 101 19 [3,1,12,14,10,11,8,9,6,0,5,2] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450879 : Forces 13 101 19 [3,1,12,14,10,11,8,9,6,18,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step450495 : Forces 13 101 18 [3,1,12,14,10,11,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step450878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449114 : Forces 13 101 17 [3,1,12,14,10,11,8,9,6,0,5,2] [] Required := by
  refine advance 6 8 ?_ step450495
  decide +kernel

theorem step444212 : Forces 13 101 16 [3,1,12,14,10,11,8,9,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step449114
  decide +kernel

theorem step431506 : Forces 13 101 15 [3,1,12,14,10,11,8,9,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step444212
  decide +kernel

theorem step431507 : Forces 13 101 15 [3,1,12,0,10,11,8,9,6,14,5,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step402634 : Forces 13 101 14 [3,1,12,0,10,11,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step431505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346351 : Forces 13 101 13 [3,1,12,0,10,11,8,9,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402634
  decide +kernel

theorem step402635 : Forces 13 101 14 [3,1,0,12,10,11,8,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402636 : Forces 13 101 14 [3,1,13,12,10,11,8,9,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step402637 : Forces 13 101 14 [3,1,0,12,10,11,8,9,6,13,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step346352 : Forces 13 101 13 [3,1,0,12,10,11,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step402635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346353 : Forces 13 101 13 [3,1,0,0,10,11,8,9,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249182 : Forces 13 101 12 [3,1,0,0,10,11,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346351⟩, step346352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249183 : Forces 13 101 12 [3,1,0,0,10,0,8,9,6,11,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step162759 : Forces 13 101 11 [3,1,0,0,10,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step249179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249180⟩, step249181⟩, True.intro⟩, step249182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249184 : Forces 13 101 12 [3,1,0,0,0,10,8,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step249185 : Forces 13 101 12 [3,1,11,0,0,10,8,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step346354 : Forces 13 101 13 [3,1,0,11,0,10,8,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346355 : Forces 13 101 13 [3,1,12,11,0,10,8,9,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step346356 : Forces 13 101 13 [3,1,0,11,12,10,8,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step346357 : Forces 13 101 13 [3,1,0,11,0,10,8,9,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step249186 : Forces 13 101 12 [3,1,0,11,0,10,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346355⟩, True.intro⟩, step346356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346358 : Forces 13 101 13 [3,1,0,0,11,10,8,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431508 : Forces 13 101 15 [3,1,12,0,11,10,8,9,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431509 : Forces 13 101 15 [3,1,12,14,11,10,8,9,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step431510 : Forces 13 101 15 [3,1,12,0,11,10,8,9,6,14,5,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step402638 : Forces 13 101 14 [3,1,12,0,11,10,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step431508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346359 : Forces 13 101 13 [3,1,12,0,11,10,8,9,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402638
  decide +kernel

theorem step346360 : Forces 13 101 13 [3,1,0,12,11,10,8,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step346361 : Forces 13 101 13 [3,1,0,0,11,10,8,9,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step249187 : Forces 13 101 12 [3,1,0,0,11,10,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346359⟩, step346360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249188 : Forces 13 101 12 [3,1,0,0,0,10,8,9,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162760 : Forces 13 101 11 [3,1,0,0,0,10,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step249184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249185⟩, step249186⟩, step249187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162761 : Forces 13 101 11 [3,1,0,0,0,0,8,9,6,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step97093 : Forces 13 101 10 [3,1,0,0,0,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step162756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162757⟩, step162758⟩, step162759⟩, step162760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97094 : Forces 13 101 10 [3,1,0,0,0,0,8,0,6,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step47236 : Forces 13 101 9 [3,1,0,0,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step97088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97089⟩, step97090⟩, step97091⟩, step97092⟩, True.intro⟩, step97093⟩, True.intro⟩, step97094⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
