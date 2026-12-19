import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step110349 : Forces 13 101 11 [1,4,0,8,0,2,0,0,7,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177300 : Forces 13 101 12 [1,4,10,8,0,2,0,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step177301 : Forces 13 101 12 [1,4,10,8,11,2,0,0,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step265228 : Forces 13 101 13 [1,4,10,8,0,2,11,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step265229 : Forces 13 101 13 [1,4,10,8,12,2,11,0,7,0,6,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step265230 : Forces 13 101 13 [1,4,10,8,0,2,11,12,7,0,6,3] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step265231 : Forces 13 101 13 [1,4,10,8,0,2,11,0,7,12,6,3] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step177302 : Forces 13 101 12 [1,4,10,8,0,2,11,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step265228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265229⟩, True.intro⟩, True.intro⟩, step265230⟩, True.intro⟩, step265231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177303 : Forces 13 101 12 [1,4,10,8,0,2,0,11,7,0,6,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step177304 : Forces 13 101 12 [1,4,10,8,0,2,0,0,7,11,6,3] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step110350 : Forces 13 101 11 [1,4,10,8,0,2,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step177300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177301⟩, True.intro⟩, step177302⟩, step177303⟩, True.intro⟩, step177304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177305 : Forces 13 101 12 [1,4,0,8,10,2,0,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step177306 : Forces 13 101 12 [1,4,11,8,10,2,0,0,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step406901 : Forces 13 101 15 [1,4,0,8,10,2,11,0,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406902 : Forces 13 101 15 [1,4,14,8,10,2,11,0,7,0,6,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step406903 : Forces 13 101 15 [1,4,0,8,10,2,11,14,7,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40a51c528c3c618830c2)] ?_
  decide +kernel

theorem step406904 : Forces 13 101 15 [1,4,0,8,10,2,11,0,7,14,6,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step355114 : Forces 13 101 14 [1,4,0,8,10,2,11,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step406901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406903⟩, True.intro⟩, step406904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265232 : Forces 13 101 13 [1,4,0,8,10,2,11,0,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step355114
  decide +kernel

theorem step177307 : Forces 13 101 12 [1,4,0,8,10,2,11,0,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step265232
  decide +kernel

theorem step177308 : Forces 13 101 12 [1,4,0,8,10,2,0,11,7,0,6,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step177309 : Forces 13 101 12 [1,4,0,8,10,2,0,0,7,11,6,3] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step110351 : Forces 13 101 11 [1,4,0,8,10,2,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step177305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177307⟩, step177308⟩, True.intro⟩, step177309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177310 : Forces 13 101 12 [1,4,0,8,0,2,10,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step355115 : Forces 13 101 14 [1,4,11,8,0,2,10,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step355116 : Forces 13 101 14 [1,4,11,8,13,2,10,0,7,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step355117 : Forces 13 101 14 [1,4,11,8,0,2,10,13,7,0,6,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step355118 : Forces 13 101 14 [1,4,11,8,0,2,10,0,7,13,6,3] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step265233 : Forces 13 101 13 [1,4,11,8,0,2,10,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step355115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355116⟩, True.intro⟩, True.intro⟩, step355117⟩, True.intro⟩, step355118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177311 : Forces 13 101 12 [1,4,11,8,0,2,10,0,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step265233
  decide +kernel

theorem step406905 : Forces 13 101 15 [1,4,0,8,11,2,10,0,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406906 : Forces 13 101 15 [1,4,14,8,11,2,10,0,7,0,6,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step406907 : Forces 13 101 15 [1,4,0,8,11,2,10,14,7,0,6,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step406908 : Forces 13 101 15 [1,4,0,8,11,2,10,0,7,14,6,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step355119 : Forces 13 101 14 [1,4,0,8,11,2,10,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step406905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406907⟩, True.intro⟩, step406908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265234 : Forces 13 101 13 [1,4,0,8,11,2,10,0,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step355119
  decide +kernel

theorem step177312 : Forces 13 101 12 [1,4,0,8,11,2,10,0,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step265234
  decide +kernel

theorem step355120 : Forces 13 101 14 [1,4,0,8,0,2,10,11,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355121 : Forces 13 101 14 [1,4,13,8,0,2,10,11,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step355122 : Forces 13 101 14 [1,4,0,8,13,2,10,11,7,0,6,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step355123 : Forces 13 101 14 [1,4,0,8,0,2,10,11,7,13,6,3] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step265235 : Forces 13 101 13 [1,4,0,8,0,2,10,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step355120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355121⟩, True.intro⟩, step355122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177313 : Forces 13 101 12 [1,4,0,8,0,2,10,11,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step265235
  decide +kernel

theorem step355124 : Forces 13 101 14 [1,4,0,8,0,2,10,0,7,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355125 : Forces 13 101 14 [1,4,13,8,0,2,10,0,7,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step406909 : Forces 13 101 15 [1,4,0,8,13,2,10,0,7,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step406910 : Forces 13 101 15 [1,4,14,8,13,2,10,0,7,11,6,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step406911 : Forces 13 101 15 [1,4,0,8,13,2,10,14,7,11,6,3] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step355126 : Forces 13 101 14 [1,4,0,8,13,2,10,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step406909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355127 : Forces 13 101 14 [1,4,0,8,0,2,10,13,7,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265236 : Forces 13 101 13 [1,4,0,8,0,2,10,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step355124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355125⟩, True.intro⟩, step355126⟩, True.intro⟩, True.intro⟩, step355127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177314 : Forces 13 101 12 [1,4,0,8,0,2,10,0,7,11,6,3] [] Required := by
  refine advance 5 7 ?_ step265236
  decide +kernel

theorem step110352 : Forces 13 101 11 [1,4,0,8,0,2,10,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step177310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177311⟩, True.intro⟩, step177312⟩, True.intro⟩, True.intro⟩, step177313⟩, True.intro⟩, step177314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177315 : Forces 13 101 12 [1,4,0,8,0,2,0,10,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265237 : Forces 13 101 13 [1,4,11,8,0,2,0,10,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265238 : Forces 13 101 13 [1,4,11,8,12,2,0,10,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step265239 : Forces 13 101 13 [1,4,11,8,0,2,12,10,7,0,6,3] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step265240 : Forces 13 101 13 [1,4,11,8,0,2,0,10,7,12,6,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step177316 : Forces 13 101 12 [1,4,11,8,0,2,0,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step265237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265238⟩, True.intro⟩, step265239⟩, True.intro⟩, True.intro⟩, step265240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265241 : Forces 13 101 13 [1,4,0,8,11,2,0,10,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step265242 : Forces 13 101 13 [1,4,12,8,11,2,0,10,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step265243 : Forces 13 101 13 [1,4,0,8,11,2,12,10,7,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40b51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step265244 : Forces 13 101 13 [1,4,0,8,11,2,0,10,7,12,6,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step177317 : Forces 13 101 12 [1,4,0,8,11,2,0,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step265241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265243⟩, True.intro⟩, True.intro⟩, step265244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265245 : Forces 13 101 13 [1,4,0,8,0,2,11,10,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step265246 : Forces 13 101 13 [1,4,12,8,0,2,11,10,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step265247 : Forces 13 101 13 [1,4,0,8,12,2,11,10,7,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40b51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step265248 : Forces 13 101 13 [1,4,0,8,0,2,11,10,7,12,6,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step177318 : Forces 13 101 12 [1,4,0,8,0,2,11,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step265245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265246⟩, True.intro⟩, step265247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177319 : Forces 13 101 12 [1,4,0,8,0,2,0,10,7,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step110353 : Forces 13 101 11 [1,4,0,8,0,2,0,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step177315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177316⟩, True.intro⟩, step177317⟩, True.intro⟩, step177318⟩, True.intro⟩, True.intro⟩, step177319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177320 : Forces 13 101 12 [1,4,0,8,0,2,0,0,7,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177321 : Forces 13 101 12 [1,4,11,8,0,2,0,0,7,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step177322 : Forces 13 101 12 [1,4,0,8,11,2,0,0,7,10,6,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step265249 : Forces 13 101 13 [1,4,0,8,0,2,11,0,7,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step265250 : Forces 13 101 13 [1,4,12,8,0,2,11,0,7,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step433393 : Forces 13 101 16 [1,4,0,8,12,2,11,0,7,10,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step433394 : Forces 13 101 16 [1,4,15,8,12,2,11,0,7,10,6,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step433395 : Forces 13 101 16 [1,4,0,8,12,2,11,15,7,10,6,3] [] Required := by
  refine collision 6 8 8 12 26 ?_
  decide +kernel

theorem step406912 : Forces 13 101 15 [1,4,0,8,12,2,11,0,7,10,6,3] [] Required := by
  refine splitGap ?_ step433393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355128 : Forces 13 101 14 [1,4,0,8,12,2,11,0,7,10,6,3] [] Required := by
  refine advance 4 6 ?_ step406912
  decide +kernel

theorem step265251 : Forces 13 101 13 [1,4,0,8,12,2,11,0,7,10,6,3] [] Required := by
  refine advance 5 7 ?_ step355128
  decide +kernel

theorem step265252 : Forces 13 101 13 [1,4,0,8,0,2,11,12,7,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step177323 : Forces 13 101 12 [1,4,0,8,0,2,11,0,7,10,6,3] [] Required := by
  refine splitGap ?_ step265249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265250⟩, True.intro⟩, step265251⟩, True.intro⟩, True.intro⟩, step265252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265253 : Forces 13 101 13 [1,4,0,8,0,2,0,11,7,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265254 : Forces 13 101 13 [1,4,12,8,0,2,0,11,7,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step355129 : Forces 13 101 14 [1,4,0,8,12,2,0,11,7,10,6,3] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step355130 : Forces 13 101 14 [1,4,13,8,12,2,0,11,7,10,6,3] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step355131 : Forces 13 101 14 [1,4,0,8,12,2,13,11,7,10,6,3] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step265255 : Forces 13 101 13 [1,4,0,8,12,2,0,11,7,10,6,3] [] Required := by
  refine splitGap ?_ step355129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265256 : Forces 13 101 13 [1,4,0,8,0,2,12,11,7,10,6,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step177324 : Forces 13 101 12 [1,4,0,8,0,2,0,11,7,10,6,3] [] Required := by
  refine splitGap ?_ step265253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265254⟩, True.intro⟩, step265255⟩, True.intro⟩, step265256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110354 : Forces 13 101 11 [1,4,0,8,0,2,0,0,7,10,6,3] [] Required := by
  refine splitGap ?_ step177320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177321⟩, True.intro⟩, step177322⟩, True.intro⟩, step177323⟩, step177324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58062 : Forces 13 101 10 [1,4,0,8,0,2,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step110349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110350⟩, True.intro⟩, step110351⟩, True.intro⟩, step110352⟩, step110353⟩, True.intro⟩, step110354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26626 : Forces 13 101 9 [1,4,0,8,0,2,0,0,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58062
  decide +kernel

theorem step177325 : Forces 13 101 12 [1,4,0,0,8,2,0,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step265257 : Forces 13 101 13 [1,4,11,0,8,2,0,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step265258 : Forces 13 101 13 [1,4,11,12,8,2,0,0,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step265259 : Forces 13 101 13 [1,4,11,0,8,2,12,0,7,0,6,3] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step355132 : Forces 13 101 14 [1,4,11,0,8,2,0,12,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355133 : Forces 13 101 14 [1,4,11,13,8,2,0,12,7,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step355134 : Forces 13 101 14 [1,4,11,0,8,2,13,12,7,0,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step355135 : Forces 13 101 14 [1,4,11,0,8,2,0,12,7,13,6,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step265260 : Forces 13 101 13 [1,4,11,0,8,2,0,12,7,0,6,3] [] Required := by
  refine splitGap ?_ step355132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355133⟩, True.intro⟩, True.intro⟩, step355134⟩, True.intro⟩, True.intro⟩, step355135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355136 : Forces 13 101 14 [1,4,11,0,8,2,0,0,7,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step355137 : Forces 13 101 14 [1,4,11,13,8,2,0,0,7,12,6,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step355138 : Forces 13 101 14 [1,4,11,0,8,2,13,0,7,12,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step355139 : Forces 13 101 14 [1,4,11,0,8,2,0,13,7,12,6,3] [] Required := by
  refine priced 9998 [(588,p 0x992730839478c41862083102),(2353,p 0x3c73982108)] ?_
  decide +kernel

theorem step265261 : Forces 13 101 13 [1,4,11,0,8,2,0,0,7,12,6,3] [] Required := by
  refine splitGap ?_ step355136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355137⟩, True.intro⟩, True.intro⟩, step355138⟩, step355139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177326 : Forces 13 101 12 [1,4,11,0,8,2,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step265257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265258⟩, True.intro⟩, True.intro⟩, step265259⟩, step265260⟩, True.intro⟩, step265261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265262 : Forces 13 101 13 [1,4,0,11,8,2,0,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step265263 : Forces 13 101 13 [1,4,12,11,8,2,0,0,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step355140 : Forces 13 101 14 [1,4,0,11,8,2,12,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355141 : Forces 13 101 14 [1,4,13,11,8,2,12,0,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step355142 : Forces 13 101 14 [1,4,0,11,8,2,12,13,7,0,6,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c528c34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step355143 : Forces 13 101 14 [1,4,0,11,8,2,12,0,7,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step265264 : Forces 13 101 13 [1,4,0,11,8,2,12,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step355140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355142⟩, True.intro⟩, step355143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265265 : Forces 13 101 13 [1,4,0,11,8,2,0,12,7,0,6,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step265266 : Forces 13 101 13 [1,4,0,11,8,2,0,0,7,12,6,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step177327 : Forces 13 101 12 [1,4,0,11,8,2,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step265262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265264⟩, step265265⟩, True.intro⟩, step265266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265267 : Forces 13 101 13 [1,4,0,0,8,2,11,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step265268 : Forces 13 101 13 [1,4,12,0,8,2,11,0,7,0,6,3] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step406913 : Forces 13 101 15 [1,4,0,12,8,2,11,0,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406914 : Forces 13 101 15 [1,4,14,12,8,2,11,0,7,0,6,3] [] Required := by
  refine priced 20 [(2,p 0x64c524a928389418420a),(1,p 0x3262924c841c420c)] ?_
  decide +kernel

theorem step406915 : Forces 13 101 15 [1,4,0,12,8,2,11,14,7,0,6,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step406916 : Forces 13 101 15 [1,4,0,12,8,2,11,0,7,14,6,3] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step355144 : Forces 13 101 14 [1,4,0,12,8,2,11,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step406913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406915⟩, True.intro⟩, step406916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265269 : Forces 13 101 13 [1,4,0,12,8,2,11,0,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step355144
  decide +kernel

theorem step406917 : Forces 13 101 15 [1,4,0,0,8,2,11,12,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step406918 : Forces 13 101 15 [1,4,14,0,8,2,11,12,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step433396 : Forces 13 101 16 [1,4,0,14,8,2,11,12,7,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433397 : Forces 13 101 16 [1,4,15,14,8,2,11,12,7,0,6,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step433398 : Forces 13 101 16 [1,4,0,14,8,2,11,12,7,15,6,3] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step406919 : Forces 13 101 15 [1,4,0,14,8,2,11,12,7,0,6,3] [] Required := by
  refine splitGap ?_ step433396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406920 : Forces 13 101 15 [1,4,0,0,8,2,11,12,7,14,6,3] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step355145 : Forces 13 101 14 [1,4,0,0,8,2,11,12,7,0,6,3] [] Required := by
  refine splitGap ?_ step406917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406918⟩, step406919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265270 : Forces 13 101 13 [1,4,0,0,8,2,11,12,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step355145
  decide +kernel

theorem step265271 : Forces 13 101 13 [1,4,0,0,8,2,11,0,7,12,6,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step177328 : Forces 13 101 12 [1,4,0,0,8,2,11,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step265267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265268⟩, step265269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265270⟩, True.intro⟩, step265271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265272 : Forces 13 101 13 [1,4,0,0,8,2,0,11,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step355146 : Forces 13 101 14 [1,4,12,0,8,2,0,11,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355147 : Forces 13 101 14 [1,4,12,13,8,2,0,11,7,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step406921 : Forces 13 101 15 [1,4,12,0,8,2,13,11,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406922 : Forces 13 101 15 [1,4,12,14,8,2,13,11,7,0,6,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step406923 : Forces 13 101 15 [1,4,12,0,8,2,13,11,7,14,6,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step355148 : Forces 13 101 14 [1,4,12,0,8,2,13,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step406921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406924 : Forces 13 101 15 [1,4,12,0,8,2,0,11,7,13,6,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406925 : Forces 13 101 15 [1,4,12,14,8,2,0,11,7,13,6,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step406926 : Forces 13 101 15 [1,4,12,0,8,2,14,11,7,13,6,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step355149 : Forces 13 101 14 [1,4,12,0,8,2,0,11,7,13,6,3] [] Required := by
  refine splitGap ?_ step406924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406925⟩, True.intro⟩, True.intro⟩, step406926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265273 : Forces 13 101 13 [1,4,12,0,8,2,0,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step355146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355147⟩, True.intro⟩, True.intro⟩, step355148⟩, True.intro⟩, True.intro⟩, step355149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355150 : Forces 13 101 14 [1,4,0,12,8,2,0,11,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step355151 : Forces 13 101 14 [1,4,13,12,8,2,0,11,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step355152 : Forces 13 101 14 [1,4,0,12,8,2,13,11,7,0,6,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step355153 : Forces 13 101 14 [1,4,0,12,8,2,0,11,7,13,6,3] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step265274 : Forces 13 101 13 [1,4,0,12,8,2,0,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step355150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355152⟩, True.intro⟩, True.intro⟩, step355153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355154 : Forces 13 101 14 [1,4,0,0,8,2,12,11,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step355155 : Forces 13 101 14 [1,4,13,0,8,2,12,11,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step355156 : Forces 13 101 14 [1,4,0,13,8,2,12,11,7,0,6,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step355157 : Forces 13 101 14 [1,4,0,0,8,2,12,11,7,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step265275 : Forces 13 101 13 [1,4,0,0,8,2,12,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step355154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355155⟩, step355156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265276 : Forces 13 101 13 [1,4,0,0,8,2,0,11,7,12,6,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step177329 : Forces 13 101 12 [1,4,0,0,8,2,0,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step265272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265273⟩, step265274⟩, True.intro⟩, True.intro⟩, step265275⟩, True.intro⟩, True.intro⟩, step265276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265277 : Forces 13 101 13 [1,4,0,0,8,2,0,0,7,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step265278 : Forces 13 101 13 [1,4,12,0,8,2,0,0,7,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step265279 : Forces 13 101 13 [1,4,0,12,8,2,0,0,7,11,6,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step265280 : Forces 13 101 13 [1,4,0,0,8,2,12,0,7,11,6,3] [] Required := by
  refine priced 10 [(1,p 0x13210710830d24318818c2),(1,p 0x13210710830d1c318818c2),(1,p 0x12840d1c318818c2)] ?_
  decide +kernel

theorem step355158 : Forces 13 101 14 [1,4,0,0,8,2,0,12,7,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step355159 : Forces 13 101 14 [1,4,13,0,8,2,0,12,7,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step406927 : Forces 13 101 15 [1,4,0,13,8,2,0,12,7,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step406928 : Forces 13 101 15 [1,4,14,13,8,2,0,12,7,11,6,3] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step406929 : Forces 13 101 15 [1,4,0,13,8,2,14,12,7,11,6,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step355160 : Forces 13 101 14 [1,4,0,13,8,2,0,12,7,11,6,3] [] Required := by
  refine splitGap ?_ step406927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355161 : Forces 13 101 14 [1,4,0,0,8,2,13,12,7,11,6,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step265281 : Forces 13 101 13 [1,4,0,0,8,2,0,12,7,11,6,3] [] Required := by
  refine splitGap ?_ step355158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355159⟩, step355160⟩, True.intro⟩, True.intro⟩, step355161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177330 : Forces 13 101 12 [1,4,0,0,8,2,0,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step265277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265278⟩, step265279⟩, True.intro⟩, True.intro⟩, step265280⟩, step265281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110355 : Forces 13 101 11 [1,4,0,0,8,2,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step177325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177326⟩, step177327⟩, True.intro⟩, True.intro⟩, step177328⟩, step177329⟩, True.intro⟩, step177330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58063 : Forces 13 101 10 [1,4,0,0,8,2,0,0,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step110355
  decide +kernel

theorem step26627 : Forces 13 101 9 [1,4,0,0,8,2,0,0,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58063
  decide +kernel

theorem step177331 : Forces 13 101 12 [1,4,0,0,0,2,8,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step265282 : Forces 13 101 13 [1,4,11,0,0,2,8,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step355162 : Forces 13 101 14 [1,4,11,12,0,2,8,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step355163 : Forces 13 101 14 [1,4,11,12,13,2,8,0,7,0,6,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step355164 : Forces 13 101 14 [1,4,11,12,0,2,8,13,7,0,6,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step355165 : Forces 13 101 14 [1,4,11,12,0,2,8,0,7,13,6,3] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step265283 : Forces 13 101 13 [1,4,11,12,0,2,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step355162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355163⟩, True.intro⟩, True.intro⟩, step355164⟩, True.intro⟩, step355165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265284 : Forces 13 101 13 [1,4,11,0,12,2,8,0,7,0,6,3] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step355166 : Forces 13 101 14 [1,4,11,0,0,2,8,12,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step355167 : Forces 13 101 14 [1,4,11,13,0,2,8,12,7,0,6,3] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step355168 : Forces 13 101 14 [1,4,11,0,13,2,8,12,7,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step355169 : Forces 13 101 14 [1,4,11,0,0,2,8,12,7,13,6,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step265285 : Forces 13 101 13 [1,4,11,0,0,2,8,12,7,0,6,3] [] Required := by
  refine splitGap ?_ step355166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355167⟩, step355168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265286 : Forces 13 101 13 [1,4,11,0,0,2,8,0,7,12,6,3] [] Required := by
  refine priced 10002 [(1429,p 0x264a0e25061e68841842082102),(1428,p 0x21081a2108)] ?_
  decide +kernel

theorem step177332 : Forces 13 101 12 [1,4,11,0,0,2,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step265282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265283⟩, step265284⟩, True.intro⟩, True.intro⟩, step265285⟩, True.intro⟩, step265286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265287 : Forces 13 101 13 [1,4,0,11,0,2,8,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step355170 : Forces 13 101 14 [1,4,12,11,0,2,8,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step355171 : Forces 13 101 14 [1,4,12,11,13,2,8,0,7,0,6,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step355172 : Forces 13 101 14 [1,4,12,11,0,2,8,13,7,0,6,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step355173 : Forces 13 101 14 [1,4,12,11,0,2,8,0,7,13,6,3] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step265288 : Forces 13 101 13 [1,4,12,11,0,2,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step355170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355171⟩, True.intro⟩, True.intro⟩, step355172⟩, True.intro⟩, step355173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355174 : Forces 13 101 14 [1,4,0,11,12,2,8,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step433399 : Forces 13 101 16 [1,4,13,11,12,2,8,0,7,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433400 : Forces 13 101 16 [1,4,13,11,12,2,8,15,7,0,6,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step433401 : Forces 13 101 16 [1,4,13,11,12,2,8,0,7,15,6,3] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step406930 : Forces 13 101 15 [1,4,13,11,12,2,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step433399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433400⟩, True.intro⟩, step433401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355175 : Forces 13 101 14 [1,4,13,11,12,2,8,0,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step406930
  decide +kernel

theorem step355176 : Forces 13 101 14 [1,4,0,11,12,2,8,13,7,0,6,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step355177 : Forces 13 101 14 [1,4,0,11,12,2,8,0,7,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step265289 : Forces 13 101 13 [1,4,0,11,12,2,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step355174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355176⟩, True.intro⟩, step355177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355178 : Forces 13 101 14 [1,4,0,11,0,2,8,12,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355179 : Forces 13 101 14 [1,4,13,11,0,2,8,12,7,0,6,3] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step355180 : Forces 13 101 14 [1,4,0,11,13,2,8,12,7,0,6,3] [] Required := by
  refine priced 6 [(1,p 0x32629224418820c2)] ?_
  decide +kernel

theorem step355181 : Forces 13 101 14 [1,4,0,11,0,2,8,12,7,13,6,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step265290 : Forces 13 101 13 [1,4,0,11,0,2,8,12,7,0,6,3] [] Required := by
  refine splitGap ?_ step355178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355179⟩, True.intro⟩, step355180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355182 : Forces 13 101 14 [1,4,0,11,0,2,8,0,7,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355183 : Forces 13 101 14 [1,4,13,11,0,2,8,0,7,12,6,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step406931 : Forces 13 101 15 [1,4,0,11,13,2,8,0,7,12,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step406932 : Forces 13 101 15 [1,4,14,11,13,2,8,0,7,12,6,3] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step406933 : Forces 13 101 15 [1,4,0,11,13,2,8,14,7,12,6,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step355184 : Forces 13 101 14 [1,4,0,11,13,2,8,0,7,12,6,3] [] Required := by
  refine splitGap ?_ step406931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355185 : Forces 13 101 14 [1,4,0,11,0,2,8,13,7,12,6,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step265291 : Forces 13 101 13 [1,4,0,11,0,2,8,0,7,12,6,3] [] Required := by
  refine splitGap ?_ step355182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355183⟩, True.intro⟩, step355184⟩, True.intro⟩, True.intro⟩, step355185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177333 : Forces 13 101 12 [1,4,0,11,0,2,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step265287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265288⟩, True.intro⟩, step265289⟩, True.intro⟩, True.intro⟩, step265290⟩, True.intro⟩, step265291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265292 : Forces 13 101 13 [1,4,0,0,11,2,8,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step265293 : Forces 13 101 13 [1,4,12,0,11,2,8,0,7,0,6,3] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step406934 : Forces 13 101 15 [1,4,0,12,11,2,8,0,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step433402 : Forces 13 101 16 [1,4,14,12,11,2,8,0,7,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433403 : Forces 13 101 16 [1,4,14,12,11,2,8,15,7,0,6,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step433404 : Forces 13 101 16 [1,4,14,12,11,2,8,0,7,15,6,3] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step406935 : Forces 13 101 15 [1,4,14,12,11,2,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step433402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433403⟩, True.intro⟩, step433404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406936 : Forces 13 101 15 [1,4,0,12,11,2,8,14,7,0,6,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step406937 : Forces 13 101 15 [1,4,0,12,11,2,8,0,7,14,6,3] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step355186 : Forces 13 101 14 [1,4,0,12,11,2,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step406934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406936⟩, True.intro⟩, step406937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265294 : Forces 13 101 13 [1,4,0,12,11,2,8,0,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step355186
  decide +kernel

theorem step406938 : Forces 13 101 15 [1,4,0,0,11,2,8,12,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step406939 : Forces 13 101 15 [1,4,14,0,11,2,8,12,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step406940 : Forces 13 101 15 [1,4,0,14,11,2,8,12,7,0,6,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step406941 : Forces 13 101 15 [1,4,0,0,11,2,8,12,7,14,6,3] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step355187 : Forces 13 101 14 [1,4,0,0,11,2,8,12,7,0,6,3] [] Required := by
  refine splitGap ?_ step406938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406939⟩, step406940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265295 : Forces 13 101 13 [1,4,0,0,11,2,8,12,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step355187
  decide +kernel

theorem step265296 : Forces 13 101 13 [1,4,0,0,11,2,8,0,7,12,6,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step177334 : Forces 13 101 12 [1,4,0,0,11,2,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step265292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265293⟩, step265294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265295⟩, True.intro⟩, step265296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265297 : Forces 13 101 13 [1,4,0,0,0,2,8,11,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step355188 : Forces 13 101 14 [1,4,12,0,0,2,8,11,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step355189 : Forces 13 101 14 [1,4,12,13,0,2,8,11,7,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x192d491e3148)] ?_
  decide +kernel

theorem step355190 : Forces 13 101 14 [1,4,12,0,13,2,8,11,7,0,6,3] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step355191 : Forces 13 101 14 [1,4,12,0,0,2,8,11,7,13,6,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step265298 : Forces 13 101 13 [1,4,12,0,0,2,8,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step355188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355189⟩, step355190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265299 : Forces 13 101 13 [1,4,0,12,0,2,8,11,7,0,6,3] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step355192 : Forces 13 101 14 [1,4,0,0,12,2,8,11,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step355193 : Forces 13 101 14 [1,4,13,0,12,2,8,11,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step355194 : Forces 13 101 14 [1,4,0,13,12,2,8,11,7,0,6,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a40a51c528c3c618830c2),(2,p 0x64c524529024418820c2)] ?_
  decide +kernel

theorem step355195 : Forces 13 101 14 [1,4,0,0,12,2,8,11,7,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step265300 : Forces 13 101 13 [1,4,0,0,12,2,8,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step355192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355193⟩, step355194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265301 : Forces 13 101 13 [1,4,0,0,0,2,8,11,7,12,6,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step177335 : Forces 13 101 12 [1,4,0,0,0,2,8,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step265297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265298⟩, step265299⟩, step265300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265302 : Forces 13 101 13 [1,4,0,0,0,2,8,0,7,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step265303 : Forces 13 101 13 [1,4,12,0,0,2,8,0,7,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step355196 : Forces 13 101 14 [1,4,0,12,0,2,8,0,7,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355197 : Forces 13 101 14 [1,4,13,12,0,2,8,0,7,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step355198 : Forces 13 101 14 [1,4,0,12,13,2,8,0,7,11,6,3] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step355199 : Forces 13 101 14 [1,4,0,12,0,2,8,13,7,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265304 : Forces 13 101 13 [1,4,0,12,0,2,8,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step355196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355197⟩, True.intro⟩, step355198⟩, True.intro⟩, True.intro⟩, step355199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265305 : Forces 13 101 13 [1,4,0,0,12,2,8,0,7,11,6,3] [] Required := by
  refine priced 4 [(1,p 0x13210710830d24318818c2)] ?_
  decide +kernel

theorem step265306 : Forces 13 101 13 [1,4,0,0,0,2,8,12,7,11,6,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step177336 : Forces 13 101 12 [1,4,0,0,0,2,8,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step265302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265303⟩, step265304⟩, step265305⟩, True.intro⟩, True.intro⟩, step265306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110356 : Forces 13 101 11 [1,4,0,0,0,2,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step177331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177332⟩, step177333⟩, step177334⟩, True.intro⟩, True.intro⟩, step177335⟩, True.intro⟩, step177336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58064 : Forces 13 101 10 [1,4,0,0,0,2,8,0,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step110356
  decide +kernel

theorem step26628 : Forces 13 101 9 [1,4,0,0,0,2,8,0,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58064
  decide +kernel

end Pure13L101
