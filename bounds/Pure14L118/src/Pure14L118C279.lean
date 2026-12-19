import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29070 : Forces 14 118 11 [1,3,0,6,0,0,0,5,0,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step29071 : Forces 14 118 11 [1,3,10,6,0,0,0,5,0,8,0,7,2] [] Required := by
  refine priced 10002 [(455,p 0x6cd5a8b94941344f18a40a51852882942),(454,p 0xd9ab51529282689e3148),(455,p 0xd9ab51529282679a2948),(1363,p 0x16b5932528226962948)] ?_
  decide +kernel

theorem step29072 : Forces 14 118 11 [1,3,0,6,10,0,0,5,0,8,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9894154c8314418834518828c2),(527,p 0x6cd5a8b96941344831439882c518828c2)] ?_
  decide +kernel

theorem step29073 : Forces 14 118 11 [1,3,0,6,0,10,0,5,0,8,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step53734 : Forces 14 118 12 [1,3,0,6,0,0,10,5,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step53735 : Forces 14 118 12 [1,3,11,6,0,0,10,5,0,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step53736 : Forces 14 118 12 [1,3,0,6,11,0,10,5,0,8,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad46cb4a0524e4c831441882c518828c2),(278,p 0x366ad464a4a0524e4c831441882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step93337 : Forces 14 118 13 [1,3,0,6,0,11,10,5,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step93338 : Forces 14 118 13 [1,3,12,6,0,11,10,5,0,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step93339 : Forces 14 118 13 [1,3,0,6,12,11,10,5,0,8,0,7,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(445,p 0x6cd5a8b94940a49c4a4c2c518828c2),(222,p 0x366ad45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step93340 : Forces 14 118 13 [1,3,0,6,0,11,10,5,12,8,0,7,2] [] Required := by
  refine priced 10002 [(392,p 0x6cd5a86ad2356826414834618830c2),(588,p 0x366ad42d691e314824418820c2),(295,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step93341 : Forces 14 118 13 [1,3,0,6,0,11,10,5,0,8,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step53737 : Forces 14 118 12 [1,3,0,6,0,11,10,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step93337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93338⟩, True.intro⟩, step93339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93340⟩, True.intro⟩, step93341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53738 : Forces 14 118 12 [1,3,0,6,0,0,10,5,11,8,0,7,2] [] Required := by
  refine priced 10001 [(684,p 0x1b356a1ab48b5a09a239482c518828c2),(85,p 0xd9ab50b5a49a239482c518828c2),(257,p 0x6cd5a899e314824418820c2),(256,p 0x6cb5a889e294824418820c2)] ?_
  decide +kernel

theorem step53739 : Forces 14 118 12 [1,3,0,6,0,0,10,5,0,8,11,7,2] [] Required := by
  refine priced 10002 [(392,p 0xd96940a49c9a241482c518828c2),(196,p 0xc96940a49c8a239482c518828c2),(687,p 0xa94940949c89e314824418820c2),(98,p 0xa94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step29074 : Forces 14 118 11 [1,3,0,6,0,0,10,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step53734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53735⟩, True.intro⟩, step53736⟩, step53737⟩, True.intro⟩, True.intro⟩, step53738⟩, True.intro⟩, step53739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29075 : Forces 14 118 11 [1,3,0,6,0,0,0,5,10,8,0,7,2] [] Required := by
  refine priced 10002 [(300,p 0x6cd5a86ad235682eaa6414834618830c2),(86,p 0x6cd5a86ad235682aaa2414834618830c2),(129,p 0x6cd5a86ad235682a9a2394834518828c2),(86,p 0x6cd5a86ad22d682a9a2394834518828c2),(129,p 0x6cd5a86ad22d682a99a31482c518828c2),(343,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step29076 : Forces 14 118 11 [1,3,0,6,0,0,0,5,0,8,10,7,2] [] Required := by
  refine priced 10005 [(455,p 0x1b35282a9a2414834518828c2),(454,p 0x1529282689e314824418820c2),(455,p 0x1529282289a314824418820c2),(454,p 0x739c294a)] ?_
  decide +kernel

theorem step15469 : Forces 14 118 10 [1,3,0,6,0,0,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step29070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29071⟩, True.intro⟩, step29072⟩, step29073⟩, step29074⟩, True.intro⟩, step29075⟩, True.intro⟩, step29076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7488 : Forces 14 118 9 [1,3,0,6,0,0,0,5,0,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15469
  decide +kernel

theorem step29077 : Forces 14 118 11 [1,3,0,6,0,0,0,5,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step29078 : Forces 14 118 11 [1,3,10,6,0,0,0,5,0,0,8,7,2] [] Required := by
  refine priced 9999 [(593,p 0x36d9694134d11ca40a51852882942),(85,p 0xdae5a504d33c62902946),(169,p 0x6d729282699e3148),(170,p 0x6d725282689e3148),(593,p 0x5d325282279a2948),(85,p 0x4c94a079a294a)] ?_
  decide +kernel

theorem step53740 : Forces 14 118 12 [1,3,0,6,10,0,0,5,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step53741 : Forces 14 118 12 [1,3,11,6,10,0,0,5,0,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step93342 : Forces 14 118 13 [1,3,0,6,10,11,0,5,0,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step93343 : Forces 14 118 13 [1,3,12,6,10,11,0,5,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step93344 : Forces 14 118 13 [1,3,0,6,10,11,12,5,0,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93345 : Forces 14 118 13 [1,3,0,6,10,11,0,5,12,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step93346 : Forces 14 118 13 [1,3,0,6,10,11,0,5,0,12,8,7,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step53742 : Forces 14 118 12 [1,3,0,6,10,11,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step93342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93344⟩, True.intro⟩, step93345⟩, step93346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53743 : Forces 14 118 12 [1,3,0,6,10,0,11,5,0,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step53744 : Forces 14 118 12 [1,3,0,6,10,0,0,5,11,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step93347 : Forces 14 118 13 [1,3,0,6,10,0,0,5,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step93348 : Forces 14 118 13 [1,3,12,6,10,0,0,5,0,11,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step93349 : Forces 14 118 13 [1,3,0,6,10,12,0,5,0,11,8,7,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step93350 : Forces 14 118 13 [1,3,0,6,10,0,12,5,0,11,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93351 : Forces 14 118 13 [1,3,0,6,10,0,0,5,12,11,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step53745 : Forces 14 118 12 [1,3,0,6,10,0,0,5,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step93347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93348⟩, True.intro⟩, True.intro⟩, step93349⟩, step93350⟩, True.intro⟩, step93351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29079 : Forces 14 118 11 [1,3,0,6,10,0,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step53740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53741⟩, True.intro⟩, True.intro⟩, step53742⟩, step53743⟩, True.intro⟩, step53744⟩, step53745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53746 : Forces 14 118 12 [1,3,0,6,0,10,0,5,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step53747 : Forces 14 118 12 [1,3,11,6,0,10,0,5,0,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step53748 : Forces 14 118 12 [1,3,0,6,11,10,0,5,0,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step93352 : Forces 14 118 13 [1,3,0,6,0,10,11,5,0,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step93353 : Forces 14 118 13 [1,3,12,6,0,10,11,5,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136259 : Forces 14 118 14 [1,3,0,6,12,10,11,5,0,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step136260 : Forces 14 118 14 [1,3,13,6,12,10,11,5,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136261 : Forces 14 118 14 [1,3,0,6,12,10,11,5,13,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step136262 : Forces 14 118 14 [1,3,0,6,12,10,11,5,0,13,8,7,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step93354 : Forces 14 118 13 [1,3,0,6,12,10,11,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step136259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136261⟩, step136262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93355 : Forces 14 118 13 [1,3,0,6,0,10,11,5,12,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step136263 : Forces 14 118 14 [1,3,0,6,0,10,11,5,0,12,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step136264 : Forces 14 118 14 [1,3,13,6,0,10,11,5,0,12,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136265 : Forces 14 118 14 [1,3,0,6,13,10,11,5,0,12,8,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136266 : Forces 14 118 14 [1,3,0,6,0,10,11,5,13,12,8,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step93356 : Forces 14 118 13 [1,3,0,6,0,10,11,5,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step136263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136264⟩, True.intro⟩, step136265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53749 : Forces 14 118 12 [1,3,0,6,0,10,11,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step93352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93353⟩, True.intro⟩, step93354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93355⟩, step93356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93357 : Forces 14 118 13 [1,3,0,6,0,10,0,5,11,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93358 : Forces 14 118 13 [1,3,12,6,0,10,0,5,11,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136267 : Forces 14 118 14 [1,3,0,6,12,10,0,5,11,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step136268 : Forces 14 118 14 [1,3,13,6,12,10,0,5,11,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136269 : Forces 14 118 14 [1,3,0,6,12,10,13,5,11,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step136270 : Forces 14 118 14 [1,3,0,6,12,10,0,5,11,13,8,7,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step93359 : Forces 14 118 13 [1,3,0,6,12,10,0,5,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step136267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136269⟩, True.intro⟩, True.intro⟩, step136270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93360 : Forces 14 118 13 [1,3,0,6,0,10,12,5,11,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93361 : Forces 14 118 13 [1,3,0,6,0,10,0,5,11,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step53750 : Forces 14 118 12 [1,3,0,6,0,10,0,5,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step93357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93358⟩, True.intro⟩, step93359⟩, True.intro⟩, step93360⟩, True.intro⟩, True.intro⟩, step93361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93362 : Forces 14 118 13 [1,3,0,6,0,10,0,5,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step93363 : Forces 14 118 13 [1,3,12,6,0,10,0,5,0,11,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step93364 : Forces 14 118 13 [1,3,0,6,12,10,0,5,0,11,8,7,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step93365 : Forces 14 118 13 [1,3,0,6,0,10,12,5,0,11,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93366 : Forces 14 118 13 [1,3,0,6,0,10,0,5,12,11,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step53751 : Forces 14 118 12 [1,3,0,6,0,10,0,5,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step93362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93363⟩, True.intro⟩, step93364⟩, True.intro⟩, step93365⟩, True.intro⟩, step93366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29080 : Forces 14 118 11 [1,3,0,6,0,10,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step53746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53747⟩, True.intro⟩, step53748⟩, True.intro⟩, step53749⟩, True.intro⟩, step53750⟩, step53751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29081 : Forces 14 118 11 [1,3,0,6,0,0,10,5,0,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step29082 : Forces 14 118 11 [1,3,0,6,0,0,0,5,10,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step29083 : Forces 14 118 11 [1,3,0,6,0,0,0,5,0,10,8,7,2] [] Required := by
  refine priced 9997 [(270,p 0x1b35282a9a2414834518828c2),(811,p 0x1729282689e31482c418820c2),(270,p 0x1729282689e314824418820c2),(541,p 0x79a294a)] ?_
  decide +kernel

theorem step15470 : Forces 14 118 10 [1,3,0,6,0,0,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step29077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29078⟩, True.intro⟩, step29079⟩, step29080⟩, step29081⟩, True.intro⟩, step29082⟩, step29083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7489 : Forces 14 118 9 [1,3,0,6,0,0,0,5,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step15470
  decide +kernel

theorem step3228 : Forces 14 118 8 [1,3,0,0,6,0,0,5,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db2d282a990628f34518828c2),(2,p 0x6db6d529282688e628d24418820c2),(2,p 0x6db55325282278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3229 : Forces 14 118 8 [1,3,7,0,6,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 9999 [(357,p 0x36db6c96941544831468a41852082902),(357,p 0x36db6b94941544831468a41852082902),(357,p 0x36db6b94941344831468a41852082902),(358,p 0x36daa99294113c63142108),(714,p 0x1b5d54c94a079a318a)] ?_
  decide +kernel

theorem step3230 : Forces 14 118 8 [1,3,0,7,6,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 4999 [(345,p 0x36db6d9694154c8314398834518828c2),(172,p 0x36db6b9494134c831439882c518828c2)] ?_
  decide +kernel

theorem step7490 : Forces 14 118 9 [1,3,0,0,6,7,0,5,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e610728f34518828c2),(2,p 0x36db6a94941320e60e728d24418820c2),(2,p 0x1b6d54c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7491 : Forces 14 118 9 [1,3,8,0,6,7,0,5,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1b6db5cb4a0992730839468c41852082902),(2,p 0x6d75494a439ce)] ?_
  decide +kernel

theorem step7492 : Forces 14 118 9 [1,3,0,8,6,7,0,5,0,0,0,0,2] [] Required := by
  refine priced 10003 [(83,p 0x1b6db6cd4a0b94730939449c844818840c2),(124,p 0x1b6db6cb4a0a92730839441c834618830c2),(578,p 0x1b6db6cb4a0a92730839439c834518828c2),(124,p 0x1b6db5ca4a0992730839439c834518828c2),(1033,p 0x325ad6)] ?_
  decide +kernel

theorem step7493 : Forces 14 118 9 [1,3,0,0,6,7,8,5,0,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step7494 : Forces 14 118 9 [1,3,0,0,6,7,0,5,8,0,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step15471 : Forces 14 118 10 [1,3,0,0,6,7,0,5,0,8,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e610728f34518828c2),(2,p 0x1b6cd5a8a94941320e60e728d24418820c2),(2,p 0x366ad64c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15472 : Forces 14 118 10 [1,3,9,0,6,7,0,5,0,8,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step15473 : Forces 14 118 10 [1,3,0,9,6,7,0,5,0,8,0,0,2] [] Required := by
  refine priced 82 [(1,p 0xdb66ad46cb4a0a92730839439c834618830c2),(6,p 0xdb66ad46cb4a0a92730839439c834518828c2),(1,p 0xdb66ad45ca4a0890730839439c834518828c2)] ?_
  decide +kernel

theorem step15474 : Forces 14 118 10 [1,3,0,0,6,7,9,5,0,8,0,0,2] [] Required := by
  refine priced 9996 [(204,p 0xdb66ad46cd4a0624e2d2614929344818840c2),(123,p 0x6db356a2e5a50292712930d24418820c2),(716,p 0x36d9ab515292812938d24418820c2),(123,p 0x36d9ab515292812938d1c318818c2),(306,p 0x6cd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step15475 : Forces 14 118 10 [1,3,0,0,6,7,0,5,9,8,0,0,2] [] Required := by
  refine priced 12 [(1,p 0xdb66ad435691ab41528e612728d34618830c2)] ?_
  decide +kernel

theorem step15476 : Forces 14 118 10 [1,3,0,0,6,7,0,5,0,8,9,0,2] [] Required := by
  refine priced 9998 [(377,p 0xd9ac58d628d9a941728e612729134618830c2),(189,p 0xd9ac58d628b96941320e610728d2c518828c2),(377,p 0xd9ac58d628b94941120e610728d2c418820c2),(378,p 0x366b164c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step29084 : Forces 14 118 11 [1,3,0,0,6,7,0,5,0,8,0,9,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step29085 : Forces 14 118 11 [1,3,10,0,6,7,0,5,0,8,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step29086 : Forces 14 118 11 [1,3,0,10,6,7,0,5,0,8,0,9,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad46cc4a0a92730839441c834518828c2),(527,p 0x366ad45cb4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step29087 : Forces 14 118 11 [1,3,0,0,6,7,10,5,0,8,0,9,2] [] Required := by
  refine priced 10005 [(108,p 0x366ad46cd4a06a4e2d261492933c718838c2),(537,p 0x1b356a2e5250292712930f2c518828c2),(108,p 0xd9ab515292812938f24418820c2),(967,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step29088 : Forces 14 118 11 [1,3,0,0,6,7,0,5,10,8,0,9,2] [] Required := by
  refine priced 10002 [(175,p 0x366ad435691ab41528e612728f34618830c2),(527,p 0x366ad4356916b41528e612728f34618830c2),(175,p 0x1b356a16b49120e60e728d1c318818c2),(351,p 0x6cb5a878e73091c318818c2)] ?_
  decide +kernel

theorem step93367 : Forces 14 118 13 [1,3,0,0,6,7,0,5,0,8,10,9,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step162722 : Forces 14 118 15 [1,3,12,0,6,7,0,5,0,8,10,9,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step162723 : Forces 14 118 15 [1,3,12,14,6,7,0,5,0,8,10,9,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step162724 : Forces 14 118 15 [1,3,12,0,6,7,14,5,0,8,10,9,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step162725 : Forces 14 118 15 [1,3,12,0,6,7,0,5,14,8,10,9,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step136271 : Forces 14 118 14 [1,3,12,0,6,7,0,5,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step162722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162723⟩, True.intro⟩, True.intro⟩, step162724⟩, True.intro⟩, step162725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93368 : Forces 14 118 13 [1,3,12,0,6,7,0,5,0,8,10,9,2] [] Required := by
  refine advance 4 6 ?_ step136271
  decide +kernel

theorem step93369 : Forces 14 118 13 [1,3,0,12,6,7,0,5,0,8,10,9,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step93370 : Forces 14 118 13 [1,3,0,0,6,7,12,5,0,8,10,9,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step93371 : Forces 14 118 13 [1,3,0,0,6,7,0,5,12,8,10,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step53752 : Forces 14 118 12 [1,3,0,0,6,7,0,5,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step93367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93368⟩, step93369⟩, True.intro⟩, True.intro⟩, step93370⟩, True.intro⟩, step93371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29089 : Forces 14 118 11 [1,3,0,0,6,7,0,5,0,8,10,9,2] [] Required := by
  refine advance 11 13 ?_ step53752
  decide +kernel

theorem step15477 : Forces 14 118 10 [1,3,0,0,6,7,0,5,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step29084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29085⟩, step29086⟩, True.intro⟩, True.intro⟩, step29087⟩, True.intro⟩, step29088⟩, True.intro⟩, step29089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7495 : Forces 14 118 9 [1,3,0,0,6,7,0,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step15471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15472⟩, step15473⟩, True.intro⟩, True.intro⟩, step15474⟩, True.intro⟩, step15475⟩, True.intro⟩, step15476⟩, step15477⟩, True.intro⟩
  decide +kernel

theorem step15478 : Forces 14 118 10 [1,3,0,0,6,7,0,5,0,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e610728f34518828c2),(2,p 0x1b358b36a94941320e60e728d24418820c2),(2,p 0xd9ac5954c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15479 : Forces 14 118 10 [1,3,9,0,6,7,0,5,0,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step15480 : Forces 14 118 10 [1,3,0,9,6,7,0,5,0,0,8,0,2] [] Required := by
  refine priced 23 [(1,p 0xd9ac59b6cb4a0a92730939441c83c618830c2),(1,p 0xd9ac59b6cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step15481 : Forces 14 118 10 [1,3,0,0,6,7,9,5,0,0,8,0,2] [] Required := by
  refine priced 10004 [(365,p 0xd9ac59b6cd4a05a4e292612929134618830c2),(156,p 0xd9ac59b5ca4a04a4e252612929134618830c2),(208,p 0x366b166d5252812938d1c318818c2),(1042,p 0x1b358b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step15482 : Forces 14 118 10 [1,3,0,0,6,7,0,5,9,0,8,0,2] [] Required := by
  refine priced 10002 [(43,p 0xd9ac59b35491aa41728e612729134618830c2),(433,p 0xd9ac59b35491aa41728e612728f34618830c2),(217,p 0xd9ac59b354916a41324e612728f34618830c2),(43,p 0xd9ac59b2d4914a41324e612728f34618830c2),(390,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step15483 : Forces 14 118 10 [1,3,0,0,6,7,0,5,0,9,8,0,2] [] Required := by
  refine priced 9998 [(377,p 0xd9ac58d628d9a941728e612729134618830c2),(189,p 0xd9ac58d628b96941320e610728d2c518828c2),(377,p 0xd9ac58d628b94941120e610728d2c418820c2),(378,p 0x366b164c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step29090 : Forces 14 118 11 [1,3,0,0,6,7,0,5,0,0,8,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step29091 : Forces 14 118 11 [1,3,10,0,6,7,0,5,0,0,8,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step29092 : Forces 14 118 11 [1,3,0,10,6,7,0,5,0,0,8,9,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0a92730939441c834618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step29093 : Forces 14 118 11 [1,3,0,0,6,7,10,5,0,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step29094 : Forces 14 118 11 [1,3,0,0,6,7,0,5,10,0,8,9,2] [] Required := by
  refine priced 25 [(1,p 0x1b35491aa41524e612728f34618830c2),(1,p 0x1b354916a41524e612728f34518828c2),(1,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step93372 : Forces 14 118 13 [1,3,0,0,6,7,0,5,0,10,8,9,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93373 : Forces 14 118 13 [1,3,12,0,6,7,0,5,0,10,8,9,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step93374 : Forces 14 118 13 [1,3,0,12,6,7,0,5,0,10,8,9,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step93375 : Forces 14 118 13 [1,3,0,0,6,7,12,5,0,10,8,9,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step93376 : Forces 14 118 13 [1,3,0,0,6,7,0,5,12,10,8,9,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step53753 : Forces 14 118 12 [1,3,0,0,6,7,0,5,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step93372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93373⟩, step93374⟩, True.intro⟩, True.intro⟩, step93375⟩, True.intro⟩, step93376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29095 : Forces 14 118 11 [1,3,0,0,6,7,0,5,0,10,8,9,2] [] Required := by
  refine advance 11 13 ?_ step53753
  decide +kernel

theorem step15484 : Forces 14 118 10 [1,3,0,0,6,7,0,5,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step29090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29091⟩, step29092⟩, True.intro⟩, True.intro⟩, step29093⟩, True.intro⟩, step29094⟩, step29095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7496 : Forces 14 118 9 [1,3,0,0,6,7,0,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step15478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15479⟩, step15480⟩, True.intro⟩, True.intro⟩, step15481⟩, True.intro⟩, step15482⟩, step15483⟩, True.intro⟩, step15484⟩, True.intro⟩
  decide +kernel

theorem step15485 : Forces 14 118 10 [1,3,0,0,6,7,0,5,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step15486 : Forces 14 118 10 [1,3,9,0,6,7,0,5,0,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step15487 : Forces 14 118 10 [1,3,0,9,6,7,0,5,0,0,0,8,2] [] Required := by
  refine priced 9997 [(139,p 0x6db6cd4a0a94730939441c834618830c2),(694,p 0x6db6cb4a0a92730839441c834618830c2),(278,p 0x6d525291e39cc)] ?_
  decide +kernel

theorem step15488 : Forces 14 118 10 [1,3,0,0,6,7,9,5,0,0,0,8,2] [] Required := by
  refine priced 10008 [(73,p 0x6db6cd4a06a4e35261a92954c818840c2),(48,p 0x6db6cd4a06a4e2d261492954c818840c2),(73,p 0x6db6cd4a06a4e2d2614929544718838c2),(896,p 0x1b6d5292812938d24418820c2),(387,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step15489 : Forces 14 118 10 [1,3,0,0,6,7,0,5,9,0,0,8,2] [] Required := by
  refine priced 9998 [(56,p 0x6db35491aa41728e614729134618830c2),(281,p 0x6db35491aa41528e612729134618830c2),(112,p 0x6db354918a41524e612729134618830c2),(225,p 0x6db354918a41524e612728d34618830c2),(56,p 0x6db354918a41524e612728d34518828c2),(450,p 0x6ca52888e73091c318818c2),(224,p 0x5ad6)] ?_
  decide +kernel

theorem step53754 : Forces 14 118 12 [1,3,0,0,6,7,0,5,0,9,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93377 : Forces 14 118 13 [1,3,11,0,6,7,0,5,0,9,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step93378 : Forces 14 118 13 [1,3,11,12,6,7,0,5,0,9,0,8,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step93379 : Forces 14 118 13 [1,3,11,0,6,7,12,5,0,9,0,8,2] [] Required := by
  refine priced 10003 [(286,p 0x1b356a365a50292714930949488c41862083102),(857,p 0x6cd5a8a94940949c68a41842082102),(2000,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step93380 : Forces 14 118 13 [1,3,11,0,6,7,0,5,12,9,0,8,2] [] Required := by
  refine priced 10005 [(556,p 0x1b356a1ab48d5a0b94730a39488c41862083102),(185,p 0x1b356a1ab48d5a0a92730839468c41862083102)] ?_
  decide +kernel

theorem step181256 : Forces 14 118 17 [1,3,11,0,6,7,0,5,0,9,12,8,2] [16] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step181257 : Forces 14 118 17 [1,3,11,16,6,7,0,5,0,9,12,8,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step181258 : Forces 14 118 17 [1,3,11,0,6,7,16,5,0,9,12,8,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step181259 : Forces 14 118 17 [1,3,11,0,6,7,0,5,16,9,12,8,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step174516 : Forces 14 118 16 [1,3,11,0,6,7,0,5,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step181256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181257⟩, True.intro⟩, True.intro⟩, step181258⟩, True.intro⟩, step181259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162726 : Forces 14 118 15 [1,3,11,0,6,7,0,5,0,9,12,8,2] [] Required := by
  refine advance 0 3 ?_ step174516
  decide +kernel

theorem step136272 : Forces 14 118 14 [1,3,11,0,6,7,0,5,0,9,12,8,2] [] Required := by
  refine advance 1 3 ?_ step162726
  decide +kernel

theorem step93381 : Forces 14 118 13 [1,3,11,0,6,7,0,5,0,9,12,8,2] [] Required := by
  refine advance 4 6 ?_ step136272
  decide +kernel

theorem step53755 : Forces 14 118 12 [1,3,11,0,6,7,0,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step93377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93378⟩, True.intro⟩, True.intro⟩, step93379⟩, True.intro⟩, step93380⟩, True.intro⟩, step93381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53756 : Forces 14 118 12 [1,3,0,11,6,7,0,5,0,9,0,8,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46cd4a0a94730939441c834618830c2),(192,p 0x366ad46cb4a0a92730839441c834618830c2),(385,p 0x1b356a2a525044839839ca24418820c2),(192,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step53757 : Forces 14 118 12 [1,3,0,0,6,7,11,5,0,9,0,8,2] [] Required := by
  refine priced 9999 [(231,p 0x366ad46cd4a05a4e292614929134618830c2),(1112,p 0xd9ab515292812938d24418820c2),(46,p 0xd96b515292812938b1c318818c2),(139,p 0x2d6b264a501c318818c2)] ?_
  decide +kernel

theorem step53758 : Forces 14 118 12 [1,3,0,0,6,7,0,5,11,9,0,8,2] [] Required := by
  refine priced 10004 [(753,p 0x366ad435691ab41528e612728f34618830c2),(215,p 0x6cb5a888e73091c318818c2),(107,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step93382 : Forces 14 118 13 [1,3,0,0,6,7,0,5,0,9,11,8,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step162727 : Forces 14 118 15 [1,3,12,0,6,7,0,5,0,9,11,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step162728 : Forces 14 118 15 [1,3,12,14,6,7,0,5,0,9,11,8,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step162729 : Forces 14 118 15 [1,3,12,0,6,7,14,5,0,9,11,8,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step162730 : Forces 14 118 15 [1,3,12,0,6,7,0,5,14,9,11,8,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step136273 : Forces 14 118 14 [1,3,12,0,6,7,0,5,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step162727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162728⟩, True.intro⟩, True.intro⟩, step162729⟩, True.intro⟩, step162730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93383 : Forces 14 118 13 [1,3,12,0,6,7,0,5,0,9,11,8,2] [] Required := by
  refine advance 4 6 ?_ step136273
  decide +kernel

theorem step93384 : Forces 14 118 13 [1,3,0,12,6,7,0,5,0,9,11,8,2] [] Required := by
  refine priced 12 [(1,p 0x6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step93385 : Forces 14 118 13 [1,3,0,0,6,7,12,5,0,9,11,8,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step93386 : Forces 14 118 13 [1,3,0,0,6,7,0,5,12,9,11,8,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step53759 : Forces 14 118 12 [1,3,0,0,6,7,0,5,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step93382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93383⟩, step93384⟩, True.intro⟩, True.intro⟩, step93385⟩, True.intro⟩, step93386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29096 : Forces 14 118 11 [1,3,0,0,6,7,0,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step53754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53755⟩, step53756⟩, True.intro⟩, True.intro⟩, step53757⟩, True.intro⟩, step53758⟩, True.intro⟩, step53759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15490 : Forces 14 118 10 [1,3,0,0,6,7,0,5,0,9,0,8,2] [] Required := by
  refine advance 11 13 ?_ step29096
  decide +kernel

theorem step53760 : Forces 14 118 12 [1,3,0,0,6,7,0,5,0,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step53761 : Forces 14 118 12 [1,3,11,0,6,7,0,5,0,0,9,8,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step53762 : Forces 14 118 12 [1,3,0,11,6,7,0,5,0,0,9,8,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step53763 : Forces 14 118 12 [1,3,0,0,6,7,11,5,0,0,9,8,2] [] Required := by
  refine priced 3 [(1,p 0x5d3252812938d1c318818c2)] ?_
  decide +kernel

theorem step53764 : Forces 14 118 12 [1,3,0,0,6,7,0,5,11,0,9,8,2] [] Required := by
  refine priced 10003 [(351,p 0x1b35491aa41528e612729134618830c2),(351,p 0x1b35491aa41524e612728f34618830c2),(526,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step93387 : Forces 14 118 13 [1,3,0,0,6,7,0,5,0,11,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step162731 : Forces 14 118 15 [1,3,12,0,6,7,0,5,0,11,9,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step162732 : Forces 14 118 15 [1,3,12,14,6,7,0,5,0,11,9,8,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step162733 : Forces 14 118 15 [1,3,12,0,6,7,14,5,0,11,9,8,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step162734 : Forces 14 118 15 [1,3,12,0,6,7,0,5,14,11,9,8,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step136274 : Forces 14 118 14 [1,3,12,0,6,7,0,5,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step162731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162732⟩, True.intro⟩, True.intro⟩, step162733⟩, True.intro⟩, step162734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93388 : Forces 14 118 13 [1,3,12,0,6,7,0,5,0,11,9,8,2] [] Required := by
  refine advance 4 6 ?_ step136274
  decide +kernel

theorem step93389 : Forces 14 118 13 [1,3,0,12,6,7,0,5,0,11,9,8,2] [] Required := by
  refine priced 12 [(1,p 0x6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step93390 : Forces 14 118 13 [1,3,0,0,6,7,12,5,0,11,9,8,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step93391 : Forces 14 118 13 [1,3,0,0,6,7,0,5,12,11,9,8,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step53765 : Forces 14 118 12 [1,3,0,0,6,7,0,5,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step93387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93388⟩, step93389⟩, True.intro⟩, True.intro⟩, step93390⟩, True.intro⟩, step93391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29097 : Forces 14 118 11 [1,3,0,0,6,7,0,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step53760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53761⟩, step53762⟩, True.intro⟩, True.intro⟩, step53763⟩, True.intro⟩, step53764⟩, step53765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15491 : Forces 14 118 10 [1,3,0,0,6,7,0,5,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step29097
  decide +kernel

theorem step7497 : Forces 14 118 9 [1,3,0,0,6,7,0,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step15485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15486⟩, step15487⟩, True.intro⟩, True.intro⟩, step15488⟩, True.intro⟩, step15489⟩, step15490⟩, step15491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3231 : Forces 14 118 8 [1,3,0,0,6,7,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7491⟩, step7492⟩, True.intro⟩, True.intro⟩, step7493⟩, True.intro⟩, step7494⟩, step7495⟩, step7496⟩, step7497⟩, True.intro⟩
  decide +kernel

end Pure14L118
