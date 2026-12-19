import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72488 : Forces 13 101 10 [1,3,0,6,0,0,0,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step72489 : Forces 13 101 10 [1,3,9,6,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step131446 : Forces 13 101 11 [1,3,0,6,9,0,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step131447 : Forces 13 101 11 [1,3,10,6,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step206348 : Forces 13 101 12 [1,3,0,6,9,10,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step206349 : Forces 13 101 12 [1,3,11,6,9,10,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step297555 : Forces 13 101 13 [1,3,0,6,9,10,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297556 : Forces 13 101 13 [1,3,12,6,9,10,11,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step374389 : Forces 13 101 14 [1,3,0,6,9,10,11,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374390 : Forces 13 101 14 [1,3,13,6,9,10,11,12,8,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step374391 : Forces 13 101 14 [1,3,0,6,9,10,11,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step297557 : Forces 13 101 13 [1,3,0,6,9,10,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step374389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297558 : Forces 13 101 13 [1,3,0,6,9,10,11,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step206350 : Forces 13 101 12 [1,3,0,6,9,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step297555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297557⟩, True.intro⟩, step297558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206351 : Forces 13 101 12 [1,3,0,6,9,10,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step206352 : Forces 13 101 12 [1,3,0,6,9,10,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step131448 : Forces 13 101 11 [1,3,0,6,9,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206350⟩, step206351⟩, True.intro⟩, step206352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206353 : Forces 13 101 12 [1,3,0,6,9,0,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206354 : Forces 13 101 12 [1,3,11,6,9,0,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step297559 : Forces 13 101 13 [1,3,0,6,9,11,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297560 : Forces 13 101 13 [1,3,12,6,9,11,10,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step297561 : Forces 13 101 13 [1,3,0,6,9,11,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step297562 : Forces 13 101 13 [1,3,0,6,9,11,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step206355 : Forces 13 101 12 [1,3,0,6,9,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step297559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297561⟩, True.intro⟩, step297562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297563 : Forces 13 101 13 [1,3,0,6,9,0,10,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297564 : Forces 13 101 13 [1,3,12,6,9,0,10,11,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step297565 : Forces 13 101 13 [1,3,0,6,9,12,10,11,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step297566 : Forces 13 101 13 [1,3,0,6,9,0,10,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206356 : Forces 13 101 12 [1,3,0,6,9,0,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step297563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297564⟩, True.intro⟩, True.intro⟩, step297565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297567 : Forces 13 101 13 [1,3,0,6,9,0,10,0,8,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297568 : Forces 13 101 13 [1,3,12,6,9,0,10,0,8,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step374392 : Forces 13 101 14 [1,3,0,6,9,12,10,0,8,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step374393 : Forces 13 101 14 [1,3,13,6,9,12,10,0,8,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374394 : Forces 13 101 14 [1,3,0,6,9,12,10,13,8,11,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step297569 : Forces 13 101 13 [1,3,0,6,9,12,10,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step374392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374395 : Forces 13 101 14 [1,3,0,6,9,0,10,12,8,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374396 : Forces 13 101 14 [1,3,13,6,9,0,10,12,8,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374397 : Forces 13 101 14 [1,3,0,6,9,13,10,12,8,11,5,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step297570 : Forces 13 101 13 [1,3,0,6,9,0,10,12,8,11,5,2] [] Required := by
  refine splitGap ?_ step374395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374396⟩, True.intro⟩, True.intro⟩, step374397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206357 : Forces 13 101 12 [1,3,0,6,9,0,10,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step297567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297568⟩, True.intro⟩, True.intro⟩, step297569⟩, True.intro⟩, step297570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131449 : Forces 13 101 11 [1,3,0,6,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206354⟩, True.intro⟩, True.intro⟩, step206355⟩, True.intro⟩, step206356⟩, True.intro⟩, step206357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206358 : Forces 13 101 12 [1,3,0,6,9,0,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step206359 : Forces 13 101 12 [1,3,11,6,9,0,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step297571 : Forces 13 101 13 [1,3,0,6,9,11,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297572 : Forces 13 101 13 [1,3,12,6,9,11,0,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step374398 : Forces 13 101 14 [1,3,0,6,9,11,12,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374399 : Forces 13 101 14 [1,3,13,6,9,11,12,10,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step374400 : Forces 13 101 14 [1,3,0,6,9,11,12,10,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step297573 : Forces 13 101 13 [1,3,0,6,9,11,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step374398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297574 : Forces 13 101 13 [1,3,0,6,9,11,0,10,8,12,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step206360 : Forces 13 101 12 [1,3,0,6,9,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step297571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297573⟩, True.intro⟩, True.intro⟩, step297574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297575 : Forces 13 101 13 [1,3,0,6,9,0,11,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297576 : Forces 13 101 13 [1,3,12,6,9,0,11,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step297577 : Forces 13 101 13 [1,3,0,6,9,12,11,10,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step374401 : Forces 13 101 14 [1,3,0,6,9,0,11,10,8,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374402 : Forces 13 101 14 [1,3,13,6,9,0,11,10,8,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step416724 : Forces 13 101 15 [1,3,0,6,9,13,11,10,8,12,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step416725 : Forces 13 101 15 [1,3,14,6,9,13,11,10,8,12,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step374403 : Forces 13 101 14 [1,3,0,6,9,13,11,10,8,12,5,2] [] Required := by
  refine splitGap ?_ step416724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297578 : Forces 13 101 13 [1,3,0,6,9,0,11,10,8,12,5,2] [] Required := by
  refine splitGap ?_ step374401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374402⟩, True.intro⟩, True.intro⟩, step374403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206361 : Forces 13 101 12 [1,3,0,6,9,0,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step297575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297576⟩, True.intro⟩, True.intro⟩, step297577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206362 : Forces 13 101 12 [1,3,0,6,9,0,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131450 : Forces 13 101 11 [1,3,0,6,9,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step206358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206359⟩, True.intro⟩, True.intro⟩, step206360⟩, step206361⟩, True.intro⟩, True.intro⟩, step206362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131451 : Forces 13 101 11 [1,3,0,6,9,0,0,0,8,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step72490 : Forces 13 101 10 [1,3,0,6,9,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131447⟩, True.intro⟩, True.intro⟩, step131448⟩, step131449⟩, step131450⟩, True.intro⟩, step131451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131452 : Forces 13 101 11 [1,3,0,6,0,9,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step131453 : Forces 13 101 11 [1,3,10,6,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step206363 : Forces 13 101 12 [1,3,0,6,10,9,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step206364 : Forces 13 101 12 [1,3,11,6,10,9,0,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step297579 : Forces 13 101 13 [1,3,0,6,10,9,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297580 : Forces 13 101 13 [1,3,12,6,10,9,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step297581 : Forces 13 101 13 [1,3,0,6,10,9,11,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step297582 : Forces 13 101 13 [1,3,0,6,10,9,11,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step206365 : Forces 13 101 12 [1,3,0,6,10,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step297579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297581⟩, True.intro⟩, step297582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206366 : Forces 13 101 12 [1,3,0,6,10,9,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step206367 : Forces 13 101 12 [1,3,0,6,10,9,0,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131454 : Forces 13 101 11 [1,3,0,6,10,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206365⟩, step206366⟩, True.intro⟩, step206367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206368 : Forces 13 101 12 [1,3,0,6,0,9,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step297583 : Forces 13 101 13 [1,3,11,6,0,9,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step297584 : Forces 13 101 13 [1,3,11,6,12,9,10,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step297585 : Forces 13 101 13 [1,3,11,6,0,9,10,12,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step297586 : Forces 13 101 13 [1,3,11,6,0,9,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206369 : Forces 13 101 12 [1,3,11,6,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step297583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297584⟩, True.intro⟩, True.intro⟩, step297585⟩, True.intro⟩, step297586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297587 : Forces 13 101 13 [1,3,0,6,11,9,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297588 : Forces 13 101 13 [1,3,12,6,11,9,10,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step297589 : Forces 13 101 13 [1,3,0,6,11,9,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step297590 : Forces 13 101 13 [1,3,0,6,11,9,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206370 : Forces 13 101 12 [1,3,0,6,11,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step297587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297589⟩, True.intro⟩, step297590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206371 : Forces 13 101 12 [1,3,0,6,0,9,10,11,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step206372 : Forces 13 101 12 [1,3,0,6,0,9,10,0,8,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step131455 : Forces 13 101 11 [1,3,0,6,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206369⟩, True.intro⟩, step206370⟩, True.intro⟩, True.intro⟩, step206371⟩, True.intro⟩, step206372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206373 : Forces 13 101 12 [1,3,0,6,0,9,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297591 : Forces 13 101 13 [1,3,11,6,0,9,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step297592 : Forces 13 101 13 [1,3,11,6,12,9,0,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step297593 : Forces 13 101 13 [1,3,11,6,0,9,12,10,8,0,5,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step297594 : Forces 13 101 13 [1,3,11,6,0,9,0,10,8,12,5,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step206374 : Forces 13 101 12 [1,3,11,6,0,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step297591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297592⟩, True.intro⟩, step297593⟩, True.intro⟩, True.intro⟩, step297594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297595 : Forces 13 101 13 [1,3,0,6,11,9,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297596 : Forces 13 101 13 [1,3,12,6,11,9,0,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step374404 : Forces 13 101 14 [1,3,0,6,11,9,12,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374405 : Forces 13 101 14 [1,3,13,6,11,9,12,10,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step374406 : Forces 13 101 14 [1,3,0,6,11,9,12,10,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step297597 : Forces 13 101 13 [1,3,0,6,11,9,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step374404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297598 : Forces 13 101 13 [1,3,0,6,11,9,0,10,8,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step206375 : Forces 13 101 12 [1,3,0,6,11,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step297595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297597⟩, True.intro⟩, True.intro⟩, step297598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297599 : Forces 13 101 13 [1,3,0,6,0,9,11,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297600 : Forces 13 101 13 [1,3,12,6,0,9,11,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step297601 : Forces 13 101 13 [1,3,0,6,12,9,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step297602 : Forces 13 101 13 [1,3,0,6,0,9,11,10,8,12,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step206376 : Forces 13 101 12 [1,3,0,6,0,9,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step297599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297600⟩, True.intro⟩, step297601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206377 : Forces 13 101 12 [1,3,0,6,0,9,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131456 : Forces 13 101 11 [1,3,0,6,0,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step206373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206374⟩, True.intro⟩, step206375⟩, True.intro⟩, step206376⟩, True.intro⟩, True.intro⟩, step206377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206378 : Forces 13 101 12 [1,3,0,6,0,9,0,0,8,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206379 : Forces 13 101 12 [1,3,11,6,0,9,0,0,8,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step206380 : Forces 13 101 12 [1,3,0,6,11,9,0,0,8,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step297603 : Forces 13 101 13 [1,3,0,6,0,9,11,0,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step297604 : Forces 13 101 13 [1,3,12,6,0,9,11,0,8,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297605 : Forces 13 101 13 [1,3,0,6,12,9,11,0,8,10,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step297606 : Forces 13 101 13 [1,3,0,6,0,9,11,12,8,10,5,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step206381 : Forces 13 101 12 [1,3,0,6,0,9,11,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step297603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297604⟩, True.intro⟩, step297605⟩, True.intro⟩, True.intro⟩, step297606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297607 : Forces 13 101 13 [1,3,0,6,0,9,0,11,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297608 : Forces 13 101 13 [1,3,12,6,0,9,0,11,8,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297609 : Forces 13 101 13 [1,3,0,6,12,9,0,11,8,10,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step297610 : Forces 13 101 13 [1,3,0,6,0,9,12,11,8,10,5,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step206382 : Forces 13 101 12 [1,3,0,6,0,9,0,11,8,10,5,2] [] Required := by
  refine splitGap ?_ step297607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297608⟩, True.intro⟩, step297609⟩, True.intro⟩, step297610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131457 : Forces 13 101 11 [1,3,0,6,0,9,0,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step206378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206379⟩, True.intro⟩, step206380⟩, True.intro⟩, step206381⟩, step206382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72491 : Forces 13 101 10 [1,3,0,6,0,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131453⟩, True.intro⟩, step131454⟩, True.intro⟩, step131455⟩, step131456⟩, True.intro⟩, step131457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131458 : Forces 13 101 11 [1,3,0,6,0,0,9,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step131459 : Forces 13 101 11 [1,3,10,6,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x193149264a0e44f18a40a51852882942),(5,p 0x3252924c941c79a2948),(1,p 0x52944c841c7962948)] ?_
  decide +kernel

theorem step206383 : Forces 13 101 12 [1,3,0,6,10,0,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206384 : Forces 13 101 12 [1,3,11,6,10,0,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step297611 : Forces 13 101 13 [1,3,0,6,10,11,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297612 : Forces 13 101 13 [1,3,12,6,10,11,9,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step297613 : Forces 13 101 13 [1,3,0,6,10,11,9,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step297614 : Forces 13 101 13 [1,3,0,6,10,11,9,0,8,12,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step206385 : Forces 13 101 12 [1,3,0,6,10,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step297611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297613⟩, True.intro⟩, step297614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297615 : Forces 13 101 13 [1,3,0,6,10,0,9,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297616 : Forces 13 101 13 [1,3,12,6,10,0,9,11,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step297617 : Forces 13 101 13 [1,3,0,6,10,12,9,11,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step297618 : Forces 13 101 13 [1,3,0,6,10,0,9,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206386 : Forces 13 101 12 [1,3,0,6,10,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step297615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297616⟩, True.intro⟩, True.intro⟩, step297617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206387 : Forces 13 101 12 [1,3,0,6,10,0,9,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131460 : Forces 13 101 11 [1,3,0,6,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206384⟩, True.intro⟩, True.intro⟩, step206385⟩, True.intro⟩, step206386⟩, True.intro⟩, step206387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206388 : Forces 13 101 12 [1,3,0,6,0,10,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step297619 : Forces 13 101 13 [1,3,11,6,0,10,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step297620 : Forces 13 101 13 [1,3,11,6,12,10,9,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step297621 : Forces 13 101 13 [1,3,11,6,0,10,9,12,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step297622 : Forces 13 101 13 [1,3,11,6,0,10,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206389 : Forces 13 101 12 [1,3,11,6,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step297619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297620⟩, True.intro⟩, True.intro⟩, step297621⟩, True.intro⟩, step297622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297623 : Forces 13 101 13 [1,3,0,6,11,10,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297624 : Forces 13 101 13 [1,3,12,6,11,10,9,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step297625 : Forces 13 101 13 [1,3,0,6,11,10,9,12,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step297626 : Forces 13 101 13 [1,3,0,6,11,10,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206390 : Forces 13 101 12 [1,3,0,6,11,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step297623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297625⟩, True.intro⟩, step297626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206391 : Forces 13 101 12 [1,3,0,6,0,10,9,11,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step206392 : Forces 13 101 12 [1,3,0,6,0,10,9,0,8,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step131461 : Forces 13 101 11 [1,3,0,6,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206389⟩, True.intro⟩, step206390⟩, True.intro⟩, True.intro⟩, step206391⟩, True.intro⟩, step206392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206393 : Forces 13 101 12 [1,3,0,6,0,0,9,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step297627 : Forces 13 101 13 [1,3,11,6,0,0,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step297628 : Forces 13 101 13 [1,3,11,6,12,0,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step297629 : Forces 13 101 13 [1,3,11,6,0,12,9,10,8,0,5,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step297630 : Forces 13 101 13 [1,3,11,6,0,0,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206394 : Forces 13 101 12 [1,3,11,6,0,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step297627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297628⟩, step297629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297631 : Forces 13 101 13 [1,3,0,6,11,0,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297632 : Forces 13 101 13 [1,3,12,6,11,0,9,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step374407 : Forces 13 101 14 [1,3,0,6,11,12,9,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374408 : Forces 13 101 14 [1,3,13,6,11,12,9,10,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step374409 : Forces 13 101 14 [1,3,0,6,11,12,9,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step297633 : Forces 13 101 13 [1,3,0,6,11,12,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step374407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297634 : Forces 13 101 13 [1,3,0,6,11,0,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206395 : Forces 13 101 12 [1,3,0,6,11,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step297631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297632⟩, True.intro⟩, True.intro⟩, step297633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297635 : Forces 13 101 13 [1,3,0,6,0,11,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297636 : Forces 13 101 13 [1,3,12,6,0,11,9,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step297637 : Forces 13 101 13 [1,3,0,6,12,11,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step297638 : Forces 13 101 13 [1,3,0,6,0,11,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206396 : Forces 13 101 12 [1,3,0,6,0,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step297635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297636⟩, True.intro⟩, step297637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206397 : Forces 13 101 12 [1,3,0,6,0,0,9,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131462 : Forces 13 101 11 [1,3,0,6,0,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step206393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206394⟩, True.intro⟩, step206395⟩, step206396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206398 : Forces 13 101 12 [1,3,0,6,0,0,9,0,8,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step206399 : Forces 13 101 12 [1,3,11,6,0,0,9,0,8,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step206400 : Forces 13 101 12 [1,3,0,6,11,0,9,0,8,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step297639 : Forces 13 101 13 [1,3,0,6,0,11,9,0,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step297640 : Forces 13 101 13 [1,3,12,6,0,11,9,0,8,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297641 : Forces 13 101 13 [1,3,0,6,12,11,9,0,8,10,5,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step297642 : Forces 13 101 13 [1,3,0,6,0,11,9,12,8,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step206401 : Forces 13 101 12 [1,3,0,6,0,11,9,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step297639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297640⟩, True.intro⟩, step297641⟩, True.intro⟩, True.intro⟩, step297642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297643 : Forces 13 101 13 [1,3,0,6,0,0,9,11,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step297644 : Forces 13 101 13 [1,3,12,6,0,0,9,11,8,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297645 : Forces 13 101 13 [1,3,0,6,12,0,9,11,8,10,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step374410 : Forces 13 101 14 [1,3,0,6,0,12,9,11,8,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374411 : Forces 13 101 14 [1,3,13,6,0,12,9,11,8,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374412 : Forces 13 101 14 [1,3,0,6,13,12,9,11,8,10,5,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step297646 : Forces 13 101 13 [1,3,0,6,0,12,9,11,8,10,5,2] [] Required := by
  refine splitGap ?_ step374410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374411⟩, True.intro⟩, step374412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206402 : Forces 13 101 12 [1,3,0,6,0,0,9,11,8,10,5,2] [] Required := by
  refine splitGap ?_ step297643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297644⟩, True.intro⟩, step297645⟩, step297646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131463 : Forces 13 101 11 [1,3,0,6,0,0,9,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step206398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206399⟩, True.intro⟩, step206400⟩, step206401⟩, True.intro⟩, step206402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72492 : Forces 13 101 10 [1,3,0,6,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131459⟩, True.intro⟩, step131460⟩, step131461⟩, True.intro⟩, step131462⟩, True.intro⟩, step131463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131464 : Forces 13 101 11 [1,3,0,6,0,0,0,9,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step131465 : Forces 13 101 11 [1,3,10,6,0,0,0,9,8,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step206403 : Forces 13 101 12 [1,3,0,6,10,0,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step206404 : Forces 13 101 12 [1,3,11,6,10,0,0,9,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step297647 : Forces 13 101 13 [1,3,0,6,10,11,0,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297648 : Forces 13 101 13 [1,3,12,6,10,11,0,9,8,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step297649 : Forces 13 101 13 [1,3,0,6,10,11,12,9,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step297650 : Forces 13 101 13 [1,3,0,6,10,11,0,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step206405 : Forces 13 101 12 [1,3,0,6,10,11,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step297647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297649⟩, True.intro⟩, True.intro⟩, step297650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297651 : Forces 13 101 13 [1,3,0,6,10,0,11,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297652 : Forces 13 101 13 [1,3,12,6,10,0,11,9,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step297653 : Forces 13 101 13 [1,3,0,6,10,12,11,9,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step297654 : Forces 13 101 13 [1,3,0,6,10,0,11,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step206406 : Forces 13 101 12 [1,3,0,6,10,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step297651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297652⟩, True.intro⟩, True.intro⟩, step297653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206407 : Forces 13 101 12 [1,3,0,6,10,0,0,9,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131466 : Forces 13 101 11 [1,3,0,6,10,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step206403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206404⟩, True.intro⟩, True.intro⟩, step206405⟩, step206406⟩, True.intro⟩, True.intro⟩, step206407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206408 : Forces 13 101 12 [1,3,0,6,0,10,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206409 : Forces 13 101 12 [1,3,11,6,0,10,0,9,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step206410 : Forces 13 101 12 [1,3,0,6,11,10,0,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step297655 : Forces 13 101 13 [1,3,0,6,0,10,11,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297656 : Forces 13 101 13 [1,3,12,6,0,10,11,9,8,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step297657 : Forces 13 101 13 [1,3,0,6,12,10,11,9,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step297658 : Forces 13 101 13 [1,3,0,6,0,10,11,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step206411 : Forces 13 101 12 [1,3,0,6,0,10,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step297655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297656⟩, True.intro⟩, step297657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297659 : Forces 13 101 13 [1,3,0,6,0,10,0,9,8,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297660 : Forces 13 101 13 [1,3,12,6,0,10,0,9,8,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297661 : Forces 13 101 13 [1,3,0,6,12,10,0,9,8,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step374413 : Forces 13 101 14 [1,3,0,6,0,10,12,9,8,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374414 : Forces 13 101 14 [1,3,13,6,0,10,12,9,8,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374415 : Forces 13 101 14 [1,3,0,6,13,10,12,9,8,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step297662 : Forces 13 101 13 [1,3,0,6,0,10,12,9,8,11,5,2] [] Required := by
  refine splitGap ?_ step374413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374414⟩, True.intro⟩, step374415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206412 : Forces 13 101 12 [1,3,0,6,0,10,0,9,8,11,5,2] [] Required := by
  refine splitGap ?_ step297659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297660⟩, True.intro⟩, step297661⟩, True.intro⟩, step297662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131467 : Forces 13 101 11 [1,3,0,6,0,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step206408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206409⟩, True.intro⟩, step206410⟩, True.intro⟩, step206411⟩, True.intro⟩, True.intro⟩, step206412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206413 : Forces 13 101 12 [1,3,0,6,0,0,10,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step206414 : Forces 13 101 12 [1,3,11,6,0,0,10,9,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step206415 : Forces 13 101 12 [1,3,0,6,11,0,10,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step297663 : Forces 13 101 13 [1,3,0,6,0,11,10,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297664 : Forces 13 101 13 [1,3,12,6,0,11,10,9,8,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step374416 : Forces 13 101 14 [1,3,0,6,12,11,10,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374417 : Forces 13 101 14 [1,3,13,6,12,11,10,9,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step374418 : Forces 13 101 14 [1,3,0,6,12,11,10,9,8,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step297665 : Forces 13 101 13 [1,3,0,6,12,11,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step374416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297666 : Forces 13 101 13 [1,3,0,6,0,11,10,9,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206416 : Forces 13 101 12 [1,3,0,6,0,11,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step297663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297664⟩, True.intro⟩, step297665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206417 : Forces 13 101 12 [1,3,0,6,0,0,10,9,8,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131468 : Forces 13 101 11 [1,3,0,6,0,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step206413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206414⟩, True.intro⟩, step206415⟩, step206416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131469 : Forces 13 101 11 [1,3,0,6,0,0,0,9,8,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step72493 : Forces 13 101 10 [1,3,0,6,0,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step131464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131465⟩, True.intro⟩, step131466⟩, step131467⟩, step131468⟩, True.intro⟩, True.intro⟩, step131469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131470 : Forces 13 101 11 [1,3,0,6,0,0,0,0,8,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step131471 : Forces 13 101 11 [1,3,10,6,0,0,0,0,8,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step131472 : Forces 13 101 11 [1,3,0,6,10,0,0,0,8,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step206418 : Forces 13 101 12 [1,3,0,6,0,10,0,0,8,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206419 : Forces 13 101 12 [1,3,11,6,0,10,0,0,8,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step206420 : Forces 13 101 12 [1,3,0,6,11,10,0,0,8,9,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step297667 : Forces 13 101 13 [1,3,0,6,0,10,11,0,8,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step297668 : Forces 13 101 13 [1,3,12,6,0,10,11,0,8,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297669 : Forces 13 101 13 [1,3,0,6,12,10,11,0,8,9,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step374419 : Forces 13 101 14 [1,3,0,6,0,10,11,12,8,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374420 : Forces 13 101 14 [1,3,13,6,0,10,11,12,8,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374421 : Forces 13 101 14 [1,3,0,6,13,10,11,12,8,9,5,2] [] Required := by
  refine collision 4 7 7 11 34 ?_
  decide +kernel

theorem step297670 : Forces 13 101 13 [1,3,0,6,0,10,11,12,8,9,5,2] [] Required := by
  refine splitGap ?_ step374419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374420⟩, True.intro⟩, step374421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206421 : Forces 13 101 12 [1,3,0,6,0,10,11,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step297667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297668⟩, True.intro⟩, step297669⟩, True.intro⟩, True.intro⟩, step297670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297671 : Forces 13 101 13 [1,3,0,6,0,10,0,11,8,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297672 : Forces 13 101 13 [1,3,12,6,0,10,0,11,8,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297673 : Forces 13 101 13 [1,3,0,6,12,10,0,11,8,9,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step297674 : Forces 13 101 13 [1,3,0,6,0,10,12,11,8,9,5,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step206422 : Forces 13 101 12 [1,3,0,6,0,10,0,11,8,9,5,2] [] Required := by
  refine splitGap ?_ step297671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297672⟩, True.intro⟩, step297673⟩, True.intro⟩, step297674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131473 : Forces 13 101 11 [1,3,0,6,0,10,0,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step206418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206419⟩, True.intro⟩, step206420⟩, True.intro⟩, step206421⟩, step206422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206423 : Forces 13 101 12 [1,3,0,6,0,0,10,0,8,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step206424 : Forces 13 101 12 [1,3,11,6,0,0,10,0,8,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step206425 : Forces 13 101 12 [1,3,0,6,11,0,10,0,8,9,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step297675 : Forces 13 101 13 [1,3,0,6,0,11,10,0,8,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step297676 : Forces 13 101 13 [1,3,12,6,0,11,10,0,8,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374422 : Forces 13 101 14 [1,3,0,6,12,11,10,0,8,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step374423 : Forces 13 101 14 [1,3,13,6,12,11,10,0,8,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374424 : Forces 13 101 14 [1,3,0,6,12,11,10,13,8,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step297677 : Forces 13 101 13 [1,3,0,6,12,11,10,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step374422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297678 : Forces 13 101 13 [1,3,0,6,0,11,10,12,8,9,5,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step206426 : Forces 13 101 12 [1,3,0,6,0,11,10,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step297675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297676⟩, True.intro⟩, step297677⟩, True.intro⟩, True.intro⟩, step297678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297679 : Forces 13 101 13 [1,3,0,6,0,0,10,11,8,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step297680 : Forces 13 101 13 [1,3,12,6,0,0,10,11,8,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374425 : Forces 13 101 14 [1,3,0,6,12,0,10,11,8,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374426 : Forces 13 101 14 [1,3,13,6,12,0,10,11,8,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374427 : Forces 13 101 14 [1,3,0,6,12,13,10,11,8,9,5,2] [] Required := by
  refine collision 4 7 7 12 35 ?_
  decide +kernel

theorem step297681 : Forces 13 101 13 [1,3,0,6,12,0,10,11,8,9,5,2] [] Required := by
  refine splitGap ?_ step374425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374426⟩, True.intro⟩, True.intro⟩, step374427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297682 : Forces 13 101 13 [1,3,0,6,0,12,10,11,8,9,5,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step206427 : Forces 13 101 12 [1,3,0,6,0,0,10,11,8,9,5,2] [] Required := by
  refine splitGap ?_ step297679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297680⟩, True.intro⟩, step297681⟩, step297682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131474 : Forces 13 101 11 [1,3,0,6,0,0,10,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step206423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206424⟩, True.intro⟩, step206425⟩, step206426⟩, True.intro⟩, step206427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206428 : Forces 13 101 12 [1,3,0,6,0,0,0,10,8,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step206429 : Forces 13 101 12 [1,3,11,6,0,0,0,10,8,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step206430 : Forces 13 101 12 [1,3,0,6,11,0,0,10,8,9,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step206431 : Forces 13 101 12 [1,3,0,6,0,11,0,10,8,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step206432 : Forces 13 101 12 [1,3,0,6,0,0,11,10,8,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step131475 : Forces 13 101 11 [1,3,0,6,0,0,0,10,8,9,5,2] [] Required := by
  refine splitGap ?_ step206428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206429⟩, True.intro⟩, step206430⟩, step206431⟩, step206432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72494 : Forces 13 101 10 [1,3,0,6,0,0,0,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step131470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131471⟩, True.intro⟩, step131472⟩, step131473⟩, step131474⟩, step131475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33638 : Forces 13 101 9 [1,3,0,6,0,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step72488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72489⟩, True.intro⟩, step72490⟩, step72491⟩, step72492⟩, step72493⟩, True.intro⟩, step72494⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
