import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33272 : Forces 13 101 9 [1,3,0,7,0,0,0,6,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step33273 : Forces 13 101 9 [1,3,8,7,0,0,0,6,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step33274 : Forces 13 101 9 [1,3,0,7,8,0,0,6,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step71477 : Forces 13 101 10 [1,3,0,7,0,8,0,6,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71478 : Forces 13 101 10 [1,3,9,7,0,8,0,6,5,0,0,2] [] Required := by
  refine priced 10003 [(278,p 0x32c98a48c520992731118a40c51862883142),(1111,p 0x659294914a41320e61a3148),(278,p 0x32a94a4911ce61a2948),(1389,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step71479 : Forces 13 101 10 [1,3,0,7,9,8,0,6,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step71480 : Forces 13 101 10 [1,3,0,7,0,8,9,6,5,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step71481 : Forces 13 101 10 [1,3,0,7,0,8,0,6,5,9,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step71482 : Forces 13 101 10 [1,3,0,7,0,8,0,6,5,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step33275 : Forces 13 101 9 [1,3,0,7,0,8,0,6,5,0,0,2] [] Required := by
  refine splitGap ?_ step71477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71478⟩, True.intro⟩, step71479⟩, True.intro⟩, step71480⟩, True.intro⟩, True.intro⟩, step71481⟩, step71482⟩, True.intro⟩
  decide +kernel

theorem step71483 : Forces 13 101 10 [1,3,0,7,0,0,8,6,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step71484 : Forces 13 101 10 [1,3,9,7,0,0,8,6,5,0,0,2] [] Required := by
  refine collision 1 4 6 9 19 ?_
  decide +kernel

theorem step71485 : Forces 13 101 10 [1,3,0,7,9,0,8,6,5,0,0,2] [] Required := by
  refine priced 10006 [(127,p 0x32c98a48c520628e549314498844718838c2),(632,p 0x32c98a48c520528e4c831439882c518828c2),(254,p 0x32c98a48a520528e4c731431882c518828c2)] ?_
  decide +kernel

theorem step71486 : Forces 13 101 10 [1,3,0,7,0,9,8,6,5,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step71487 : Forces 13 101 10 [1,3,0,7,0,0,8,6,5,9,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step71488 : Forces 13 101 10 [1,3,0,7,0,0,8,6,5,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step33276 : Forces 13 101 9 [1,3,0,7,0,0,8,6,5,0,0,2] [] Required := by
  refine splitGap ?_ step71483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71484⟩, True.intro⟩, step71485⟩, step71486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71487⟩, step71488⟩, True.intro⟩
  decide +kernel

theorem step33277 : Forces 13 101 9 [1,3,0,7,0,0,0,6,5,8,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step71489 : Forces 13 101 10 [1,3,0,7,0,0,0,6,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step71490 : Forces 13 101 10 [1,3,9,7,0,0,0,6,5,0,8,2] [] Required := by
  refine priced 9998 [(833,p 0x19314918a4134cd18a40a51852882942),(2500,p 0xa52889a294a)] ?_
  decide +kernel

theorem step295465 : Forces 13 101 13 [1,3,0,7,9,0,0,6,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step295466 : Forces 13 101 13 [1,3,12,7,9,0,0,6,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step372948 : Forces 13 101 14 [1,3,0,7,9,12,0,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372949 : Forces 13 101 14 [1,3,13,7,9,12,0,6,5,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step416045 : Forces 13 101 15 [1,3,0,7,9,12,13,6,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416046 : Forces 13 101 15 [1,3,14,7,9,12,13,6,5,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step416047 : Forces 13 101 15 [1,3,0,7,9,12,13,6,5,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step372950 : Forces 13 101 14 [1,3,0,7,9,12,13,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step416045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372951 : Forces 13 101 14 [1,3,0,7,9,12,0,6,5,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step295467 : Forces 13 101 13 [1,3,0,7,9,12,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step372948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372950⟩, True.intro⟩, True.intro⟩, step372951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372952 : Forces 13 101 14 [1,3,0,7,9,0,12,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372953 : Forces 13 101 14 [1,3,13,7,9,0,12,6,5,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step416048 : Forces 13 101 15 [1,3,0,7,9,13,12,6,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416049 : Forces 13 101 15 [1,3,14,7,9,13,12,6,5,0,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step416050 : Forces 13 101 15 [1,3,0,7,9,13,12,6,5,14,8,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step372954 : Forces 13 101 14 [1,3,0,7,9,13,12,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step416048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372955 : Forces 13 101 14 [1,3,0,7,9,0,12,6,5,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step295468 : Forces 13 101 13 [1,3,0,7,9,0,12,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step372952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372953⟩, True.intro⟩, True.intro⟩, step372954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295469 : Forces 13 101 13 [1,3,0,7,9,0,0,6,5,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x154c731431882c518828c2)] ?_
  decide +kernel

theorem step204570 : Forces 13 101 12 [1,3,0,7,9,0,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step295465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295466⟩, True.intro⟩, True.intro⟩, step295467⟩, step295468⟩, True.intro⟩, True.intro⟩, step295469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129660 : Forces 13 101 11 [1,3,0,7,9,0,0,6,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step204570
  decide +kernel

theorem step71491 : Forces 13 101 10 [1,3,0,7,9,0,0,6,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129660
  decide +kernel

theorem step295470 : Forces 13 101 13 [1,3,0,7,0,9,0,6,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step372956 : Forces 13 101 14 [1,3,12,7,0,9,0,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step372957 : Forces 13 101 14 [1,3,12,7,13,9,0,6,5,0,8,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step372958 : Forces 13 101 14 [1,3,12,7,0,9,13,6,5,0,8,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step372959 : Forces 13 101 14 [1,3,12,7,0,9,0,6,5,13,8,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step295471 : Forces 13 101 13 [1,3,12,7,0,9,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step372956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372957⟩, True.intro⟩, step372958⟩, True.intro⟩, True.intro⟩, step372959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372960 : Forces 13 101 14 [1,3,0,7,12,9,0,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416051 : Forces 13 101 15 [1,3,13,7,12,9,0,6,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416052 : Forces 13 101 15 [1,3,13,7,12,9,14,6,5,0,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step416053 : Forces 13 101 15 [1,3,13,7,12,9,0,6,5,14,8,2] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step372961 : Forces 13 101 14 [1,3,13,7,12,9,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step416051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416052⟩, True.intro⟩, True.intro⟩, step416053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372962 : Forces 13 101 14 [1,3,0,7,12,9,13,6,5,0,8,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step372963 : Forces 13 101 14 [1,3,0,7,12,9,0,6,5,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step295472 : Forces 13 101 13 [1,3,0,7,12,9,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step372960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372962⟩, True.intro⟩, True.intro⟩, step372963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372964 : Forces 13 101 14 [1,3,0,7,0,9,12,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372965 : Forces 13 101 14 [1,3,13,7,0,9,12,6,5,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step416054 : Forces 13 101 15 [1,3,0,7,13,9,12,6,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416055 : Forces 13 101 15 [1,3,14,7,13,9,12,6,5,0,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step416056 : Forces 13 101 15 [1,3,0,7,13,9,12,6,5,14,8,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step372966 : Forces 13 101 14 [1,3,0,7,13,9,12,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step416054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372967 : Forces 13 101 14 [1,3,0,7,0,9,12,6,5,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step295473 : Forces 13 101 13 [1,3,0,7,0,9,12,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step372964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372965⟩, True.intro⟩, step372966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295474 : Forces 13 101 13 [1,3,0,7,0,9,0,6,5,12,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step204571 : Forces 13 101 12 [1,3,0,7,0,9,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step295470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295471⟩, True.intro⟩, step295472⟩, True.intro⟩, step295473⟩, True.intro⟩, True.intro⟩, step295474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129661 : Forces 13 101 11 [1,3,0,7,0,9,0,6,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step204571
  decide +kernel

theorem step71492 : Forces 13 101 10 [1,3,0,7,0,9,0,6,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129661
  decide +kernel

theorem step295475 : Forces 13 101 13 [1,3,0,7,0,0,9,6,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step295476 : Forces 13 101 13 [1,3,12,7,0,0,9,6,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step372968 : Forces 13 101 14 [1,3,0,7,12,0,9,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372969 : Forces 13 101 14 [1,3,13,7,12,0,9,6,5,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step416057 : Forces 13 101 15 [1,3,0,7,12,13,9,6,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416058 : Forces 13 101 15 [1,3,14,7,12,13,9,6,5,0,8,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step416059 : Forces 13 101 15 [1,3,0,7,12,13,9,6,5,14,8,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step372970 : Forces 13 101 14 [1,3,0,7,12,13,9,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step416057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372971 : Forces 13 101 14 [1,3,0,7,12,0,9,6,5,13,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step295477 : Forces 13 101 13 [1,3,0,7,12,0,9,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step372968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372969⟩, True.intro⟩, True.intro⟩, step372970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372972 : Forces 13 101 14 [1,3,0,7,0,12,9,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372973 : Forces 13 101 14 [1,3,13,7,0,12,9,6,5,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step372974 : Forces 13 101 14 [1,3,0,7,13,12,9,6,5,0,8,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step372975 : Forces 13 101 14 [1,3,0,7,0,12,9,6,5,13,8,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step295478 : Forces 13 101 13 [1,3,0,7,0,12,9,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step372972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372973⟩, True.intro⟩, step372974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295479 : Forces 13 101 13 [1,3,0,7,0,0,9,6,5,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step204572 : Forces 13 101 12 [1,3,0,7,0,0,9,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step295475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295476⟩, True.intro⟩, step295477⟩, step295478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129662 : Forces 13 101 11 [1,3,0,7,0,0,9,6,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step204572
  decide +kernel

theorem step71493 : Forces 13 101 10 [1,3,0,7,0,0,9,6,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129662
  decide +kernel

theorem step71494 : Forces 13 101 10 [1,3,0,7,0,0,0,6,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step33278 : Forces 13 101 9 [1,3,0,7,0,0,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step71489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71490⟩, True.intro⟩, step71491⟩, step71492⟩, step71493⟩, True.intro⟩, True.intro⟩, step71494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14677 : Forces 13 101 8 [1,3,0,7,0,0,0,6,5,0,0,2] [] Required := by
  refine splitGap ?_ step33272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33273⟩, True.intro⟩, step33274⟩, step33275⟩, step33276⟩, True.intro⟩, True.intro⟩, step33277⟩, step33278⟩, True.intro⟩
  decide +kernel

theorem step33279 : Forces 13 101 9 [1,3,0,0,7,0,0,6,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb26292314826990628f2c518828c2),(1,p 0x65931492688e628d24418820c2),(1,p 0x19314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step33280 : Forces 13 101 9 [1,3,8,0,7,0,0,6,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step33281 : Forces 13 101 9 [1,3,0,8,7,0,0,6,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step71495 : Forces 13 101 10 [1,3,0,0,7,8,0,6,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step71496 : Forces 13 101 10 [1,3,9,0,7,8,0,6,5,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step71497 : Forces 13 101 10 [1,3,0,9,7,8,0,6,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step71498 : Forces 13 101 10 [1,3,0,0,7,8,9,6,5,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step71499 : Forces 13 101 10 [1,3,0,0,7,8,0,6,5,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step71500 : Forces 13 101 10 [1,3,0,0,7,8,0,6,5,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step33282 : Forces 13 101 9 [1,3,0,0,7,8,0,6,5,0,0,2] [] Required := by
  refine splitGap ?_ step71495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71496⟩, step71497⟩, True.intro⟩, True.intro⟩, step71498⟩, True.intro⟩, True.intro⟩, step71499⟩, step71500⟩, True.intro⟩
  decide +kernel

theorem step33283 : Forces 13 101 9 [1,3,0,0,7,0,8,6,5,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step33284 : Forces 13 101 9 [1,3,0,0,7,0,0,6,5,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step71501 : Forces 13 101 10 [1,3,0,0,7,0,0,6,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step71502 : Forces 13 101 10 [1,3,9,0,7,0,0,6,5,0,8,2] [] Required := by
  refine priced 9997 [(238,p 0x19314918a4154c931468c41862083102),(476,p 0x19314918a4154c831468a41852082902),(238,p 0x19314918a4134c831468a41852082902),(715,p 0x52943c63182108),(714,p 0x1e318c)] ?_
  decide +kernel

theorem step295480 : Forces 13 101 13 [1,3,0,9,7,0,0,6,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step295481 : Forces 13 101 13 [1,3,12,9,7,0,0,6,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step372976 : Forces 13 101 14 [1,3,0,9,7,12,0,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372977 : Forces 13 101 14 [1,3,13,9,7,12,0,6,5,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step372978 : Forces 13 101 14 [1,3,0,9,7,12,13,6,5,0,8,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step372979 : Forces 13 101 14 [1,3,0,9,7,12,0,6,5,13,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step295482 : Forces 13 101 13 [1,3,0,9,7,12,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step372976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372978⟩, True.intro⟩, True.intro⟩, step372979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372980 : Forces 13 101 14 [1,3,0,9,7,0,12,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372981 : Forces 13 101 14 [1,3,13,9,7,0,12,6,5,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step372982 : Forces 13 101 14 [1,3,0,9,7,13,12,6,5,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step372983 : Forces 13 101 14 [1,3,0,9,7,0,12,6,5,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step295483 : Forces 13 101 13 [1,3,0,9,7,0,12,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step372980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372981⟩, True.intro⟩, True.intro⟩, step372982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295484 : Forces 13 101 13 [1,3,0,9,7,0,0,6,5,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x154c731431882c518828c2)] ?_
  decide +kernel

theorem step204573 : Forces 13 101 12 [1,3,0,9,7,0,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step295480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295481⟩, True.intro⟩, True.intro⟩, step295482⟩, step295483⟩, True.intro⟩, True.intro⟩, step295484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129663 : Forces 13 101 11 [1,3,0,9,7,0,0,6,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step204573
  decide +kernel

theorem step71503 : Forces 13 101 10 [1,3,0,9,7,0,0,6,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129663
  decide +kernel

theorem step295485 : Forces 13 101 13 [1,3,0,0,7,9,0,6,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step295486 : Forces 13 101 13 [1,3,12,0,7,9,0,6,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step372984 : Forces 13 101 14 [1,3,0,12,7,9,0,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372985 : Forces 13 101 14 [1,3,13,12,7,9,0,6,5,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step372986 : Forces 13 101 14 [1,3,0,12,7,9,13,6,5,0,8,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step372987 : Forces 13 101 14 [1,3,0,12,7,9,0,6,5,13,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step295487 : Forces 13 101 13 [1,3,0,12,7,9,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step372984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372986⟩, True.intro⟩, True.intro⟩, step372987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372988 : Forces 13 101 14 [1,3,0,0,7,9,12,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step372989 : Forces 13 101 14 [1,3,13,0,7,9,12,6,5,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step372990 : Forces 13 101 14 [1,3,0,13,7,9,12,6,5,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step372991 : Forces 13 101 14 [1,3,0,0,7,9,12,6,5,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step295488 : Forces 13 101 13 [1,3,0,0,7,9,12,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step372988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372989⟩, step372990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295489 : Forces 13 101 13 [1,3,0,0,7,9,0,6,5,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step204574 : Forces 13 101 12 [1,3,0,0,7,9,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step295485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295486⟩, step295487⟩, True.intro⟩, True.intro⟩, step295488⟩, True.intro⟩, True.intro⟩, step295489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129664 : Forces 13 101 11 [1,3,0,0,7,9,0,6,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step204574
  decide +kernel

theorem step71504 : Forces 13 101 10 [1,3,0,0,7,9,0,6,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129664
  decide +kernel

theorem step71505 : Forces 13 101 10 [1,3,0,0,7,0,9,6,5,0,8,2] [] Required := by
  refine priced 10000 [(667,p 0x19314918a40a51c992628f2c518828c2),(333,p 0x19314918a40a51c992628d2c518828c2),(333,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step71506 : Forces 13 101 10 [1,3,0,0,7,0,0,6,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step33285 : Forces 13 101 9 [1,3,0,0,7,0,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step71501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71502⟩, step71503⟩, True.intro⟩, step71504⟩, step71505⟩, True.intro⟩, True.intro⟩, step71506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14678 : Forces 13 101 8 [1,3,0,0,7,0,0,6,5,0,0,2] [] Required := by
  refine splitGap ?_ step33279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33280⟩, step33281⟩, True.intro⟩, step33282⟩, step33283⟩, True.intro⟩, True.intro⟩, step33284⟩, step33285⟩, True.intro⟩
  decide +kernel

theorem step33286 : Forces 13 101 9 [1,3,0,0,0,7,0,6,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step33287 : Forces 13 101 9 [1,3,8,0,0,7,0,6,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step71507 : Forces 13 101 10 [1,3,0,8,0,7,0,6,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71508 : Forces 13 101 10 [1,3,9,8,0,7,0,6,5,0,0,2] [] Required := by
  refine priced 10003 [(278,p 0x32c98a48c520992731118a40c51862883142),(1111,p 0x659294914a41320e61a3148),(278,p 0x32a94a4911ce61a2948),(1389,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step71509 : Forces 13 101 10 [1,3,0,8,9,7,0,6,5,0,0,2] [] Required := by
  refine priced 9998 [(167,p 0x32c98a48c520c94730939449c834618830c2),(666,p 0x32c98a48c520a92730939439c834618830c2),(1167,p 0x325294)] ?_
  decide +kernel

theorem step71510 : Forces 13 101 10 [1,3,0,8,0,7,9,6,5,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step71511 : Forces 13 101 10 [1,3,0,8,0,7,0,6,5,9,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step71512 : Forces 13 101 10 [1,3,0,8,0,7,0,6,5,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step33288 : Forces 13 101 9 [1,3,0,8,0,7,0,6,5,0,0,2] [] Required := by
  refine splitGap ?_ step71507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71508⟩, True.intro⟩, step71509⟩, True.intro⟩, step71510⟩, True.intro⟩, True.intro⟩, step71511⟩, step71512⟩, True.intro⟩
  decide +kernel

theorem step71513 : Forces 13 101 10 [1,3,0,0,8,7,0,6,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step71514 : Forces 13 101 10 [1,3,9,0,8,7,0,6,5,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step71515 : Forces 13 101 10 [1,3,0,9,8,7,0,6,5,0,0,2] [] Required := by
  refine priced 9998 [(167,p 0x32c98a48c520c94730939449c834618830c2),(666,p 0x32c98a48c520a92730939439c834618830c2),(1167,p 0x325294)] ?_
  decide +kernel

theorem step71516 : Forces 13 101 10 [1,3,0,0,8,7,9,6,5,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step71517 : Forces 13 101 10 [1,3,0,0,8,7,0,6,5,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step71518 : Forces 13 101 10 [1,3,0,0,8,7,0,6,5,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step33289 : Forces 13 101 9 [1,3,0,0,8,7,0,6,5,0,0,2] [] Required := by
  refine splitGap ?_ step71513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71514⟩, step71515⟩, True.intro⟩, True.intro⟩, step71516⟩, True.intro⟩, True.intro⟩, step71517⟩, step71518⟩, True.intro⟩
  decide +kernel

theorem step33290 : Forces 13 101 9 [1,3,0,0,0,7,8,6,5,0,0,2] [] Required := by
  refine priced 10000 [(230,p 0x659314918a40c51c528c4d334618830c2),(460,p 0x1964c524529044d24418820c2),(574,p 0x1964b52452903cd24418820c2),(345,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step33291 : Forces 13 101 9 [1,3,0,0,0,7,0,6,5,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d231682a49cc44d34518828c2),(1,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step71519 : Forces 13 101 10 [1,3,0,0,0,7,0,6,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step71520 : Forces 13 101 10 [1,3,9,0,0,7,0,6,5,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0x19314914a41324e61e58841842082102),(4167,p 0x52941ce7162108),(1667,p 0x162108),(833,p 0x294a)] ?_
  decide +kernel

theorem step295490 : Forces 13 101 13 [1,3,0,9,0,7,0,6,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step372992 : Forces 13 101 14 [1,3,12,9,0,7,0,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step416060 : Forces 13 101 15 [1,3,12,9,13,7,0,6,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416061 : Forces 13 101 15 [1,3,12,9,13,7,14,6,5,0,8,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step416062 : Forces 13 101 15 [1,3,12,9,13,7,0,6,5,14,8,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step372993 : Forces 13 101 14 [1,3,12,9,13,7,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step416060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416061⟩, True.intro⟩, True.intro⟩, step416062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372994 : Forces 13 101 14 [1,3,12,9,0,7,13,6,5,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step372995 : Forces 13 101 14 [1,3,12,9,0,7,0,6,5,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step295491 : Forces 13 101 13 [1,3,12,9,0,7,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step372992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372993⟩, True.intro⟩, step372994⟩, True.intro⟩, True.intro⟩, step372995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372996 : Forces 13 101 14 [1,3,0,9,12,7,0,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416063 : Forces 13 101 15 [1,3,13,9,12,7,0,6,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416064 : Forces 13 101 15 [1,3,13,9,12,7,14,6,5,0,8,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step416065 : Forces 13 101 15 [1,3,13,9,12,7,0,6,5,14,8,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step372997 : Forces 13 101 14 [1,3,13,9,12,7,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step416063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416064⟩, True.intro⟩, True.intro⟩, step416065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372998 : Forces 13 101 14 [1,3,0,9,12,7,13,6,5,0,8,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step372999 : Forces 13 101 14 [1,3,0,9,12,7,0,6,5,13,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step295492 : Forces 13 101 13 [1,3,0,9,12,7,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step372996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372998⟩, True.intro⟩, True.intro⟩, step372999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373000 : Forces 13 101 14 [1,3,0,9,0,7,12,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step373001 : Forces 13 101 14 [1,3,13,9,0,7,12,6,5,0,8,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step416066 : Forces 13 101 15 [1,3,0,9,13,7,12,6,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416067 : Forces 13 101 15 [1,3,14,9,13,7,12,6,5,0,8,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step416068 : Forces 13 101 15 [1,3,0,9,13,7,12,6,5,14,8,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step373002 : Forces 13 101 14 [1,3,0,9,13,7,12,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step416066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373003 : Forces 13 101 14 [1,3,0,9,0,7,12,6,5,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step295493 : Forces 13 101 13 [1,3,0,9,0,7,12,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step373000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373001⟩, True.intro⟩, step373002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295494 : Forces 13 101 13 [1,3,0,9,0,7,0,6,5,12,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step204575 : Forces 13 101 12 [1,3,0,9,0,7,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step295490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295491⟩, True.intro⟩, step295492⟩, True.intro⟩, step295493⟩, True.intro⟩, True.intro⟩, step295494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129665 : Forces 13 101 11 [1,3,0,9,0,7,0,6,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step204575
  decide +kernel

theorem step71521 : Forces 13 101 10 [1,3,0,9,0,7,0,6,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129665
  decide +kernel

theorem step295495 : Forces 13 101 13 [1,3,0,0,9,7,0,6,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step295496 : Forces 13 101 13 [1,3,12,0,9,7,0,6,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step373004 : Forces 13 101 14 [1,3,0,12,9,7,0,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step373005 : Forces 13 101 14 [1,3,13,12,9,7,0,6,5,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step416069 : Forces 13 101 15 [1,3,0,12,9,7,13,6,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416070 : Forces 13 101 15 [1,3,14,12,9,7,13,6,5,0,8,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step416071 : Forces 13 101 15 [1,3,0,12,9,7,13,6,5,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step373006 : Forces 13 101 14 [1,3,0,12,9,7,13,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step416069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373007 : Forces 13 101 14 [1,3,0,12,9,7,0,6,5,13,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step295497 : Forces 13 101 13 [1,3,0,12,9,7,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step373004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373006⟩, True.intro⟩, True.intro⟩, step373007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373008 : Forces 13 101 14 [1,3,0,0,9,7,12,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step373009 : Forces 13 101 14 [1,3,13,0,9,7,12,6,5,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step416072 : Forces 13 101 15 [1,3,0,13,9,7,12,6,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416073 : Forces 13 101 15 [1,3,14,13,9,7,12,6,5,0,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step416074 : Forces 13 101 15 [1,3,0,13,9,7,12,6,5,14,8,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step373010 : Forces 13 101 14 [1,3,0,13,9,7,12,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step416072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373011 : Forces 13 101 14 [1,3,0,0,9,7,12,6,5,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step295498 : Forces 13 101 13 [1,3,0,0,9,7,12,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step373008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373009⟩, step373010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295499 : Forces 13 101 13 [1,3,0,0,9,7,0,6,5,12,8,2] [] Required := by
  refine priced 7 [(1,p 0x1324e60e728d2c418820c2)] ?_
  decide +kernel

theorem step204576 : Forces 13 101 12 [1,3,0,0,9,7,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step295495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295496⟩, step295497⟩, True.intro⟩, True.intro⟩, step295498⟩, True.intro⟩, True.intro⟩, step295499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129666 : Forces 13 101 11 [1,3,0,0,9,7,0,6,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step204576
  decide +kernel

theorem step71522 : Forces 13 101 10 [1,3,0,0,9,7,0,6,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129666
  decide +kernel

theorem step295500 : Forces 13 101 13 [1,3,0,0,0,7,9,6,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step295501 : Forces 13 101 13 [1,3,12,0,0,7,9,6,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step373012 : Forces 13 101 14 [1,3,0,12,0,7,9,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step373013 : Forces 13 101 14 [1,3,13,12,0,7,9,6,5,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step373014 : Forces 13 101 14 [1,3,0,12,13,7,9,6,5,0,8,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step373015 : Forces 13 101 14 [1,3,0,12,0,7,9,6,5,13,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step295502 : Forces 13 101 13 [1,3,0,12,0,7,9,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step373012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373013⟩, True.intro⟩, step373014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373016 : Forces 13 101 14 [1,3,0,0,12,7,9,6,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step373017 : Forces 13 101 14 [1,3,13,0,12,7,9,6,5,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step416075 : Forces 13 101 15 [1,3,0,13,12,7,9,6,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416076 : Forces 13 101 15 [1,3,14,13,12,7,9,6,5,0,8,2] [] Required := by
  refine collision 2 4 5 9 27 ?_
  decide +kernel

theorem step416077 : Forces 13 101 15 [1,3,0,13,12,7,9,6,5,14,8,2] [] Required := by
  refine collision 5 8 9 11 22 ?_
  decide +kernel

theorem step373018 : Forces 13 101 14 [1,3,0,13,12,7,9,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step416075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373019 : Forces 13 101 14 [1,3,0,0,12,7,9,6,5,13,8,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step295503 : Forces 13 101 13 [1,3,0,0,12,7,9,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step373016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373017⟩, step373018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295504 : Forces 13 101 13 [1,3,0,0,0,7,9,6,5,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step204577 : Forces 13 101 12 [1,3,0,0,0,7,9,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step295500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295501⟩, step295502⟩, step295503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129667 : Forces 13 101 11 [1,3,0,0,0,7,9,6,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step204577
  decide +kernel

theorem step71523 : Forces 13 101 10 [1,3,0,0,0,7,9,6,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129667
  decide +kernel

theorem step71524 : Forces 13 101 10 [1,3,0,0,0,7,0,6,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step33292 : Forces 13 101 9 [1,3,0,0,0,7,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step71519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71520⟩, step71521⟩, step71522⟩, True.intro⟩, step71523⟩, True.intro⟩, True.intro⟩, step71524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14679 : Forces 13 101 8 [1,3,0,0,0,7,0,6,5,0,0,2] [] Required := by
  refine splitGap ?_ step33286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33287⟩, step33288⟩, step33289⟩, True.intro⟩, step33290⟩, True.intro⟩, True.intro⟩, step33291⟩, step33292⟩, True.intro⟩
  decide +kernel

end Pure13L101
