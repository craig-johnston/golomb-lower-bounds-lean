import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62936 : Forces 13 101 10 [1,3,0,8,0,0,0,0,6,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step62937 : Forces 13 101 10 [1,3,9,8,0,0,0,0,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x3262925d34cf18a40a51852882942),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step116586 : Forces 13 101 11 [1,3,0,8,9,0,0,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step116587 : Forces 13 101 11 [1,3,10,8,9,0,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step186034 : Forces 13 101 12 [1,3,0,8,9,10,0,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step186035 : Forces 13 101 12 [1,3,11,8,9,10,0,0,6,0,2,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step274468 : Forces 13 101 13 [1,3,0,8,9,10,11,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step274469 : Forces 13 101 13 [1,3,12,8,9,10,11,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step360803 : Forces 13 101 14 [1,3,0,8,9,10,11,12,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360804 : Forces 13 101 14 [1,3,13,8,9,10,11,12,6,0,2,5] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step360805 : Forces 13 101 14 [1,3,0,8,9,10,11,12,6,13,2,5] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step274470 : Forces 13 101 13 [1,3,0,8,9,10,11,12,6,0,2,5] [] Required := by
  refine splitGap ?_ step360803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274471 : Forces 13 101 13 [1,3,0,8,9,10,11,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186036 : Forces 13 101 12 [1,3,0,8,9,10,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274470⟩, True.intro⟩, step274471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186037 : Forces 13 101 12 [1,3,0,8,9,10,0,11,6,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step186038 : Forces 13 101 12 [1,3,0,8,9,10,0,0,6,11,2,5] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step116588 : Forces 13 101 11 [1,3,0,8,9,10,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186036⟩, step186037⟩, True.intro⟩, step186038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186039 : Forces 13 101 12 [1,3,0,8,9,0,10,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step186040 : Forces 13 101 12 [1,3,11,8,9,0,10,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step274472 : Forces 13 101 13 [1,3,0,8,9,11,10,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step274473 : Forces 13 101 13 [1,3,12,8,9,11,10,0,6,0,2,5] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step274474 : Forces 13 101 13 [1,3,0,8,9,11,10,12,6,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step274475 : Forces 13 101 13 [1,3,0,8,9,11,10,0,6,12,2,5] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step186041 : Forces 13 101 12 [1,3,0,8,9,11,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274474⟩, True.intro⟩, step274475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186042 : Forces 13 101 12 [1,3,0,8,9,0,10,11,6,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step186043 : Forces 13 101 12 [1,3,0,8,9,0,10,0,6,11,2,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step116589 : Forces 13 101 11 [1,3,0,8,9,0,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186040⟩, True.intro⟩, True.intro⟩, step186041⟩, True.intro⟩, step186042⟩, True.intro⟩, step186043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186044 : Forces 13 101 12 [1,3,0,8,9,0,0,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step186045 : Forces 13 101 12 [1,3,11,8,9,0,0,10,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step274476 : Forces 13 101 13 [1,3,0,8,9,11,0,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274477 : Forces 13 101 13 [1,3,12,8,9,11,0,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274478 : Forces 13 101 13 [1,3,0,8,9,11,12,10,6,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step274479 : Forces 13 101 13 [1,3,0,8,9,11,0,10,6,12,2,5] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step186046 : Forces 13 101 12 [1,3,0,8,9,11,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274478⟩, True.intro⟩, True.intro⟩, step274479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274480 : Forces 13 101 13 [1,3,0,8,9,0,11,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274481 : Forces 13 101 13 [1,3,12,8,9,0,11,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274482 : Forces 13 101 13 [1,3,0,8,9,12,11,10,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step274483 : Forces 13 101 13 [1,3,0,8,9,0,11,10,6,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step186047 : Forces 13 101 12 [1,3,0,8,9,0,11,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274481⟩, True.intro⟩, True.intro⟩, step274482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186048 : Forces 13 101 12 [1,3,0,8,9,0,0,10,6,11,2,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step116590 : Forces 13 101 11 [1,3,0,8,9,0,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step186044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186045⟩, True.intro⟩, True.intro⟩, step186046⟩, step186047⟩, True.intro⟩, True.intro⟩, step186048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116591 : Forces 13 101 11 [1,3,0,8,9,0,0,0,6,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step62938 : Forces 13 101 10 [1,3,0,8,9,0,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116587⟩, True.intro⟩, True.intro⟩, step116588⟩, step116589⟩, step116590⟩, True.intro⟩, step116591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116592 : Forces 13 101 11 [1,3,0,8,0,9,0,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116593 : Forces 13 101 11 [1,3,10,8,0,9,0,0,6,0,2,5] [] Required := by
  refine priced 10002 [(1053,p 0x1931492a990730f18a40a51852882942),(526,p 0x325a924d31ce61a2948),(1579,p 0x2239ce)] ?_
  decide +kernel

theorem step186049 : Forces 13 101 12 [1,3,0,8,10,9,0,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step186050 : Forces 13 101 12 [1,3,11,8,10,9,0,0,6,0,2,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step274484 : Forces 13 101 13 [1,3,0,8,10,9,11,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step274485 : Forces 13 101 13 [1,3,12,8,10,9,11,0,6,0,2,5] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step274486 : Forces 13 101 13 [1,3,0,8,10,9,11,12,6,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step274487 : Forces 13 101 13 [1,3,0,8,10,9,11,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186051 : Forces 13 101 12 [1,3,0,8,10,9,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274486⟩, True.intro⟩, step274487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274488 : Forces 13 101 13 [1,3,0,8,10,9,0,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274489 : Forces 13 101 13 [1,3,12,8,10,9,0,11,6,0,2,5] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step360806 : Forces 13 101 14 [1,3,0,8,10,9,12,11,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360807 : Forces 13 101 14 [1,3,13,8,10,9,12,11,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360808 : Forces 13 101 14 [1,3,0,8,10,9,12,11,6,13,2,5] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step274490 : Forces 13 101 13 [1,3,0,8,10,9,12,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step360806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274491 : Forces 13 101 13 [1,3,0,8,10,9,0,11,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186052 : Forces 13 101 12 [1,3,0,8,10,9,0,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step274488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274490⟩, True.intro⟩, True.intro⟩, step274491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186053 : Forces 13 101 12 [1,3,0,8,10,9,0,0,6,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116594 : Forces 13 101 11 [1,3,0,8,10,9,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186051⟩, step186052⟩, True.intro⟩, step186053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186054 : Forces 13 101 12 [1,3,0,8,0,9,10,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step186055 : Forces 13 101 12 [1,3,11,8,0,9,10,0,6,0,2,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step186056 : Forces 13 101 12 [1,3,0,8,11,9,10,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step274492 : Forces 13 101 13 [1,3,0,8,0,9,10,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step360809 : Forces 13 101 14 [1,3,12,8,0,9,10,11,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step360810 : Forces 13 101 14 [1,3,12,8,13,9,10,11,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step360811 : Forces 13 101 14 [1,3,12,8,0,9,10,11,6,13,2,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step274493 : Forces 13 101 13 [1,3,12,8,0,9,10,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step360809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274494 : Forces 13 101 13 [1,3,0,8,12,9,10,11,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step274495 : Forces 13 101 13 [1,3,0,8,0,9,10,11,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186057 : Forces 13 101 12 [1,3,0,8,0,9,10,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step274492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274493⟩, True.intro⟩, step274494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186058 : Forces 13 101 12 [1,3,0,8,0,9,10,0,6,11,2,5] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step116595 : Forces 13 101 11 [1,3,0,8,0,9,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186055⟩, True.intro⟩, step186056⟩, True.intro⟩, True.intro⟩, step186057⟩, True.intro⟩, step186058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186059 : Forces 13 101 12 [1,3,0,8,0,9,0,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186060 : Forces 13 101 12 [1,3,11,8,0,9,0,10,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0xc98a48b520992730f18a40a51852882942)] ?_
  decide +kernel

theorem step274496 : Forces 13 101 13 [1,3,0,8,11,9,0,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274497 : Forces 13 101 13 [1,3,12,8,11,9,0,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274498 : Forces 13 101 13 [1,3,0,8,11,9,12,10,6,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step274499 : Forces 13 101 13 [1,3,0,8,11,9,0,10,6,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step186061 : Forces 13 101 12 [1,3,0,8,11,9,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274498⟩, True.intro⟩, True.intro⟩, step274499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274500 : Forces 13 101 13 [1,3,0,8,0,9,11,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274501 : Forces 13 101 13 [1,3,12,8,0,9,11,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274502 : Forces 13 101 13 [1,3,0,8,12,9,11,10,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step274503 : Forces 13 101 13 [1,3,0,8,0,9,11,10,6,12,2,5] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step186062 : Forces 13 101 12 [1,3,0,8,0,9,11,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274501⟩, True.intro⟩, step274502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186063 : Forces 13 101 12 [1,3,0,8,0,9,0,10,6,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116596 : Forces 13 101 11 [1,3,0,8,0,9,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step186059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186060⟩, True.intro⟩, step186061⟩, True.intro⟩, step186062⟩, True.intro⟩, True.intro⟩, step186063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116597 : Forces 13 101 11 [1,3,0,8,0,9,0,0,6,10,2,5] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e314824418820c2),(834,p 0x4d11ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step62939 : Forces 13 101 10 [1,3,0,8,0,9,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116593⟩, True.intro⟩, step116594⟩, True.intro⟩, step116595⟩, step116596⟩, True.intro⟩, step116597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116598 : Forces 13 101 11 [1,3,0,8,0,0,9,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step116599 : Forces 13 101 11 [1,3,10,8,0,0,9,0,6,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x64b52499283913c62902946),(1,p 0x325a924c941c79a2948),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step186064 : Forces 13 101 12 [1,3,0,8,10,0,9,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step186065 : Forces 13 101 12 [1,3,11,8,10,0,9,0,6,0,2,5] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step274504 : Forces 13 101 13 [1,3,0,8,10,11,9,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step274505 : Forces 13 101 13 [1,3,12,8,10,11,9,0,6,0,2,5] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step274506 : Forces 13 101 13 [1,3,0,8,10,11,9,12,6,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step274507 : Forces 13 101 13 [1,3,0,8,10,11,9,0,6,12,2,5] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step186066 : Forces 13 101 12 [1,3,0,8,10,11,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274506⟩, True.intro⟩, step274507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274508 : Forces 13 101 13 [1,3,0,8,10,0,9,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274509 : Forces 13 101 13 [1,3,12,8,10,0,9,11,6,0,2,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step360812 : Forces 13 101 14 [1,3,0,8,10,12,9,11,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360813 : Forces 13 101 14 [1,3,13,8,10,12,9,11,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360814 : Forces 13 101 14 [1,3,0,8,10,12,9,11,6,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step274510 : Forces 13 101 13 [1,3,0,8,10,12,9,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step360812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274511 : Forces 13 101 13 [1,3,0,8,10,0,9,11,6,12,2,5] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step186067 : Forces 13 101 12 [1,3,0,8,10,0,9,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step274508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274509⟩, True.intro⟩, True.intro⟩, step274510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186068 : Forces 13 101 12 [1,3,0,8,10,0,9,0,6,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116600 : Forces 13 101 11 [1,3,0,8,10,0,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186065⟩, True.intro⟩, True.intro⟩, step186066⟩, True.intro⟩, step186067⟩, True.intro⟩, step186068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186069 : Forces 13 101 12 [1,3,0,8,0,10,9,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step186070 : Forces 13 101 12 [1,3,11,8,0,10,9,0,6,0,2,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step186071 : Forces 13 101 12 [1,3,0,8,11,10,9,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step274512 : Forces 13 101 13 [1,3,0,8,0,10,9,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274513 : Forces 13 101 13 [1,3,12,8,0,10,9,11,6,0,2,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step274514 : Forces 13 101 13 [1,3,0,8,12,10,9,11,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step274515 : Forces 13 101 13 [1,3,0,8,0,10,9,11,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186072 : Forces 13 101 12 [1,3,0,8,0,10,9,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step274512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274513⟩, True.intro⟩, step274514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186073 : Forces 13 101 12 [1,3,0,8,0,10,9,0,6,11,2,5] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step116601 : Forces 13 101 11 [1,3,0,8,0,10,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186070⟩, True.intro⟩, step186071⟩, True.intro⟩, True.intro⟩, step186072⟩, True.intro⟩, step186073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186074 : Forces 13 101 12 [1,3,0,8,0,0,9,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step186075 : Forces 13 101 12 [1,3,11,8,0,0,9,10,6,0,2,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step186076 : Forces 13 101 12 [1,3,0,8,11,0,9,10,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step274516 : Forces 13 101 13 [1,3,0,8,0,11,9,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274517 : Forces 13 101 13 [1,3,12,8,0,11,9,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274518 : Forces 13 101 13 [1,3,0,8,12,11,9,10,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step274519 : Forces 13 101 13 [1,3,0,8,0,11,9,10,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step186077 : Forces 13 101 12 [1,3,0,8,0,11,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274517⟩, True.intro⟩, step274518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186078 : Forces 13 101 12 [1,3,0,8,0,0,9,10,6,11,2,5] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step116602 : Forces 13 101 11 [1,3,0,8,0,0,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step186074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186075⟩, True.intro⟩, step186076⟩, step186077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116603 : Forces 13 101 11 [1,3,0,8,0,0,9,0,6,10,2,5] [] Required := by
  refine priced 10 [(1,p 0x5c941c89e314824418820c2),(1,p 0x4c841c79a294824318818c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step62940 : Forces 13 101 10 [1,3,0,8,0,0,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116599⟩, True.intro⟩, step116600⟩, step116601⟩, True.intro⟩, step116602⟩, True.intro⟩, step116603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116604 : Forces 13 101 11 [1,3,0,8,0,0,0,9,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step116605 : Forces 13 101 11 [1,3,10,8,0,0,0,9,6,0,2,5] [] Required := by
  refine priced 10001 [(667,p 0x19314918a4134cf18a40a51852882942),(666,p 0x1931492679a2948),(2667,p 0x79a294a)] ?_
  decide +kernel

theorem step186079 : Forces 13 101 12 [1,3,0,8,10,0,0,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step186080 : Forces 13 101 12 [1,3,11,8,10,0,0,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274520 : Forces 13 101 13 [1,3,0,8,10,11,0,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274521 : Forces 13 101 13 [1,3,12,8,10,11,0,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274522 : Forces 13 101 13 [1,3,0,8,10,11,12,9,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step274523 : Forces 13 101 13 [1,3,0,8,10,11,0,9,6,12,2,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step186081 : Forces 13 101 12 [1,3,0,8,10,11,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274522⟩, True.intro⟩, True.intro⟩, step274523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274524 : Forces 13 101 13 [1,3,0,8,10,0,11,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274525 : Forces 13 101 13 [1,3,12,8,10,0,11,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360815 : Forces 13 101 14 [1,3,0,8,10,12,11,9,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360816 : Forces 13 101 14 [1,3,13,8,10,12,11,9,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a90)] ?_
  decide +kernel

theorem step360817 : Forces 13 101 14 [1,3,0,8,10,12,11,9,6,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step274526 : Forces 13 101 13 [1,3,0,8,10,12,11,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step360815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274527 : Forces 13 101 13 [1,3,0,8,10,0,11,9,6,12,2,5] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step186082 : Forces 13 101 12 [1,3,0,8,10,0,11,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274525⟩, True.intro⟩, True.intro⟩, step274526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186083 : Forces 13 101 12 [1,3,0,8,10,0,0,9,6,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116606 : Forces 13 101 11 [1,3,0,8,10,0,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186080⟩, True.intro⟩, True.intro⟩, step186081⟩, step186082⟩, True.intro⟩, True.intro⟩, step186083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186084 : Forces 13 101 12 [1,3,0,8,0,10,0,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186085 : Forces 13 101 12 [1,3,11,8,0,10,0,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274528 : Forces 13 101 13 [1,3,0,8,11,10,0,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274529 : Forces 13 101 13 [1,3,12,8,11,10,0,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274530 : Forces 13 101 13 [1,3,0,8,11,10,12,9,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step274531 : Forces 13 101 13 [1,3,0,8,11,10,0,9,6,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step186086 : Forces 13 101 12 [1,3,0,8,11,10,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274530⟩, True.intro⟩, True.intro⟩, step274531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274532 : Forces 13 101 13 [1,3,0,8,0,10,11,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274533 : Forces 13 101 13 [1,3,12,8,0,10,11,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274534 : Forces 13 101 13 [1,3,0,8,12,10,11,9,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step274535 : Forces 13 101 13 [1,3,0,8,0,10,11,9,6,12,2,5] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step186087 : Forces 13 101 12 [1,3,0,8,0,10,11,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274533⟩, True.intro⟩, step274534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186088 : Forces 13 101 12 [1,3,0,8,0,10,0,9,6,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116607 : Forces 13 101 11 [1,3,0,8,0,10,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186085⟩, True.intro⟩, step186086⟩, True.intro⟩, step186087⟩, True.intro⟩, True.intro⟩, step186088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186089 : Forces 13 101 12 [1,3,0,8,0,0,10,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step186090 : Forces 13 101 12 [1,3,11,8,0,0,10,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step186091 : Forces 13 101 12 [1,3,0,8,11,0,10,9,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step274536 : Forces 13 101 13 [1,3,0,8,0,11,10,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274537 : Forces 13 101 13 [1,3,12,8,0,11,10,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360818 : Forces 13 101 14 [1,3,0,8,12,11,10,9,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360819 : Forces 13 101 14 [1,3,13,8,12,11,10,9,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step360820 : Forces 13 101 14 [1,3,0,8,12,11,10,9,6,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274538 : Forces 13 101 13 [1,3,0,8,12,11,10,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step360818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274539 : Forces 13 101 13 [1,3,0,8,0,11,10,9,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step186092 : Forces 13 101 12 [1,3,0,8,0,11,10,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274537⟩, True.intro⟩, step274538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186093 : Forces 13 101 12 [1,3,0,8,0,0,10,9,6,11,2,5] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step116608 : Forces 13 101 11 [1,3,0,8,0,0,10,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186090⟩, True.intro⟩, step186091⟩, step186092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116609 : Forces 13 101 11 [1,3,0,8,0,0,0,9,6,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step62941 : Forces 13 101 10 [1,3,0,8,0,0,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step116604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116605⟩, True.intro⟩, step116606⟩, step116607⟩, step116608⟩, True.intro⟩, True.intro⟩, step116609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62942 : Forces 13 101 10 [1,3,0,8,0,0,0,0,6,9,2,5] [] Required := by
  refine priced 10002 [(417,p 0xba679a314824418820c2),(833,p 0x9a279a314824418820c2),(417,p 0x9a279a294824418820c2),(3750,p 0x2279a294a)] ?_
  decide +kernel

theorem step29534 : Forces 13 101 9 [1,3,0,8,0,0,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step62936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62937⟩, True.intro⟩, step62938⟩, step62939⟩, step62940⟩, step62941⟩, True.intro⟩, step62942⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
