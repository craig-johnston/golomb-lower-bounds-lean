import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40203 : Forces 13 101 9 [1,5,0,4,0,0,0,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step40204 : Forces 13 101 9 [1,5,8,4,0,0,0,0,3,0,7,2] [] Required := by
  refine priced 10002 [(980,p 0x3262925534cf18a40a51852882942),(196,p 0xc98a4954d13c62902946),(197,p 0x64c5249a67962948),(294,p 0x54a5249a67962948)] ?_
  decide +kernel

theorem step144619 : Forces 13 101 11 [1,5,0,4,8,0,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step144620 : Forces 13 101 11 [1,5,10,4,8,0,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step223036 : Forces 13 101 12 [1,5,0,4,8,10,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223037 : Forces 13 101 12 [1,5,11,4,8,10,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step386130 : Forces 13 101 14 [1,5,0,4,8,10,11,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386131 : Forces 13 101 14 [1,5,13,4,8,10,11,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step386132 : Forces 13 101 14 [1,5,0,4,8,10,11,13,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step386133 : Forces 13 101 14 [1,5,0,4,8,10,11,0,3,13,7,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step316557 : Forces 13 101 13 [1,5,0,4,8,10,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386132⟩, True.intro⟩, step386133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223038 : Forces 13 101 12 [1,5,0,4,8,10,11,0,3,0,7,2] [] Required := by
  refine advance 3 5 ?_ step316557
  decide +kernel

theorem step223039 : Forces 13 101 12 [1,5,0,4,8,10,0,11,3,0,7,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520a92730939441c834518828c2),(667,p 0xc98a48c520992730839439c834518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step223040 : Forces 13 101 12 [1,5,0,4,8,10,0,0,3,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step144621 : Forces 13 101 11 [1,5,0,4,8,10,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223038⟩, step223039⟩, True.intro⟩, step223040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223041 : Forces 13 101 12 [1,5,0,4,8,0,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223042 : Forces 13 101 12 [1,5,11,4,8,0,10,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step386134 : Forces 13 101 14 [1,5,0,4,8,11,10,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386135 : Forces 13 101 14 [1,5,13,4,8,11,10,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step386136 : Forces 13 101 14 [1,5,0,4,8,11,10,13,3,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step386137 : Forces 13 101 14 [1,5,0,4,8,11,10,0,3,13,7,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step316558 : Forces 13 101 13 [1,5,0,4,8,11,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386136⟩, True.intro⟩, step386137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223043 : Forces 13 101 12 [1,5,0,4,8,11,10,0,3,0,7,2] [] Required := by
  refine advance 3 5 ?_ step316558
  decide +kernel

theorem step223044 : Forces 13 101 12 [1,5,0,4,8,0,10,11,3,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step223045 : Forces 13 101 12 [1,5,0,4,8,0,10,0,3,11,7,2] [] Required := by
  refine priced 25 [(2,p 0x32520e4c731439882c518828c2),(1,p 0x2a4a0e3c731431882c418820c2)] ?_
  decide +kernel

theorem step144622 : Forces 13 101 11 [1,5,0,4,8,0,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223042⟩, True.intro⟩, True.intro⟩, step223043⟩, True.intro⟩, step223044⟩, True.intro⟩, step223045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144623 : Forces 13 101 11 [1,5,0,4,8,0,0,10,3,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step144624 : Forces 13 101 11 [1,5,0,4,8,0,0,0,3,10,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x5d33c731431882c418820c2),(1428,p 0x89e318c),(1429,p 0x1e318c)] ?_
  decide +kernel

theorem step83646 : Forces 13 101 10 [1,5,0,4,8,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144620⟩, True.intro⟩, True.intro⟩, step144621⟩, step144622⟩, step144623⟩, True.intro⟩, step144624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40205 : Forces 13 101 9 [1,5,0,4,8,0,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83646
  decide +kernel

theorem step144625 : Forces 13 101 11 [1,5,0,4,0,8,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step144626 : Forces 13 101 11 [1,5,10,4,0,8,0,0,3,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x1931492a992730f18a40c51852882942),(2,p 0x64c524aa649cc3c62903146),(2,p 0x64c5249a649cc3462902946)] ?_
  decide +kernel

theorem step223046 : Forces 13 101 12 [1,5,0,4,10,8,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223047 : Forces 13 101 12 [1,5,11,4,10,8,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step316559 : Forces 13 101 13 [1,5,0,4,10,8,11,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316560 : Forces 13 101 13 [1,5,12,4,10,8,11,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step316561 : Forces 13 101 13 [1,5,0,4,10,8,11,12,3,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step316562 : Forces 13 101 13 [1,5,0,4,10,8,11,0,3,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step223048 : Forces 13 101 12 [1,5,0,4,10,8,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316561⟩, True.intro⟩, step316562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223049 : Forces 13 101 12 [1,5,0,4,10,8,0,11,3,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223050 : Forces 13 101 12 [1,5,0,4,10,8,0,0,3,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step144627 : Forces 13 101 11 [1,5,0,4,10,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223048⟩, step223049⟩, True.intro⟩, step223050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223051 : Forces 13 101 12 [1,5,0,4,0,8,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step223052 : Forces 13 101 12 [1,5,11,4,0,8,10,0,3,0,7,2] [] Required := by
  refine priced 10003 [(571,p 0xc98a495250712830f1ca40c51852882942),(858,p 0x32629254941c4a0c3462902946)] ?_
  decide +kernel

theorem step316563 : Forces 13 101 13 [1,5,0,4,11,8,10,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316564 : Forces 13 101 13 [1,5,12,4,11,8,10,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step316565 : Forces 13 101 13 [1,5,0,4,11,8,10,12,3,0,7,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step316566 : Forces 13 101 13 [1,5,0,4,11,8,10,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step223053 : Forces 13 101 12 [1,5,0,4,11,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316565⟩, True.intro⟩, step316566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316567 : Forces 13 101 13 [1,5,0,4,0,8,10,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316568 : Forces 13 101 13 [1,5,12,4,0,8,10,11,3,0,7,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step316569 : Forces 13 101 13 [1,5,0,4,12,8,10,11,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step316570 : Forces 13 101 13 [1,5,0,4,0,8,10,11,3,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step223054 : Forces 13 101 12 [1,5,0,4,0,8,10,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step316567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316568⟩, True.intro⟩, step316569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223055 : Forces 13 101 12 [1,5,0,4,0,8,10,0,3,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step144628 : Forces 13 101 11 [1,5,0,4,0,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223052⟩, True.intro⟩, step223053⟩, True.intro⟩, True.intro⟩, step223054⟩, True.intro⟩, step223055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223056 : Forces 13 101 12 [1,5,0,4,0,8,0,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step223057 : Forces 13 101 12 [1,5,11,4,0,8,0,10,3,0,7,2] [] Required := by
  refine priced 25 [(2,p 0xc98a48c520992730f1ca40c51852882942),(1,p 0x32629229482649cc3462902946),(3,p 0x39ce)] ?_
  decide +kernel

theorem step223058 : Forces 13 101 12 [1,5,0,4,11,8,0,10,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step316571 : Forces 13 101 13 [1,5,0,4,0,8,11,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316572 : Forces 13 101 13 [1,5,12,4,0,8,11,10,3,0,7,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step316573 : Forces 13 101 13 [1,5,0,4,12,8,11,10,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step316574 : Forces 13 101 13 [1,5,0,4,0,8,11,10,3,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step223059 : Forces 13 101 12 [1,5,0,4,0,8,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step316571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316572⟩, True.intro⟩, step316573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223060 : Forces 13 101 12 [1,5,0,4,0,8,0,10,3,11,7,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step144629 : Forces 13 101 11 [1,5,0,4,0,8,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step223056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223057⟩, True.intro⟩, step223058⟩, True.intro⟩, step223059⟩, True.intro⟩, True.intro⟩, step223060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144630 : Forces 13 101 11 [1,5,0,4,0,8,0,0,3,10,7,2] [] Required := by
  refine priced 10000 [(526,p 0x65324e61e39482c418820c2),(1053,p 0x5531ce61e314824418820c2),(526,p 0x739c294a)] ?_
  decide +kernel

theorem step83647 : Forces 13 101 10 [1,5,0,4,0,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144626⟩, True.intro⟩, step144627⟩, True.intro⟩, step144628⟩, step144629⟩, True.intro⟩, step144630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40206 : Forces 13 101 9 [1,5,0,4,0,8,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83647
  decide +kernel

theorem step144631 : Forces 13 101 11 [1,5,0,4,0,0,8,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step144632 : Forces 13 101 11 [1,5,10,4,0,0,8,0,3,0,7,2] [] Required := by
  refine priced 9998 [(1034,p 0x1931492a4a0e4cf18a40a51852882942),(345,p 0x325a924c941c79a2948),(345,p 0x2e52924c941c7962948)] ?_
  decide +kernel

theorem step223061 : Forces 13 101 12 [1,5,0,4,10,0,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223062 : Forces 13 101 12 [1,5,11,4,10,0,8,0,3,0,7,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step316575 : Forces 13 101 13 [1,5,0,4,10,11,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316576 : Forces 13 101 13 [1,5,12,4,10,11,8,0,3,0,7,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step316577 : Forces 13 101 13 [1,5,0,4,10,11,8,12,3,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step316578 : Forces 13 101 13 [1,5,0,4,10,11,8,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step223063 : Forces 13 101 12 [1,5,0,4,10,11,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316577⟩, True.intro⟩, step316578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223064 : Forces 13 101 12 [1,5,0,4,10,0,8,11,3,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223065 : Forces 13 101 12 [1,5,0,4,10,0,8,0,3,11,7,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step144633 : Forces 13 101 11 [1,5,0,4,10,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223062⟩, True.intro⟩, True.intro⟩, step223063⟩, True.intro⟩, step223064⟩, True.intro⟩, step223065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223066 : Forces 13 101 12 [1,5,0,4,0,10,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step223067 : Forces 13 101 12 [1,5,11,4,0,10,8,0,3,0,7,2] [] Required := by
  refine priced 10003 [(357,p 0xc98a495250712830f1ca40c51852882942),(1072,p 0x32629254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step316579 : Forces 13 101 13 [1,5,0,4,11,10,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316580 : Forces 13 101 13 [1,5,12,4,11,10,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step316581 : Forces 13 101 13 [1,5,0,4,11,10,8,12,3,0,7,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step316582 : Forces 13 101 13 [1,5,0,4,11,10,8,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step223068 : Forces 13 101 12 [1,5,0,4,11,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316581⟩, True.intro⟩, step316582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316583 : Forces 13 101 13 [1,5,0,4,0,10,8,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316584 : Forces 13 101 13 [1,5,12,4,0,10,8,11,3,0,7,2] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step316585 : Forces 13 101 13 [1,5,0,4,12,10,8,11,3,0,7,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step316586 : Forces 13 101 13 [1,5,0,4,0,10,8,11,3,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step223069 : Forces 13 101 12 [1,5,0,4,0,10,8,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step316583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316584⟩, True.intro⟩, step316585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223070 : Forces 13 101 12 [1,5,0,4,0,10,8,0,3,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step144634 : Forces 13 101 11 [1,5,0,4,0,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223067⟩, True.intro⟩, step223068⟩, True.intro⟩, True.intro⟩, step223069⟩, True.intro⟩, step223070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223071 : Forces 13 101 12 [1,5,0,4,0,0,8,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step223072 : Forces 13 101 12 [1,5,11,4,0,0,8,10,3,0,7,2] [] Required := by
  refine collision 0 4 6 9 21 ?_
  decide +kernel

theorem step223073 : Forces 13 101 12 [1,5,0,4,11,0,8,10,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c8314398834518828c2)] ?_
  decide +kernel

theorem step316587 : Forces 13 101 13 [1,5,0,4,0,11,8,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316588 : Forces 13 101 13 [1,5,12,4,0,11,8,10,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step316589 : Forces 13 101 13 [1,5,0,4,12,11,8,10,3,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step316590 : Forces 13 101 13 [1,5,0,4,0,11,8,10,3,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step223074 : Forces 13 101 12 [1,5,0,4,0,11,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step316587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316588⟩, True.intro⟩, step316589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223075 : Forces 13 101 12 [1,5,0,4,0,0,8,10,3,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step144635 : Forces 13 101 11 [1,5,0,4,0,0,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step223071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223072⟩, True.intro⟩, step223073⟩, step223074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144636 : Forces 13 101 11 [1,5,0,4,0,0,8,0,3,10,7,2] [] Required := by
  refine priced 10000 [(667,p 0x64a41c99e39482c518828c2),(666,p 0x54941c79e314824418820c2),(667,p 0x1a294a)] ?_
  decide +kernel

theorem step83648 : Forces 13 101 10 [1,5,0,4,0,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144632⟩, True.intro⟩, step144633⟩, step144634⟩, True.intro⟩, step144635⟩, True.intro⟩, step144636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40207 : Forces 13 101 9 [1,5,0,4,0,0,8,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83648
  decide +kernel

theorem step144637 : Forces 13 101 11 [1,5,0,4,0,0,0,8,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step144638 : Forces 13 101 11 [1,5,10,4,0,0,0,8,3,0,7,2] [] Required := by
  refine priced 25 [(2,p 0x19314918a4134cf18a40a51852882942),(1,p 0x32629229482689a2948),(6,p 0x79a294a)] ?_
  decide +kernel

theorem step144639 : Forces 13 101 11 [1,5,0,4,10,0,0,8,3,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c9314398834518828c2),(527,p 0x19314918a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step316591 : Forces 13 101 13 [1,5,0,4,0,10,0,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step316592 : Forces 13 101 13 [1,5,12,4,0,10,0,8,3,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730f1ca40c51852882942),(555,p 0xc98a48c520992730f18a40a51852882942)] ?_
  decide +kernel

theorem step316593 : Forces 13 101 13 [1,5,0,4,12,10,0,8,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step386138 : Forces 13 101 14 [1,5,0,4,0,10,12,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step386139 : Forces 13 101 14 [1,5,13,4,0,10,12,8,3,0,7,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step386140 : Forces 13 101 14 [1,5,0,4,13,10,12,8,3,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step386141 : Forces 13 101 14 [1,5,0,4,0,10,12,8,3,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step316594 : Forces 13 101 13 [1,5,0,4,0,10,12,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step386138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386139⟩, True.intro⟩, step386140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316595 : Forces 13 101 13 [1,5,0,4,0,10,0,8,3,12,7,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step223076 : Forces 13 101 12 [1,5,0,4,0,10,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step316591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316592⟩, True.intro⟩, step316593⟩, True.intro⟩, step316594⟩, True.intro⟩, True.intro⟩, step316595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144640 : Forces 13 101 11 [1,5,0,4,0,10,0,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step223076
  decide +kernel

theorem step316596 : Forces 13 101 13 [1,5,0,4,0,0,10,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step316597 : Forces 13 101 13 [1,5,12,4,0,0,10,8,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step316598 : Forces 13 101 13 [1,5,0,4,12,0,10,8,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c8314398834518828c2)] ?_
  decide +kernel

theorem step386142 : Forces 13 101 14 [1,5,0,4,0,12,10,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step386143 : Forces 13 101 14 [1,5,13,4,0,12,10,8,3,0,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step386144 : Forces 13 101 14 [1,5,0,4,13,12,10,8,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step386145 : Forces 13 101 14 [1,5,0,4,0,12,10,8,3,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step316599 : Forces 13 101 13 [1,5,0,4,0,12,10,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step386142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386143⟩, True.intro⟩, step386144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316600 : Forces 13 101 13 [1,5,0,4,0,0,10,8,3,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step223077 : Forces 13 101 12 [1,5,0,4,0,0,10,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step316596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316597⟩, True.intro⟩, step316598⟩, step316599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144641 : Forces 13 101 11 [1,5,0,4,0,0,10,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step223077
  decide +kernel

theorem step144642 : Forces 13 101 11 [1,5,0,4,0,0,0,8,3,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step83649 : Forces 13 101 10 [1,5,0,4,0,0,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step144637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144638⟩, True.intro⟩, step144639⟩, step144640⟩, step144641⟩, True.intro⟩, True.intro⟩, step144642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40208 : Forces 13 101 9 [1,5,0,4,0,0,0,8,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83649
  decide +kernel

theorem step40209 : Forces 13 101 9 [1,5,0,4,0,0,0,0,3,8,7,2] [] Required := by
  refine priced 20 [(1,p 0xcaa99e39482c418820c2),(1,p 0xca679e31482c418820c2),(1,p 0xa9e79a314824418820c2),(3,p 0x79a294a)] ?_
  decide +kernel

theorem step18135 : Forces 13 101 8 [1,5,0,4,0,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40204⟩, True.intro⟩, step40205⟩, step40206⟩, step40207⟩, step40208⟩, True.intro⟩, step40209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3201 : Forces 13 101 6 [1,0,5,4,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 5001 [(9,p 0x1964c524ca699e394818a3162882),(262,p 0x1964c524aa699e394818a3162882),(9,p 0x1964c524aa699a314818a3162882),(27,p 0x1964c524aa699a314814a3162882),(379,p 0x1964c524aa699a314814a3122082),(18,p 0x1964c5249a6796294814a3122082),(9,p 0x1964c5249a6696294814a3122082),(18,p 0x64a5289a6696294814a3122082)] ?_
  decide +kernel

theorem step3202 : Forces 13 101 6 [1,0,0,4,5,0,0,0,3,0,0,2] [] Required := by
  refine priced 73 [(1,p 0x1964c524caa99262883106962882),(5,p 0x1964c524ca699062873105962882),(2,p 0x1964c524aa678e62873105962882),(4,p 0xc94a50f18c60a1082)] ?_
  decide +kernel

theorem step3203 : Forces 13 101 6 [1,0,0,4,0,5,0,0,3,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0x1964c524ca649cc3c72906962882),(416,p 0x1964c524ba649cc3c72905922082),(417,p 0x1964c524aa649cc3c72905922082),(417,p 0x316b0a1082),(416,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step3204 : Forces 13 101 6 [1,0,0,4,0,0,5,0,3,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0x1964c524c9483933c72905962882),(208,p 0x1964c524a9283933c72905962882),(625,p 0x1964c524a9283933c72905922082),(625,p 0x316b0a1082)] ?_
  decide +kernel

theorem step3205 : Forces 13 101 6 [1,0,0,4,0,0,0,5,3,0,0,2] [] Required := by
  refine priced 5001 [(22,p 0x1964c52462906554c82906962882),(403,p 0x1964c52462905534472906962882),(15,p 0x1964c52462904d33462904922082),(110,p 0x1964a52452904d12c52904922082),(264,p 0x62d618c60a1082)] ?_
  decide +kernel

theorem step3206 : Forces 13 101 6 [1,0,0,4,0,0,0,0,3,5,0,2] [] Required := by
  refine priced 9999 [(81,p 0x19316a18b4995533c72905962882),(488,p 0x19316a18b4995533c72905922082),(732,p 0x19316a18b4954cf3c72905922082),(81,p 0x19316a18b4954cf3462905922082),(81,p 0x19316a18b4953cf34629048a1082),(41,p 0x62d618c60a1082)] ?_
  decide +kernel

end Pure13L101
