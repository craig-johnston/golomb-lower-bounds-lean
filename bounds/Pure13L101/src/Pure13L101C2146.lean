import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9998 : Forces 13 101 7 [3,4,0,5,0,1,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step9999 : Forces 13 101 7 [3,4,6,5,0,1,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step10000 : Forces 13 101 7 [3,4,0,5,6,1,0,0,0,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step10001 : Forces 13 101 7 [3,4,0,5,0,1,6,0,0,0,0,2] [] Required := by
  refine collision 0 2 5 7 7 ?_
  decide +kernel

theorem step10002 : Forces 13 101 7 [3,4,0,5,0,1,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2c98941528e622414834618830c2),(267,p 0xcb2c98941528e622414834518820c2),(200,p 0xcb2c94941324e61a314824418820c2),(400,p 0xcb2a92941120e61a314824418820c2),(400,p 0x2e5294),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step10003 : Forces 13 101 7 [3,4,0,5,0,1,0,0,6,0,0,2] [] Required := by
  refine priced 9997 [(102,p 0xcb2629265528e626414834618830c2),(204,p 0xcb2629265528e622394834618830c2),(102,p 0xcb2629265528e622394834618820c2),(204,p 0xcb2629265324e61e394834418820c2),(612,p 0xcb262924d320e61e314824418820c2),(1429,p 0x5ad6)] ?_
  decide +kernel

theorem step10004 : Forces 13 101 7 [3,4,0,5,0,1,0,0,0,6,0,2] [] Required := by
  refine priced 9998 [(208,p 0xc98b51965528e622414834618830c2),(209,p 0xc98b51955324e61e394824418820c2),(625,p 0xc98b51955120e61e394824418820c2),(208,p 0xc98b51955120e61e314824418820c2),(208,p 0xc98b51555120e61e314824418820c2),(625,p 0xc5ac4210)] ?_
  decide +kernel

theorem step99395 : Forces 13 101 10 [3,4,0,5,0,1,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99396 : Forces 13 101 10 [3,4,9,5,0,1,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(256,p 0x32cb2992730f1ca40c51862883142),(770,p 0x6594d320e61e3148),(1025,p 0x6534d11ce61a2948),(770,p 0x264210)] ?_
  decide +kernel

theorem step99397 : Forces 13 101 10 [3,4,0,5,9,1,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(789,p 0x32cb2992730839441c834618828c2),(264,p 0x32ca6890730739439c824418818c2),(263,p 0xca689e39cc)] ?_
  decide +kernel

theorem step99398 : Forces 13 101 10 [3,4,0,5,0,1,9,0,0,0,6,2] [] Required := by
  refine priced 10002 [(1111,p 0x32ca64a0e25061e394824418820c2),(556,p 0x32ba6420e21061e394824418820c2),(555,p 0xa5284210),(556,p 0x4210)] ?_
  decide +kernel

theorem step165466 : Forces 13 101 11 [3,4,0,5,0,1,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165467 : Forces 13 101 11 [3,4,10,5,0,1,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0a94731120a40c51862883142),(334,p 0x32a94941324e61a3148),(666,p 0x32a94941120e61a3148),(334,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step165468 : Forces 13 101 11 [3,4,0,5,10,1,0,9,0,0,6,2] [] Required := by
  refine priced 9997 [(568,p 0x1964c4a0a94730939441c834618830c2),(227,p 0x1964c4a0992730839439c834618830c2),(114,p 0xcaa4a5044839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step348777 : Forces 13 101 13 [3,4,0,5,0,1,10,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step348778 : Forces 13 101 13 [3,4,12,5,0,1,10,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step348779 : Forces 13 101 13 [3,4,0,5,12,1,10,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32a92940949c4a4c24418820c2),(1,p 0xca64a501c318818c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step348780 : Forces 13 101 13 [3,4,0,5,0,1,10,9,12,0,6,2] [] Required := by
  refine priced 10002 [(556,p 0x326292294822394824418820c2),(555,p 0x1931491e394824418820c2),(556,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step348781 : Forces 13 101 13 [3,4,0,5,0,1,10,9,0,12,6,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step252740 : Forces 13 101 12 [3,4,0,5,0,1,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step348777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348778⟩, True.intro⟩, step348779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348780⟩, step348781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165469 : Forces 13 101 11 [3,4,0,5,0,1,10,9,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step252740
  decide +kernel

theorem step252741 : Forces 13 101 12 [3,4,0,5,0,1,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252742 : Forces 13 101 12 [3,4,11,5,0,1,0,9,10,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step252743 : Forces 13 101 12 [3,4,0,5,11,1,0,9,10,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step252744 : Forces 13 101 12 [3,4,0,5,0,1,11,9,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x32629229481e39482c418820c2),(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step252745 : Forces 13 101 12 [3,4,0,5,0,1,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step165470 : Forces 13 101 11 [3,4,0,5,0,1,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step252741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252742⟩, True.intro⟩, step252743⟩, True.intro⟩, step252744⟩, True.intro⟩, True.intro⟩, step252745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252746 : Forces 13 101 12 [3,4,0,5,0,1,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252747 : Forces 13 101 12 [3,4,11,5,0,1,0,9,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step252748 : Forces 13 101 12 [3,4,0,5,11,1,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step403738 : Forces 13 101 14 [3,4,0,5,0,1,11,9,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403739 : Forces 13 101 14 [3,4,13,5,0,1,11,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step403740 : Forces 13 101 14 [3,4,0,5,13,1,11,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step403741 : Forces 13 101 14 [3,4,0,5,0,1,11,9,13,10,6,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step348782 : Forces 13 101 13 [3,4,0,5,0,1,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step403738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403739⟩, True.intro⟩, step403740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252749 : Forces 13 101 12 [3,4,0,5,0,1,11,9,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step348782
  decide +kernel

theorem step348783 : Forces 13 101 13 [3,4,0,5,0,1,0,9,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348784 : Forces 13 101 13 [3,4,12,5,0,1,0,9,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step348785 : Forces 13 101 13 [3,4,0,5,12,1,0,9,11,10,6,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step348786 : Forces 13 101 13 [3,4,0,5,0,1,12,9,11,10,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step252750 : Forces 13 101 12 [3,4,0,5,0,1,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step348783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348784⟩, True.intro⟩, step348785⟩, True.intro⟩, step348786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165471 : Forces 13 101 11 [3,4,0,5,0,1,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step252746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252747⟩, True.intro⟩, step252748⟩, True.intro⟩, step252749⟩, True.intro⟩, step252750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99399 : Forces 13 101 10 [3,4,0,5,0,1,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step165466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165467⟩, True.intro⟩, step165468⟩, True.intro⟩, step165469⟩, True.intro⟩, step165470⟩, step165471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165472 : Forces 13 101 11 [3,4,0,5,0,1,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165473 : Forces 13 101 11 [3,4,10,5,0,1,0,0,9,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x1931493299273111ca40c51862883142),(4,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step165474 : Forces 13 101 11 [3,4,0,5,10,1,0,0,9,0,6,2] [] Required := by
  refine priced 9997 [(208,p 0x19314932a94730939441c834618830c2),(625,p 0x19314932992730839439c834618830c2),(834,p 0xa52889e39cc),(1250,p 0x5294)] ?_
  decide +kernel

theorem step165475 : Forces 13 101 11 [3,4,0,5,0,1,10,0,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1931492a4a0e25061e394834418820c2),(1,p 0x1931492a4a0e25061e394824418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step252751 : Forces 13 101 12 [3,4,0,5,0,1,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252752 : Forces 13 101 12 [3,4,11,5,0,1,0,10,9,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step252753 : Forces 13 101 12 [3,4,0,5,11,1,0,10,9,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step252754 : Forces 13 101 12 [3,4,0,5,0,1,11,10,9,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x32629229481e39482c418820c2),(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step252755 : Forces 13 101 12 [3,4,0,5,0,1,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step165476 : Forces 13 101 11 [3,4,0,5,0,1,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step252751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252752⟩, True.intro⟩, step252753⟩, True.intro⟩, step252754⟩, True.intro⟩, True.intro⟩, step252755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165477 : Forces 13 101 11 [3,4,0,5,0,1,0,0,9,10,6,2] [] Required := by
  refine priced 25 [(1,p 0x65324e622394834418820c2),(1,p 0x55120e61e394824418820c2),(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824418818c2)] ?_
  decide +kernel

theorem step99400 : Forces 13 101 10 [3,4,0,5,0,1,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step165472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165473⟩, True.intro⟩, step165474⟩, True.intro⟩, step165475⟩, step165476⟩, True.intro⟩, step165477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165478 : Forces 13 101 11 [3,4,0,5,0,1,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165479 : Forces 13 101 11 [3,4,10,5,0,1,0,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step165480 : Forces 13 101 11 [3,4,0,5,10,1,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step165481 : Forces 13 101 11 [3,4,0,5,0,1,10,0,0,9,6,2] [] Required := by
  refine priced 10004 [(182,p 0xcb2620e31062641483c618830c2),(545,p 0xca64a0e21061e394824418820c2),(182,p 0xca6420e21061e394824418820c2),(546,p 0xca6420e21061e314824418820c2),(1090,p 0x4210)] ?_
  decide +kernel

theorem step252756 : Forces 13 101 12 [3,4,0,5,0,1,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252757 : Forces 13 101 12 [3,4,11,5,0,1,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step252758 : Forces 13 101 12 [3,4,0,5,11,1,0,10,0,9,6,2] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step403742 : Forces 13 101 14 [3,4,0,5,0,1,11,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403743 : Forces 13 101 14 [3,4,13,5,0,1,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403744 : Forces 13 101 14 [3,4,0,5,13,1,11,10,0,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a5024318818c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step403745 : Forces 13 101 14 [3,4,0,5,0,1,11,10,13,9,6,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step348787 : Forces 13 101 13 [3,4,0,5,0,1,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step403742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403743⟩, True.intro⟩, step403744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252759 : Forces 13 101 12 [3,4,0,5,0,1,11,10,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step348787
  decide +kernel

theorem step252760 : Forces 13 101 12 [3,4,0,5,0,1,0,10,11,9,6,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165482 : Forces 13 101 11 [3,4,0,5,0,1,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step252756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252757⟩, True.intro⟩, step252758⟩, True.intro⟩, step252759⟩, True.intro⟩, step252760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165483 : Forces 13 101 11 [3,4,0,5,0,1,0,0,10,9,6,2] [] Required := by
  refine priced 25 [(1,p 0x65324e622394834418820c2),(1,p 0x55120e61e394824418820c2),(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824418818c2)] ?_
  decide +kernel

theorem step99401 : Forces 13 101 10 [3,4,0,5,0,1,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step165478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165479⟩, True.intro⟩, step165480⟩, True.intro⟩, step165481⟩, step165482⟩, step165483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48764 : Forces 13 101 9 [3,4,0,5,0,1,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step99395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99396⟩, True.intro⟩, step99397⟩, True.intro⟩, step99398⟩, step99399⟩, step99400⟩, step99401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21410 : Forces 13 101 8 [3,4,0,5,0,1,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48764
  decide +kernel

theorem step10005 : Forces 13 101 7 [3,4,0,5,0,1,0,0,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step21410
  decide +kernel

theorem step3979 : Forces 13 101 6 [3,4,0,5,0,1,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step9998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9999⟩, True.intro⟩, step10000⟩, True.intro⟩, step10001⟩, step10002⟩, step10003⟩, step10004⟩, step10005⟩, True.intro⟩
  decide +kernel

theorem step3980 : Forces 13 101 6 [3,4,0,0,5,1,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(606,p 0x1965965324e612728f34618830c2),(253,p 0x1965955120e610728d1c318818c2),(454,p 0x196554511ce60e728d1c318818c2),(606,p 0x1955344739c18c6),(303,p 0x32aa64210),(51,p 0x5294)] ?_
  decide +kernel

theorem step3981 : Forces 13 101 6 [3,4,0,0,0,1,5,0,0,0,0,2] [] Required := by
  refine priced 10003 [(159,p 0x1965964c41c620c5533c718838c2),(158,p 0x196594c941c4a0c44f24418820c2),(794,p 0x196594c941c420c3cd24418820c2),(159,p 0x196574c941c420c3cd24418820c2),(317,p 0x1965344841c420c3c91c318818c2)] ?_
  decide +kernel

end Pure13L101
