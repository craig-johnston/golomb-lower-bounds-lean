import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10125 : Forces 13 101 8 [1,2,0,4,0,6,0,0,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step10126 : Forces 13 101 8 [1,2,7,4,0,6,0,0,0,0,0,5] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step10127 : Forces 13 101 8 [1,2,0,4,7,6,0,0,0,0,0,5] [] Required := by
  refine priced 51 [(1,p 0xcb2cb2a92730839441c83c718838c2),(3,p 0xcb2cb2992730839439c82c518828c2),(1,p 0xcb2cae992730839439c82c518828c2),(1,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step10128 : Forces 13 101 8 [1,2,0,4,0,6,7,0,0,0,0,5] [] Required := by
  refine priced 6 [(1,p 0xcb2baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step10129 : Forces 13 101 8 [1,2,0,4,0,6,0,7,0,0,0,5] [] Required := by
  refine priced 9997 [(526,p 0xcb2c98941728e622414834618830c2),(176,p 0xcb2b94941320e61e314824418820c2),(263,p 0xcb2b94941320e61a314824418820c2),(175,p 0xcb2a92941120e61a314824418820c2),(88,p 0x5ca52839ce),(263,p 0x2e5294)] ?_
  decide +kernel

theorem step10130 : Forces 13 101 8 [1,2,0,4,0,6,0,0,7,0,0,5] [] Required := by
  refine priced 9 [(1,p 0xcb262925d524e61e39482c518828c2)] ?_
  decide +kernel

theorem step10131 : Forces 13 101 8 [1,2,0,4,0,6,0,0,0,7,0,5] [] Required := by
  refine priced 10002 [(351,p 0xc98b51965528e622414834618830c2),(438,p 0xc98b51955320e61e394824418820c2),(264,p 0xc98b51755320e61e314824418820c2),(87,p 0xc98b51755120e61e314824418820c2),(88,p 0xc98b51755120e61a314824418820c2),(88,p 0xc98b5154d120e61a314824418820c2)] ?_
  decide +kernel

theorem step21535 : Forces 13 101 9 [1,2,0,4,0,6,0,0,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step21536 : Forces 13 101 9 [1,2,8,4,0,6,0,0,0,0,7,5] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step21537 : Forces 13 101 9 [1,2,0,4,8,6,0,0,0,0,7,5] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step21538 : Forces 13 101 9 [1,2,0,4,0,6,8,0,0,0,7,5] [] Required := by
  refine priced 10002 [(303,p 0x32cb25a0e290622414834618830c2),(455,p 0x32caa4a0e21061e394824418820c2),(454,p 0x32ba64a0e21061e314824418820c2),(152,p 0x32ba6420e21061e314824418820c2),(151,p 0xa5284210)] ?_
  decide +kernel

theorem step48965 : Forces 13 101 10 [1,2,0,4,0,6,0,8,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48966 : Forces 13 101 10 [1,2,9,4,0,6,0,8,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step48967 : Forces 13 101 10 [1,2,0,4,9,6,0,8,0,0,7,5] [] Required := by
  refine priced 9998 [(769,p 0x1964c4a0a92730839441c83c618830c2),(385,p 0x1725291e39cc)] ?_
  decide +kernel

theorem step48968 : Forces 13 101 10 [1,2,0,4,0,6,9,8,0,0,7,5] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a05a4e292622414834618830c2),(694,p 0xcae525025271e314824418820c2),(139,p 0x65525281e314824418820c2)] ?_
  decide +kernel

theorem step48969 : Forces 13 101 10 [1,2,0,4,0,6,0,8,9,0,7,5] [] Required := by
  refine priced 10003 [(417,p 0x19314918a41728e626414834618830c2),(83,p 0x19314918a41524e622394834618830c2),(667,p 0x192d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step99657 : Forces 13 101 11 [1,2,0,4,0,6,0,8,0,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99658 : Forces 13 101 11 [1,2,10,4,0,6,0,8,0,9,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99659 : Forces 13 101 11 [1,2,0,4,10,6,0,8,0,9,7,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step99660 : Forces 13 101 11 [1,2,0,4,0,6,10,8,0,9,7,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step99661 : Forces 13 101 11 [1,2,0,4,0,6,0,8,10,9,7,5] [] Required := by
  refine priced 10003 [(556,p 0x1528e622394834618830c2),(555,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step48970 : Forces 13 101 10 [1,2,0,4,0,6,0,8,0,9,7,5] [] Required := by
  refine splitGap ?_ step99657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99658⟩, True.intro⟩, step99659⟩, True.intro⟩, step99660⟩, True.intro⟩, step99661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21539 : Forces 13 101 9 [1,2,0,4,0,6,0,8,0,0,7,5] [] Required := by
  refine splitGap ?_ step48965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48966⟩, True.intro⟩, step48967⟩, True.intro⟩, step48968⟩, True.intro⟩, step48969⟩, step48970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21540 : Forces 13 101 9 [1,2,0,4,0,6,0,0,8,0,7,5] [] Required := by
  refine priced 8 [(1,p 0x3262925d324e61e39482c518820c2)] ?_
  decide +kernel

theorem step48971 : Forces 13 101 10 [1,2,0,4,0,6,0,0,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48972 : Forces 13 101 10 [1,2,9,4,0,6,0,0,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step48973 : Forces 13 101 10 [1,2,0,4,9,6,0,0,0,8,7,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step48974 : Forces 13 101 10 [1,2,0,4,0,6,9,0,0,8,7,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step99662 : Forces 13 101 11 [1,2,0,4,0,6,0,9,0,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99663 : Forces 13 101 11 [1,2,10,4,0,6,0,9,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99664 : Forces 13 101 11 [1,2,0,4,10,6,0,9,0,8,7,5] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step165672 : Forces 13 101 12 [1,2,0,4,0,6,10,9,0,8,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165673 : Forces 13 101 12 [1,2,11,4,0,6,10,9,0,8,7,5] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step165674 : Forces 13 101 12 [1,2,0,4,11,6,10,9,0,8,7,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step165675 : Forces 13 101 12 [1,2,0,4,0,6,10,9,11,8,7,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step99665 : Forces 13 101 11 [1,2,0,4,0,6,10,9,0,8,7,5] [] Required := by
  refine splitGap ?_ step165672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165673⟩, True.intro⟩, step165674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99666 : Forces 13 101 11 [1,2,0,4,0,6,0,9,10,8,7,5] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step48975 : Forces 13 101 10 [1,2,0,4,0,6,0,9,0,8,7,5] [] Required := by
  refine splitGap ?_ step99662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99663⟩, True.intro⟩, step99664⟩, True.intro⟩, step99665⟩, True.intro⟩, step99666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48976 : Forces 13 101 10 [1,2,0,4,0,6,0,0,9,8,7,5] [] Required := by
  refine priced 10002 [(238,p 0x65524e622414834618830c2),(952,p 0x55320e61e394824418820c2),(239,p 0x5511ce61a314824418820c2)] ?_
  decide +kernel

theorem step21541 : Forces 13 101 9 [1,2,0,4,0,6,0,0,0,8,7,5] [] Required := by
  refine splitGap ?_ step48971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48972⟩, True.intro⟩, step48973⟩, True.intro⟩, step48974⟩, step48975⟩, step48976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10132 : Forces 13 101 8 [1,2,0,4,0,6,0,0,0,0,7,5] [] Required := by
  refine splitGap ?_ step21535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21536⟩, True.intro⟩, step21537⟩, True.intro⟩, step21538⟩, step21539⟩, step21540⟩, step21541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4062 : Forces 13 101 7 [1,2,0,4,0,6,0,0,0,0,0,5] [] Required := by
  refine splitGap ?_ step10125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10126⟩, True.intro⟩, step10127⟩, True.intro⟩, step10128⟩, step10129⟩, step10130⟩, step10131⟩, step10132⟩, True.intro⟩
  decide +kernel

theorem step10133 : Forces 13 101 8 [1,2,0,4,0,0,6,0,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step10134 : Forces 13 101 8 [1,2,7,4,0,0,6,0,0,0,0,5] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step10135 : Forces 13 101 8 [1,2,0,4,7,0,6,0,0,0,0,5] [] Required := by
  refine priced 10002 [(155,p 0xcb2cb25a0e54931441883c718838c2),(620,p 0xcb2cb24a0e4c831439882c518828c2),(233,p 0xcb2caa4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step10136 : Forces 13 101 8 [1,2,0,4,0,7,6,0,0,0,0,5] [] Required := by
  refine priced 6 [(1,p 0xcb2baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step10137 : Forces 13 101 8 [1,2,0,4,0,0,6,7,0,0,0,5] [] Required := by
  refine priced 10001 [(167,p 0xcb2c98940b49c9a241482c518828c2),(500,p 0xcb2c96940a49c9a241482c518828c2),(333,p 0xcb2b94940949c89e314824418820c2),(333,p 0x6595494a089a294824418820c2),(334,p 0x2e5294)] ?_
  decide +kernel

theorem step10138 : Forces 13 101 8 [1,2,0,4,0,0,6,0,7,0,0,5] [] Required := by
  refine priced 9 [(1,p 0xcb262925ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step21542 : Forces 13 101 9 [1,2,0,4,0,0,6,0,0,7,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step21543 : Forces 13 101 9 [1,2,8,4,0,0,6,0,0,7,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step21544 : Forces 13 101 9 [1,2,0,4,8,0,6,0,0,7,0,5] [] Required := by
  refine priced 10002 [(155,p 0x64c5a8cb25a0e54931441883c718838c2),(620,p 0x64c5a8cb24a0e4c831439882c518828c2),(233,p 0x64c5a8caa4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step21545 : Forces 13 101 9 [1,2,0,4,0,8,6,0,0,7,0,5] [] Required := by
  refine priced 10002 [(1250,p 0x64c5a8caa4a0e21061e394824418820c2),(417,p 0x64c5a8aa6420e21061e394824418820c2),(833,p 0xb5ac4210)] ?_
  decide +kernel

theorem step21546 : Forces 13 101 9 [1,2,0,4,0,0,6,8,0,7,0,5] [] Required := by
  refine priced 33 [(3,p 0x64c5a8c96940a49c9a239482c518828c2),(1,p 0x3262d45494a089a294824418820c2),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step21547 : Forces 13 101 9 [1,2,0,4,0,0,6,0,8,7,0,5] [] Required := by
  refine priced 10001 [(556,p 0x64c5a862d264b41c99e39482c518828c2),(555,p 0x64c5a862d254a41c89e39482c518828c2)] ?_
  decide +kernel

theorem step48977 : Forces 13 101 10 [1,2,0,4,0,0,6,0,0,7,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step48978 : Forces 13 101 10 [1,2,9,4,0,0,6,0,0,7,8,5] [] Required := by
  refine collision 2 4 10 12 13 ?_
  decide +kernel

theorem step48979 : Forces 13 101 10 [1,2,0,4,9,0,6,0,0,7,8,5] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step48980 : Forces 13 101 10 [1,2,0,4,0,9,6,0,0,7,8,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step48981 : Forces 13 101 10 [1,2,0,4,0,0,6,9,0,7,8,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step48982 : Forces 13 101 10 [1,2,0,4,0,0,6,0,9,7,8,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step21548 : Forces 13 101 9 [1,2,0,4,0,0,6,0,0,7,8,5] [] Required := by
  refine splitGap ?_ step48977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48978⟩, True.intro⟩, step48979⟩, step48980⟩, True.intro⟩, step48981⟩, step48982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10139 : Forces 13 101 8 [1,2,0,4,0,0,6,0,0,7,0,5] [] Required := by
  refine splitGap ?_ step21542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21543⟩, True.intro⟩, step21544⟩, step21545⟩, True.intro⟩, step21546⟩, step21547⟩, True.intro⟩, step21548⟩, True.intro⟩
  decide +kernel

theorem step21549 : Forces 13 101 9 [1,2,0,4,0,0,6,0,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step21550 : Forces 13 101 9 [1,2,8,4,0,0,6,0,0,0,7,5] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step21551 : Forces 13 101 9 [1,2,0,4,8,0,6,0,0,0,7,5] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step21552 : Forces 13 101 9 [1,2,0,4,0,8,6,0,0,0,7,5] [] Required := by
  refine priced 6 [(1,p 0x32baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step48983 : Forces 13 101 10 [1,2,0,4,0,0,6,8,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step48984 : Forces 13 101 10 [1,2,9,4,0,0,6,8,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step48985 : Forces 13 101 10 [1,2,0,4,9,0,6,8,0,0,7,5] [] Required := by
  refine priced 9999 [(278,p 0x1964c4a04a4e4c831441882c518828c2),(555,p 0x1964c4a04a4e4c831439882c518828c2),(278,p 0x195ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step48986 : Forces 13 101 10 [1,2,0,4,0,9,6,8,0,0,7,5] [] Required := by
  refine priced 10002 [(476,p 0x1964b4a0524e25262241482c518828c2),(794,p 0xcae525025271e314824418820c2),(159,p 0x65525281e314824418820c2)] ?_
  decide +kernel

theorem step48987 : Forces 13 101 10 [1,2,0,4,0,0,6,8,9,0,7,5] [] Required := by
  refine priced 10003 [(455,p 0x19314918a40a51c9a241482c518828c2),(227,p 0xc98a48a52089e39482c518820c2),(227,p 0xc98a48a52089e394824418820c2),(455,p 0x64b52489a314824418820c2)] ?_
  decide +kernel

theorem step99667 : Forces 13 101 11 [1,2,0,4,0,0,6,8,0,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99668 : Forces 13 101 11 [1,2,10,4,0,0,6,8,0,9,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99669 : Forces 13 101 11 [1,2,0,4,10,0,6,8,0,9,7,5] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step99670 : Forces 13 101 11 [1,2,0,4,0,10,6,8,0,9,7,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step99671 : Forces 13 101 11 [1,2,0,4,0,0,6,8,10,9,7,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step48988 : Forces 13 101 10 [1,2,0,4,0,0,6,8,0,9,7,5] [] Required := by
  refine splitGap ?_ step99667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99668⟩, True.intro⟩, step99669⟩, step99670⟩, True.intro⟩, True.intro⟩, step99671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21553 : Forces 13 101 9 [1,2,0,4,0,0,6,8,0,0,7,5] [] Required := by
  refine splitGap ?_ step48983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48984⟩, True.intro⟩, step48985⟩, step48986⟩, True.intro⟩, True.intro⟩, step48987⟩, step48988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21554 : Forces 13 101 9 [1,2,0,4,0,0,6,0,8,0,7,5] [] Required := by
  refine priced 8 [(1,p 0x3262925c941c99e39482c518820c2)] ?_
  decide +kernel

theorem step48989 : Forces 13 101 10 [1,2,0,4,0,0,6,0,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step48990 : Forces 13 101 10 [1,2,9,4,0,0,6,0,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step48991 : Forces 13 101 10 [1,2,0,4,9,0,6,0,0,8,7,5] [] Required := by
  refine priced 51 [(3,p 0xcae520e4c831441882c518828c2),(2,p 0xcaa4a0e44731439882c518828c2),(1,p 0xcaa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step48992 : Forces 13 101 10 [1,2,0,4,0,9,6,0,0,8,7,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step48993 : Forces 13 101 10 [1,2,0,4,0,0,6,9,0,8,7,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step48994 : Forces 13 101 10 [1,2,0,4,0,0,6,0,9,8,7,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step21555 : Forces 13 101 9 [1,2,0,4,0,0,6,0,0,8,7,5] [] Required := by
  refine splitGap ?_ step48989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48990⟩, True.intro⟩, step48991⟩, step48992⟩, True.intro⟩, step48993⟩, step48994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10140 : Forces 13 101 8 [1,2,0,4,0,0,6,0,0,0,7,5] [] Required := by
  refine splitGap ?_ step21549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21550⟩, True.intro⟩, step21551⟩, step21552⟩, True.intro⟩, step21553⟩, step21554⟩, step21555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4063 : Forces 13 101 7 [1,2,0,4,0,0,6,0,0,0,0,5] [] Required := by
  refine splitGap ?_ step10133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10134⟩, True.intro⟩, step10135⟩, step10136⟩, True.intro⟩, step10137⟩, step10138⟩, step10139⟩, step10140⟩, True.intro⟩
  decide +kernel

theorem step10141 : Forces 13 101 8 [1,2,0,4,0,0,0,6,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step10142 : Forces 13 101 8 [1,2,7,4,0,0,0,6,0,0,0,5] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134d11ca40a51852882942),(1,p 0x1965925282689e3148),(1,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step10143 : Forces 13 101 8 [1,2,0,4,7,0,0,6,0,0,0,5] [] Required := by
  refine priced 9999 [(278,p 0xcb2c9894134c831441882c518828c2),(555,p 0xcb2c9894134c831439882c518828c2),(278,p 0xcb2b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step10144 : Forces 13 101 8 [1,2,0,4,0,7,0,6,0,0,0,5] [] Required := by
  refine priced 9997 [(526,p 0xcb2c98941728e622414834618830c2),(176,p 0xcb2b94941320e61e314824418820c2),(263,p 0xcb2b94941320e61a314824418820c2),(175,p 0xcb2a92941120e61a314824418820c2),(88,p 0x5ca52839ce),(263,p 0x2e5294)] ?_
  decide +kernel

theorem step10145 : Forces 13 101 8 [1,2,0,4,0,0,7,6,0,0,0,5] [] Required := by
  refine priced 10001 [(167,p 0xcb2c98940b49c9a241482c518828c2),(500,p 0xcb2c96940a49c9a241482c518828c2),(333,p 0xcb2b94940949c89e314824418820c2),(333,p 0x6595494a089a294824418820c2),(334,p 0x2e5294)] ?_
  decide +kernel

theorem step10146 : Forces 13 101 8 [1,2,0,4,0,0,0,6,7,0,0,5] [] Required := by
  refine priced 10004 [(163,p 0xcb2629231482a9a239482c518828c2),(650,p 0xcb262923148269a239482c518828c2),(163,p 0xcb262922d482699a31482c418820c2),(81,p 0xcb2529229482699a31482c418820c2),(163,p 0xcb2529229482699a314824418820c2),(243,p 0xb5ac318c)] ?_
  decide +kernel

theorem step10147 : Forces 13 101 8 [1,2,0,4,0,0,0,6,0,7,0,5] [] Required := by
  refine priced 5002 [(76,p 0xc98b51931282eaa2414834618830c2),(303,p 0xc98b51931282a9a239482c518828c2),(227,p 0xc98b51525282289a314824418820c2),(76,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step21556 : Forces 13 101 9 [1,2,0,4,0,0,0,6,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step21557 : Forces 13 101 9 [1,2,8,4,0,0,0,6,0,0,7,5] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step21558 : Forces 13 101 9 [1,2,0,4,8,0,0,6,0,0,7,5] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step48995 : Forces 13 101 10 [1,2,0,4,0,8,0,6,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48996 : Forces 13 101 10 [1,2,9,4,0,8,0,6,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step48997 : Forces 13 101 10 [1,2,0,4,9,8,0,6,0,0,7,5] [] Required := by
  refine priced 10001 [(625,p 0x1964c4a0a92730839441c834518828c2),(417,p 0x65729282641cc24418820c2),(208,p 0x65525282241cc24418820c2),(208,p 0xa52839ce),(209,p 0x5294)] ?_
  decide +kernel

theorem step48998 : Forces 13 101 10 [1,2,0,4,0,8,9,6,0,0,7,5] [] Required := by
  refine priced 10000 [(500,p 0x1964c4a0524e252622414834518828c2),(667,p 0xcae525025271e314824418820c2),(166,p 0x65525281a314824418820c2)] ?_
  decide +kernel

theorem step48999 : Forces 13 101 10 [1,2,0,4,0,8,0,6,9,0,7,5] [] Required := by
  refine priced 10003 [(417,p 0x19314918a41728e626414834618830c2),(83,p 0x19314918a41524e622394834618830c2),(667,p 0x192d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step99672 : Forces 13 101 11 [1,2,0,4,0,8,0,6,0,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99673 : Forces 13 101 11 [1,2,10,4,0,8,0,6,0,9,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99674 : Forces 13 101 11 [1,2,0,4,10,8,0,6,0,9,7,5] [] Required := by
  refine priced 28 [(1,p 0x64c4a0992730839441c834518828c2),(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x64b4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step99675 : Forces 13 101 11 [1,2,0,4,0,8,10,6,0,9,7,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step99676 : Forces 13 101 11 [1,2,0,4,0,8,0,6,10,9,7,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step49000 : Forces 13 101 10 [1,2,0,4,0,8,0,6,0,9,7,5] [] Required := by
  refine splitGap ?_ step99672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99673⟩, True.intro⟩, step99674⟩, True.intro⟩, step99675⟩, True.intro⟩, step99676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21559 : Forces 13 101 9 [1,2,0,4,0,8,0,6,0,0,7,5] [] Required := by
  refine splitGap ?_ step48995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48996⟩, True.intro⟩, step48997⟩, True.intro⟩, step48998⟩, True.intro⟩, step48999⟩, step49000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49001 : Forces 13 101 10 [1,2,0,4,0,0,8,6,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step49002 : Forces 13 101 10 [1,2,9,4,0,0,8,6,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49003 : Forces 13 101 10 [1,2,0,4,9,0,8,6,0,0,7,5] [] Required := by
  refine priced 9999 [(278,p 0x1964c4a04a4e4c831441882c518828c2),(555,p 0x1964c4a04a4e4c831439882c518828c2),(278,p 0x195ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step49004 : Forces 13 101 10 [1,2,0,4,0,9,8,6,0,0,7,5] [] Required := by
  refine priced 10000 [(500,p 0x1964c4a0524e252622414834518828c2),(667,p 0xcae525025271e314824418820c2),(166,p 0x65525281a314824418820c2)] ?_
  decide +kernel

theorem step49005 : Forces 13 101 10 [1,2,0,4,0,0,8,6,9,0,7,5] [] Required := by
  refine priced 10003 [(455,p 0x19314918a40a51c9a241482c518828c2),(227,p 0xc98a48a52089e39482c518820c2),(227,p 0xc98a48a52089e394824418820c2),(455,p 0x64b52489a314824418820c2)] ?_
  decide +kernel

theorem step99677 : Forces 13 101 11 [1,2,0,4,0,0,8,6,0,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99678 : Forces 13 101 11 [1,2,10,4,0,0,8,6,0,9,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99679 : Forces 13 101 11 [1,2,0,4,10,0,8,6,0,9,7,5] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step165676 : Forces 13 101 12 [1,2,0,4,0,10,8,6,0,9,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165677 : Forces 13 101 12 [1,2,11,4,0,10,8,6,0,9,7,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step165678 : Forces 13 101 12 [1,2,0,4,11,10,8,6,0,9,7,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step165679 : Forces 13 101 12 [1,2,0,4,0,10,8,6,11,9,7,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step99680 : Forces 13 101 11 [1,2,0,4,0,10,8,6,0,9,7,5] [] Required := by
  refine splitGap ?_ step165676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165677⟩, True.intro⟩, step165678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99681 : Forces 13 101 11 [1,2,0,4,0,0,8,6,10,9,7,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step49006 : Forces 13 101 10 [1,2,0,4,0,0,8,6,0,9,7,5] [] Required := by
  refine splitGap ?_ step99677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99678⟩, True.intro⟩, step99679⟩, step99680⟩, True.intro⟩, True.intro⟩, step99681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21560 : Forces 13 101 9 [1,2,0,4,0,0,8,6,0,0,7,5] [] Required := by
  refine splitGap ?_ step49001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49002⟩, True.intro⟩, step49003⟩, step49004⟩, True.intro⟩, True.intro⟩, step49005⟩, step49006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21561 : Forces 13 101 9 [1,2,0,4,0,0,0,6,8,0,7,5] [] Required := by
  refine priced 8 [(1,p 0x3262922d482699e39482c518820c2)] ?_
  decide +kernel

theorem step49007 : Forces 13 101 10 [1,2,0,4,0,0,0,6,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step49008 : Forces 13 101 10 [1,2,9,4,0,0,0,6,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49009 : Forces 13 101 10 [1,2,0,4,9,0,0,6,0,8,7,5] [] Required := by
  refine priced 10000 [(741,p 0xc9894134c831439882c518828c2),(370,p 0xc94941344831439882c518828c2),(370,p 0x1e318c)] ?_
  decide +kernel

theorem step99682 : Forces 13 101 11 [1,2,0,4,0,9,0,6,0,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99683 : Forces 13 101 11 [1,2,10,4,0,9,0,6,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99684 : Forces 13 101 11 [1,2,0,4,10,9,0,6,0,8,7,5] [] Required := by
  refine priced 28 [(1,p 0x64c4a0992730839441c834518828c2),(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x64b4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step165680 : Forces 13 101 12 [1,2,0,4,0,9,10,6,0,8,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165681 : Forces 13 101 12 [1,2,11,4,0,9,10,6,0,8,7,5] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step165682 : Forces 13 101 12 [1,2,0,4,11,9,10,6,0,8,7,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step165683 : Forces 13 101 12 [1,2,0,4,0,9,10,6,11,8,7,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step99685 : Forces 13 101 11 [1,2,0,4,0,9,10,6,0,8,7,5] [] Required := by
  refine splitGap ?_ step165680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165681⟩, True.intro⟩, step165682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99686 : Forces 13 101 11 [1,2,0,4,0,9,0,6,10,8,7,5] [] Required := by
  refine priced 10003 [(556,p 0x1528e622394834618830c2),(555,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step49010 : Forces 13 101 10 [1,2,0,4,0,9,0,6,0,8,7,5] [] Required := by
  refine splitGap ?_ step99682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99683⟩, True.intro⟩, step99684⟩, True.intro⟩, step99685⟩, True.intro⟩, step99686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49011 : Forces 13 101 10 [1,2,0,4,0,0,9,6,0,8,7,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step49012 : Forces 13 101 10 [1,2,0,4,0,0,0,6,9,8,7,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step21562 : Forces 13 101 9 [1,2,0,4,0,0,0,6,0,8,7,5] [] Required := by
  refine splitGap ?_ step49007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49008⟩, True.intro⟩, step49009⟩, step49010⟩, step49011⟩, True.intro⟩, step49012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10148 : Forces 13 101 8 [1,2,0,4,0,0,0,6,0,0,7,5] [] Required := by
  refine splitGap ?_ step21556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21557⟩, True.intro⟩, step21558⟩, step21559⟩, step21560⟩, True.intro⟩, step21561⟩, step21562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4064 : Forces 13 101 7 [1,2,0,4,0,0,0,6,0,0,0,5] [] Required := by
  refine splitGap ?_ step10141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10142⟩, True.intro⟩, step10143⟩, step10144⟩, step10145⟩, True.intro⟩, step10146⟩, step10147⟩, step10148⟩, True.intro⟩
  decide +kernel

theorem step4065 : Forces 13 101 7 [1,2,0,4,0,0,0,0,6,0,0,5] [] Required := by
  refine priced 50 [(1,p 0x1964c524caa99e394834518828c2),(1,p 0x1964c524ba699e394834518828c2),(1,p 0x1964c524ba699e39482c518828c2),(3,p 0x1964c524ba699e39482c418820c2)] ?_
  decide +kernel

end Pure13L101
