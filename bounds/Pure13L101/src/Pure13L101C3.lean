import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10149 : Forces 13 101 8 [1,2,0,4,0,0,0,0,0,6,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step10150 : Forces 13 101 8 [1,2,7,4,0,0,0,0,0,6,0,5] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step10151 : Forces 13 101 8 [1,2,0,4,7,0,0,0,0,6,0,5] [] Required := by
  refine priced 10002 [(133,p 0xc98b5196554c8314418834618830c2),(667,p 0xc98b5196534c831439882c518828c2),(133,p 0xc98b5195d344831439882c518828c2),(134,p 0xc98b51955144731439882c518828c2),(266,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step10152 : Forces 13 101 8 [1,2,0,4,0,7,0,0,0,6,0,5] [] Required := by
  refine priced 9997 [(333,p 0xc98b51965728e622414834618830c2),(334,p 0xc98b51955320e61e394824418820c2),(666,p 0xc98b51755120e61e314824418820c2)] ?_
  decide +kernel

theorem step21563 : Forces 13 101 9 [1,2,0,4,0,0,7,0,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step21564 : Forces 13 101 9 [1,2,8,4,0,0,7,0,0,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step21565 : Forces 13 101 9 [1,2,0,4,8,0,7,0,0,6,0,5] [] Required := by
  refine priced 10002 [(155,p 0x64c5a8cb25a0e54931441883c718838c2),(620,p 0x64c5a8cb24a0e4c831439882c518828c2),(233,p 0x64c5a8caa4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step21566 : Forces 13 101 9 [1,2,0,4,0,8,7,0,0,6,0,5] [] Required := by
  refine priced 10002 [(1250,p 0x64c5a8caa4a0e21061e394824418820c2),(417,p 0x64c5a8aa6420e21061e394824418820c2),(833,p 0xb5ac4210)] ?_
  decide +kernel

theorem step21567 : Forces 13 101 9 [1,2,0,4,0,0,7,8,0,6,0,5] [] Required := by
  refine priced 33 [(3,p 0x64c5a8c96940a49c9a239482c518828c2),(1,p 0x3262d45494a089a294824418820c2),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step21568 : Forces 13 101 9 [1,2,0,4,0,0,7,0,8,6,0,5] [] Required := by
  refine priced 10001 [(556,p 0x64c5a862d264b41c99e39482c518828c2),(555,p 0x64c5a862d254a41c89e39482c518828c2)] ?_
  decide +kernel

theorem step49013 : Forces 13 101 10 [1,2,0,4,0,0,7,0,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49014 : Forces 13 101 10 [1,2,9,4,0,0,7,0,0,6,8,5] [] Required := by
  refine collision 2 4 10 12 13 ?_
  decide +kernel

theorem step49015 : Forces 13 101 10 [1,2,0,4,9,0,7,0,0,6,8,5] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step99687 : Forces 13 101 11 [1,2,0,4,0,9,7,0,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step99688 : Forces 13 101 11 [1,2,10,4,0,9,7,0,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step99689 : Forces 13 101 11 [1,2,0,4,10,9,7,0,0,6,8,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step165684 : Forces 13 101 12 [1,2,0,4,0,9,7,10,0,6,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165685 : Forces 13 101 12 [1,2,11,4,0,9,7,10,0,6,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165686 : Forces 13 101 12 [1,2,0,4,11,9,7,10,0,6,8,5] [] Required := by
  refine priced 10003 [(455,p 0xc98940a49c4a4c2c518828c2),(227,p 0x64a4a04a4e2c518820c2),(227,p 0x64a4a04a4e24418820c2),(455,p 0x2e4a5024418820c2)] ?_
  decide +kernel

theorem step165687 : Forces 13 101 12 [1,2,0,4,0,9,7,10,11,6,8,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step99690 : Forces 13 101 11 [1,2,0,4,0,9,7,10,0,6,8,5] [] Required := by
  refine splitGap ?_ step165684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165685⟩, True.intro⟩, step165686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99691 : Forces 13 101 11 [1,2,0,4,0,9,7,0,10,6,8,5] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step49016 : Forces 13 101 10 [1,2,0,4,0,9,7,0,0,6,8,5] [] Required := by
  refine splitGap ?_ step99687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99688⟩, True.intro⟩, step99689⟩, True.intro⟩, True.intro⟩, step99690⟩, step99691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99692 : Forces 13 101 11 [1,2,0,4,0,0,7,9,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99693 : Forces 13 101 11 [1,2,10,4,0,0,7,9,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step99694 : Forces 13 101 11 [1,2,0,4,10,0,7,9,0,6,8,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step165688 : Forces 13 101 12 [1,2,0,4,0,10,7,9,0,6,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165689 : Forces 13 101 12 [1,2,11,4,0,10,7,9,0,6,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step165690 : Forces 13 101 12 [1,2,0,4,11,10,7,9,0,6,8,5] [] Required := by
  refine priced 9996 [(345,p 0xc98940a49c4a4c34518828c2),(345,p 0x64b4a0524e34518828c2),(344,p 0x64b4a0524e2c518828c2)] ?_
  decide +kernel

theorem step165691 : Forces 13 101 12 [1,2,0,4,0,10,7,9,11,6,8,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step99695 : Forces 13 101 11 [1,2,0,4,0,10,7,9,0,6,8,5] [] Required := by
  refine splitGap ?_ step165688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165689⟩, True.intro⟩, step165690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99696 : Forces 13 101 11 [1,2,0,4,0,0,7,9,10,6,8,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step49017 : Forces 13 101 10 [1,2,0,4,0,0,7,9,0,6,8,5] [] Required := by
  refine splitGap ?_ step99692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99693⟩, True.intro⟩, step99694⟩, step99695⟩, True.intro⟩, True.intro⟩, step99696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49018 : Forces 13 101 10 [1,2,0,4,0,0,7,0,9,6,8,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step21569 : Forces 13 101 9 [1,2,0,4,0,0,7,0,0,6,8,5] [] Required := by
  refine splitGap ?_ step49013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49014⟩, True.intro⟩, step49015⟩, step49016⟩, True.intro⟩, step49017⟩, step49018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10153 : Forces 13 101 8 [1,2,0,4,0,0,7,0,0,6,0,5] [] Required := by
  refine splitGap ?_ step21563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21564⟩, True.intro⟩, step21565⟩, step21566⟩, True.intro⟩, step21567⟩, step21568⟩, True.intro⟩, step21569⟩, True.intro⟩
  decide +kernel

theorem step10154 : Forces 13 101 8 [1,2,0,4,0,0,0,7,0,6,0,5] [] Required := by
  refine priced 10001 [(182,p 0xc98b51931282a9a2414834518828c2),(182,p 0xc98b51931282a9a241482c518828c2),(363,p 0xc98b5192d282a8a239482c518828c2),(546,p 0xc98b51729282289a314824418820c2),(545,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step10155 : Forces 13 101 8 [1,2,0,4,0,0,0,0,7,6,0,5] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4caa89e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step21570 : Forces 13 101 9 [1,2,0,4,0,0,0,0,0,6,7,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step21571 : Forces 13 101 9 [1,2,8,4,0,0,0,0,0,6,7,5] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step21572 : Forces 13 101 9 [1,2,0,4,8,0,0,0,0,6,7,5] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step49019 : Forces 13 101 10 [1,2,0,4,0,8,0,0,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49020 : Forces 13 101 10 [1,2,9,4,0,8,0,0,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49021 : Forces 13 101 10 [1,2,0,4,9,8,0,0,0,6,7,5] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step99697 : Forces 13 101 11 [1,2,0,4,0,8,9,0,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step99698 : Forces 13 101 11 [1,2,10,4,0,8,9,0,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99699 : Forces 13 101 11 [1,2,0,4,10,8,9,0,0,6,7,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step165692 : Forces 13 101 12 [1,2,0,4,0,8,9,10,0,6,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165693 : Forces 13 101 12 [1,2,11,4,0,8,9,10,0,6,7,5] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step165694 : Forces 13 101 12 [1,2,0,4,11,8,9,10,0,6,7,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step165695 : Forces 13 101 12 [1,2,0,4,0,8,9,10,11,6,7,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step99700 : Forces 13 101 11 [1,2,0,4,0,8,9,10,0,6,7,5] [] Required := by
  refine splitGap ?_ step165692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165693⟩, True.intro⟩, step165694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99701 : Forces 13 101 11 [1,2,0,4,0,8,9,0,10,6,7,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49022 : Forces 13 101 10 [1,2,0,4,0,8,9,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step99697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99698⟩, True.intro⟩, step99699⟩, True.intro⟩, True.intro⟩, step99700⟩, step99701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99702 : Forces 13 101 11 [1,2,0,4,0,8,0,9,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99703 : Forces 13 101 11 [1,2,10,4,0,8,0,9,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99704 : Forces 13 101 11 [1,2,0,4,10,8,0,9,0,6,7,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step99705 : Forces 13 101 11 [1,2,0,4,0,8,10,9,0,6,7,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step99706 : Forces 13 101 11 [1,2,0,4,0,8,0,9,10,6,7,5] [] Required := by
  refine priced 10002 [(278,p 0x1324e622394824418820c2),(1389,p 0x1120e61e314824418820c2),(277,p 0xf1ce61a3148)] ?_
  decide +kernel

theorem step49023 : Forces 13 101 10 [1,2,0,4,0,8,0,9,0,6,7,5] [] Required := by
  refine splitGap ?_ step99702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99703⟩, True.intro⟩, step99704⟩, True.intro⟩, step99705⟩, True.intro⟩, step99706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49024 : Forces 13 101 10 [1,2,0,4,0,8,0,0,9,6,7,5] [] Required := by
  refine priced 10002 [(238,p 0x65524e622414834618830c2),(952,p 0x55320e61e394824418820c2),(239,p 0x5511ce61a314824418820c2)] ?_
  decide +kernel

theorem step21573 : Forces 13 101 9 [1,2,0,4,0,8,0,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step49019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49020⟩, True.intro⟩, step49021⟩, True.intro⟩, step49022⟩, step49023⟩, step49024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49025 : Forces 13 101 10 [1,2,0,4,0,0,8,0,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49026 : Forces 13 101 10 [1,2,9,4,0,0,8,0,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49027 : Forces 13 101 10 [1,2,0,4,9,0,8,0,0,6,7,5] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step99707 : Forces 13 101 11 [1,2,0,4,0,9,8,0,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step99708 : Forces 13 101 11 [1,2,10,4,0,9,8,0,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99709 : Forces 13 101 11 [1,2,0,4,10,9,8,0,0,6,7,5] [] Required := by
  refine priced 9 [(1,p 0x32b948388418420a2c518828c2)] ?_
  decide +kernel

theorem step99710 : Forces 13 101 11 [1,2,0,4,0,9,8,10,0,6,7,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step99711 : Forces 13 101 11 [1,2,0,4,0,9,8,0,10,6,7,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49028 : Forces 13 101 10 [1,2,0,4,0,9,8,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step99707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99708⟩, True.intro⟩, step99709⟩, True.intro⟩, True.intro⟩, step99710⟩, step99711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99712 : Forces 13 101 11 [1,2,0,4,0,0,8,9,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99713 : Forces 13 101 11 [1,2,10,4,0,0,8,9,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99714 : Forces 13 101 11 [1,2,0,4,10,0,8,9,0,6,7,5] [] Required := by
  refine priced 28 [(1,p 0x64c4a05a4e4c8314418834518828c2),(1,p 0x64b4a0524e44831441882c518828c2),(1,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step99715 : Forces 13 101 11 [1,2,0,4,0,10,8,9,0,6,7,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step99716 : Forces 13 101 11 [1,2,0,4,0,0,8,9,10,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step49029 : Forces 13 101 10 [1,2,0,4,0,0,8,9,0,6,7,5] [] Required := by
  refine splitGap ?_ step99712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99713⟩, True.intro⟩, step99714⟩, step99715⟩, True.intro⟩, True.intro⟩, step99716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49030 : Forces 13 101 10 [1,2,0,4,0,0,8,0,9,6,7,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step21574 : Forces 13 101 9 [1,2,0,4,0,0,8,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step49025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49026⟩, True.intro⟩, step49027⟩, step49028⟩, True.intro⟩, step49029⟩, step49030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49031 : Forces 13 101 10 [1,2,0,4,0,0,0,8,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step49032 : Forces 13 101 10 [1,2,9,4,0,0,0,8,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49033 : Forces 13 101 10 [1,2,0,4,9,0,0,8,0,6,7,5] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step99717 : Forces 13 101 11 [1,2,0,4,0,9,0,8,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99718 : Forces 13 101 11 [1,2,10,4,0,9,0,8,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99719 : Forces 13 101 11 [1,2,0,4,10,9,0,8,0,6,7,5] [] Required := by
  refine priced 21 [(1,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step99720 : Forces 13 101 11 [1,2,0,4,0,9,10,8,0,6,7,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step99721 : Forces 13 101 11 [1,2,0,4,0,9,0,8,10,6,7,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step49034 : Forces 13 101 10 [1,2,0,4,0,9,0,8,0,6,7,5] [] Required := by
  refine splitGap ?_ step99717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99718⟩, True.intro⟩, step99719⟩, True.intro⟩, step99720⟩, True.intro⟩, step99721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99722 : Forces 13 101 11 [1,2,0,4,0,0,9,8,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99723 : Forces 13 101 11 [1,2,10,4,0,0,9,8,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99724 : Forces 13 101 11 [1,2,0,4,10,0,9,8,0,6,7,5] [] Required := by
  refine priced 28 [(1,p 0x64c4a05a4e4c8314418834518828c2),(1,p 0x64b4a0524e44831441882c518828c2),(1,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step165696 : Forces 13 101 12 [1,2,0,4,0,10,9,8,0,6,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165697 : Forces 13 101 12 [1,2,11,4,0,10,9,8,0,6,7,5] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step165698 : Forces 13 101 12 [1,2,0,4,11,10,9,8,0,6,7,5] [] Required := by
  refine priced 9996 [(345,p 0xc98940a49c4a4c34518828c2),(345,p 0x64b4a0524e34518828c2),(344,p 0x64b4a0524e2c518828c2)] ?_
  decide +kernel

theorem step165699 : Forces 13 101 12 [1,2,0,4,0,10,9,8,11,6,7,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step99725 : Forces 13 101 11 [1,2,0,4,0,10,9,8,0,6,7,5] [] Required := by
  refine splitGap ?_ step165696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165697⟩, True.intro⟩, step165698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99726 : Forces 13 101 11 [1,2,0,4,0,0,9,8,10,6,7,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step49035 : Forces 13 101 10 [1,2,0,4,0,0,9,8,0,6,7,5] [] Required := by
  refine splitGap ?_ step99722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99723⟩, True.intro⟩, step99724⟩, step99725⟩, True.intro⟩, True.intro⟩, step99726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49036 : Forces 13 101 10 [1,2,0,4,0,0,0,8,9,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step21575 : Forces 13 101 9 [1,2,0,4,0,0,0,8,0,6,7,5] [] Required := by
  refine splitGap ?_ step49031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49032⟩, True.intro⟩, step49033⟩, step49034⟩, step49035⟩, True.intro⟩, step49036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21576 : Forces 13 101 9 [1,2,0,4,0,0,0,0,8,6,7,5] [] Required := by
  refine priced 8 [(1,p 0xba699e39482c518820c2)] ?_
  decide +kernel

theorem step10156 : Forces 13 101 8 [1,2,0,4,0,0,0,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step21570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21571⟩, True.intro⟩, step21572⟩, step21573⟩, step21574⟩, step21575⟩, step21576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4066 : Forces 13 101 7 [1,2,0,4,0,0,0,0,0,6,0,5] [] Required := by
  refine splitGap ?_ step10149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10150⟩, True.intro⟩, step10151⟩, step10152⟩, step10153⟩, step10154⟩, step10155⟩, True.intro⟩, step10156⟩, True.intro⟩
  decide +kernel

theorem step10157 : Forces 13 101 8 [1,2,0,4,0,0,0,0,0,0,6,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step10158 : Forces 13 101 8 [1,2,7,4,0,0,0,0,0,0,6,5] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step10159 : Forces 13 101 8 [1,2,0,4,7,0,0,0,0,0,6,5] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step21577 : Forces 13 101 9 [1,2,0,4,0,7,0,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step21578 : Forces 13 101 9 [1,2,8,4,0,7,0,0,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21579 : Forces 13 101 9 [1,2,0,4,8,7,0,0,0,0,6,5] [] Required := by
  refine priced 9999 [(526,p 0x32cb2a92730839441c834618830c2),(176,p 0x32cae992730839441c834618830c2),(175,p 0x32cae990730739439c82c518828c2),(702,p 0x2e9a239ce),(526,p 0x5494a439ce)] ?_
  decide +kernel

theorem step49037 : Forces 13 101 10 [1,2,0,4,0,7,8,0,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step49038 : Forces 13 101 10 [1,2,9,4,0,7,8,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49039 : Forces 13 101 10 [1,2,0,4,9,7,8,0,0,0,6,5] [] Required := by
  refine priced 10004 [(455,p 0x19659290712830841442082c518828c2),(227,p 0x65954941c420c2c518820c2),(227,p 0x65954941c420c24418820c2),(455,p 0x6574c841c420c24418820c2)] ?_
  decide +kernel

theorem step99727 : Forces 13 101 11 [1,2,0,4,0,7,8,9,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step99728 : Forces 13 101 11 [1,2,10,4,0,7,8,9,0,0,6,5] [] Required := by
  refine collision 0 4 6 8 17 ?_
  decide +kernel

theorem step99729 : Forces 13 101 11 [1,2,0,4,10,7,8,9,0,0,6,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step99730 : Forces 13 101 11 [1,2,0,4,0,7,8,9,10,0,6,5] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c5205a8e294626414834618830c2),(625,p 0x32629229481e394824418820c2),(625,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step253067 : Forces 13 101 13 [1,2,0,4,0,7,8,9,0,10,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253068 : Forces 13 101 13 [1,2,12,4,0,7,8,9,0,10,6,5] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step253069 : Forces 13 101 13 [1,2,0,4,12,7,8,9,0,10,6,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step253070 : Forces 13 101 13 [1,2,0,4,0,7,8,9,12,10,6,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step165700 : Forces 13 101 12 [1,2,0,4,0,7,8,9,0,10,6,5] [] Required := by
  refine splitGap ?_ step253067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253068⟩, True.intro⟩, step253069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99731 : Forces 13 101 11 [1,2,0,4,0,7,8,9,0,10,6,5] [] Required := by
  refine advance 10 12 ?_ step165700
  decide +kernel

theorem step49040 : Forces 13 101 10 [1,2,0,4,0,7,8,9,0,0,6,5] [] Required := by
  refine splitGap ?_ step99727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99728⟩, True.intro⟩, step99729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99730⟩, step99731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49041 : Forces 13 101 10 [1,2,0,4,0,7,8,0,9,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step49042 : Forces 13 101 10 [1,2,0,4,0,7,8,0,0,9,6,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step21580 : Forces 13 101 9 [1,2,0,4,0,7,8,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step49037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49038⟩, True.intro⟩, step49039⟩, True.intro⟩, True.intro⟩, step49040⟩, step49041⟩, step49042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49043 : Forces 13 101 10 [1,2,0,4,0,7,0,8,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49044 : Forces 13 101 10 [1,2,9,4,0,7,0,8,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49045 : Forces 13 101 10 [1,2,0,4,9,7,0,8,0,0,6,5] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step99732 : Forces 13 101 11 [1,2,0,4,0,7,9,8,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step99733 : Forces 13 101 11 [1,2,10,4,0,7,9,8,0,0,6,5] [] Required := by
  refine collision 0 4 6 8 17 ?_
  decide +kernel

theorem step99734 : Forces 13 101 11 [1,2,0,4,10,7,9,8,0,0,6,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step253071 : Forces 13 101 13 [1,2,0,4,0,7,9,8,10,0,6,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253072 : Forces 13 101 13 [1,2,12,4,0,7,9,8,10,0,6,5] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step253073 : Forces 13 101 13 [1,2,0,4,12,7,9,8,10,0,6,5] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step253074 : Forces 13 101 13 [1,2,0,4,0,7,9,8,10,12,6,5] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step165701 : Forces 13 101 12 [1,2,0,4,0,7,9,8,10,0,6,5] [] Required := by
  refine splitGap ?_ step253071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253072⟩, True.intro⟩, step253073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99735 : Forces 13 101 11 [1,2,0,4,0,7,9,8,10,0,6,5] [] Required := by
  refine advance 10 12 ?_ step165701
  decide +kernel

theorem step99736 : Forces 13 101 11 [1,2,0,4,0,7,9,8,0,10,6,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step49046 : Forces 13 101 10 [1,2,0,4,0,7,9,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step99732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99733⟩, True.intro⟩, step99734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99735⟩, step99736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99737 : Forces 13 101 11 [1,2,0,4,0,7,0,8,9,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99738 : Forces 13 101 11 [1,2,10,4,0,7,0,8,9,0,6,5] [] Required := by
  refine collision 0 4 7 9 17 ?_
  decide +kernel

theorem step99739 : Forces 13 101 11 [1,2,0,4,10,7,0,8,9,0,6,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step99740 : Forces 13 101 11 [1,2,0,4,0,7,10,8,9,0,6,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step99741 : Forces 13 101 11 [1,2,0,4,0,7,0,8,9,10,6,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49047 : Forces 13 101 10 [1,2,0,4,0,7,0,8,9,0,6,5] [] Required := by
  refine splitGap ?_ step99737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99738⟩, True.intro⟩, step99739⟩, True.intro⟩, step99740⟩, True.intro⟩, True.intro⟩, step99741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99742 : Forces 13 101 11 [1,2,0,4,0,7,0,8,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99743 : Forces 13 101 11 [1,2,10,4,0,7,0,8,0,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step99744 : Forces 13 101 11 [1,2,0,4,10,7,0,8,0,9,6,5] [] Required := by
  refine priced 21 [(1,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step253075 : Forces 13 101 13 [1,2,0,4,0,7,10,8,0,9,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253076 : Forces 13 101 13 [1,2,12,4,0,7,10,8,0,9,6,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step253077 : Forces 13 101 13 [1,2,0,4,12,7,10,8,0,9,6,5] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step253078 : Forces 13 101 13 [1,2,0,4,0,7,10,8,12,9,6,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step165702 : Forces 13 101 12 [1,2,0,4,0,7,10,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step253075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253076⟩, True.intro⟩, step253077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99745 : Forces 13 101 11 [1,2,0,4,0,7,10,8,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165702
  decide +kernel

theorem step99746 : Forces 13 101 11 [1,2,0,4,0,7,0,8,10,9,6,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49048 : Forces 13 101 10 [1,2,0,4,0,7,0,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step99742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99743⟩, True.intro⟩, step99744⟩, True.intro⟩, step99745⟩, True.intro⟩, step99746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21581 : Forces 13 101 9 [1,2,0,4,0,7,0,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step49043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49044⟩, True.intro⟩, step49045⟩, True.intro⟩, step49046⟩, True.intro⟩, step49047⟩, step49048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49049 : Forces 13 101 10 [1,2,0,4,0,7,0,0,8,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49050 : Forces 13 101 10 [1,2,9,4,0,7,0,0,8,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49051 : Forces 13 101 10 [1,2,0,4,9,7,0,0,8,0,6,5] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step49052 : Forces 13 101 10 [1,2,0,4,0,7,9,0,8,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step99747 : Forces 13 101 11 [1,2,0,4,0,7,0,9,8,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99748 : Forces 13 101 11 [1,2,10,4,0,7,0,9,8,0,6,5] [] Required := by
  refine collision 0 4 7 9 17 ?_
  decide +kernel

theorem step99749 : Forces 13 101 11 [1,2,0,4,10,7,0,9,8,0,6,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step99750 : Forces 13 101 11 [1,2,0,4,0,7,10,9,8,0,6,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step99751 : Forces 13 101 11 [1,2,0,4,0,7,0,9,8,10,6,5] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step49053 : Forces 13 101 10 [1,2,0,4,0,7,0,9,8,0,6,5] [] Required := by
  refine splitGap ?_ step99747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99748⟩, True.intro⟩, step99749⟩, True.intro⟩, step99750⟩, True.intro⟩, True.intro⟩, step99751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49054 : Forces 13 101 10 [1,2,0,4,0,7,0,0,8,9,6,5] [] Required := by
  refine priced 10004 [(455,p 0x65524e622394834518828c2),(681,p 0x55320e61e394824418820c2),(228,p 0x5511ce61a314824418820c2)] ?_
  decide +kernel

theorem step21582 : Forces 13 101 9 [1,2,0,4,0,7,0,0,8,0,6,5] [] Required := by
  refine splitGap ?_ step49049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49050⟩, True.intro⟩, step49051⟩, True.intro⟩, step49052⟩, step49053⟩, True.intro⟩, step49054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49055 : Forces 13 101 10 [1,2,0,4,0,7,0,0,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49056 : Forces 13 101 10 [1,2,9,4,0,7,0,0,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49057 : Forces 13 101 10 [1,2,0,4,9,7,0,0,0,8,6,5] [] Required := by
  refine priced 10002 [(556,p 0xcb2a92730839441c834618830c2),(555,p 0xcaa990730739439c824418820c2)] ?_
  decide +kernel

theorem step99752 : Forces 13 101 11 [1,2,0,4,0,7,9,0,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step99753 : Forces 13 101 11 [1,2,10,4,0,7,9,0,0,8,6,5] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step99754 : Forces 13 101 11 [1,2,0,4,10,7,9,0,0,8,6,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step99755 : Forces 13 101 11 [1,2,0,4,0,7,9,10,0,8,6,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step99756 : Forces 13 101 11 [1,2,0,4,0,7,9,0,10,8,6,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49058 : Forces 13 101 10 [1,2,0,4,0,7,9,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step99752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99753⟩, True.intro⟩, step99754⟩, True.intro⟩, True.intro⟩, step99755⟩, step99756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99757 : Forces 13 101 11 [1,2,0,4,0,7,0,9,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99758 : Forces 13 101 11 [1,2,10,4,0,7,0,9,0,8,6,5] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step99759 : Forces 13 101 11 [1,2,0,4,10,7,0,9,0,8,6,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step99760 : Forces 13 101 11 [1,2,0,4,0,7,10,9,0,8,6,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step99761 : Forces 13 101 11 [1,2,0,4,0,7,0,9,10,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step49059 : Forces 13 101 10 [1,2,0,4,0,7,0,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step99757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99758⟩, True.intro⟩, step99759⟩, True.intro⟩, step99760⟩, True.intro⟩, step99761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49060 : Forces 13 101 10 [1,2,0,4,0,7,0,0,9,8,6,5] [] Required := by
  refine priced 10004 [(455,p 0x65524e622394834518828c2),(681,p 0x55320e61e394824418820c2),(228,p 0x5511ce61a314824418820c2)] ?_
  decide +kernel

theorem step21583 : Forces 13 101 9 [1,2,0,4,0,7,0,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step49055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49056⟩, True.intro⟩, step49057⟩, True.intro⟩, step49058⟩, step49059⟩, step49060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10160 : Forces 13 101 8 [1,2,0,4,0,7,0,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step21577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21578⟩, True.intro⟩, step21579⟩, True.intro⟩, step21580⟩, step21581⟩, step21582⟩, step21583⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
