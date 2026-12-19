import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19212 : Forces 13 101 8 [1,0,0,0,0,4,6,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92838941889e5962882),(1,p 0xcb2992838841879a4922082),(1,p 0x6534c841c69638e1882)] ?_
  decide +kernel

theorem step88388 : Forces 13 101 10 [1,7,0,0,0,4,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step230148 : Forces 13 101 12 [1,7,9,0,0,4,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step324105 : Forces 13 101 13 [1,7,9,11,0,4,6,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step324106 : Forces 13 101 13 [1,7,9,11,12,4,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step391084 : Forces 13 101 14 [1,7,9,11,0,4,6,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step391085 : Forces 13 101 14 [1,7,9,11,13,4,6,12,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step426466 : Forces 13 101 15 [1,7,9,11,0,4,6,12,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426467 : Forces 13 101 15 [1,7,9,11,14,4,6,12,13,0,3,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step426468 : Forces 13 101 15 [1,7,9,11,0,4,6,12,13,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step391086 : Forces 13 101 14 [1,7,9,11,0,4,6,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step426466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391087 : Forces 13 101 14 [1,7,9,11,0,4,6,12,0,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step324107 : Forces 13 101 13 [1,7,9,11,0,4,6,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step391084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391086⟩, step391087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391088 : Forces 13 101 14 [1,7,9,11,0,4,6,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391089 : Forces 13 101 14 [1,7,9,11,13,4,6,0,12,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step426469 : Forces 13 101 15 [1,7,9,11,0,4,6,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426470 : Forces 13 101 15 [1,7,9,11,14,4,6,13,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step426471 : Forces 13 101 15 [1,7,9,11,0,4,6,13,12,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step391090 : Forces 13 101 14 [1,7,9,11,0,4,6,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step426469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391091 : Forces 13 101 14 [1,7,9,11,0,4,6,0,12,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step324108 : Forces 13 101 13 [1,7,9,11,0,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step391088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391089⟩, True.intro⟩, True.intro⟩, step391090⟩, True.intro⟩, step391091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324109 : Forces 13 101 13 [1,7,9,11,0,4,6,0,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230149 : Forces 13 101 12 [1,7,9,11,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step324105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324106⟩, True.intro⟩, True.intro⟩, step324107⟩, step324108⟩, step324109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324110 : Forces 13 101 13 [1,7,9,0,11,4,6,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step324111 : Forces 13 101 13 [1,7,9,12,11,4,6,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step324112 : Forces 13 101 13 [1,7,9,0,11,4,6,12,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step391092 : Forces 13 101 14 [1,7,9,0,11,4,6,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426472 : Forces 13 101 15 [1,7,9,13,11,4,6,0,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426473 : Forces 13 101 15 [1,7,9,13,11,4,6,14,12,0,3,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step426474 : Forces 13 101 15 [1,7,9,13,11,4,6,0,12,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step391093 : Forces 13 101 14 [1,7,9,13,11,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step426472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426473⟩, True.intro⟩, step426474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426475 : Forces 13 101 15 [1,7,9,0,11,4,6,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426476 : Forces 13 101 15 [1,7,9,14,11,4,6,13,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step426477 : Forces 13 101 15 [1,7,9,0,11,4,6,13,12,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step391094 : Forces 13 101 14 [1,7,9,0,11,4,6,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step426475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391095 : Forces 13 101 14 [1,7,9,0,11,4,6,0,12,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step324113 : Forces 13 101 13 [1,7,9,0,11,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step391092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391094⟩, True.intro⟩, step391095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324114 : Forces 13 101 13 [1,7,9,0,11,4,6,0,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230150 : Forces 13 101 12 [1,7,9,0,11,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step324110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324112⟩, step324113⟩, step324114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230151 : Forces 13 101 12 [1,7,9,0,0,4,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step324115 : Forces 13 101 13 [1,7,9,0,0,4,6,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step391096 : Forces 13 101 14 [1,7,9,12,0,4,6,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391097 : Forces 13 101 14 [1,7,9,12,13,4,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step426478 : Forces 13 101 15 [1,7,9,12,0,4,6,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426479 : Forces 13 101 15 [1,7,9,12,14,4,6,13,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step426480 : Forces 13 101 15 [1,7,9,12,0,4,6,13,11,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step391098 : Forces 13 101 14 [1,7,9,12,0,4,6,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step426478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391099 : Forces 13 101 14 [1,7,9,12,0,4,6,0,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step324116 : Forces 13 101 13 [1,7,9,12,0,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step391096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391097⟩, True.intro⟩, True.intro⟩, step391098⟩, True.intro⟩, step391099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324117 : Forces 13 101 13 [1,7,9,0,12,4,6,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step391100 : Forces 13 101 14 [1,7,9,0,0,4,6,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step391101 : Forces 13 101 14 [1,7,9,13,0,4,6,12,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step391102 : Forces 13 101 14 [1,7,9,0,13,4,6,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step391103 : Forces 13 101 14 [1,7,9,0,0,4,6,12,11,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step324118 : Forces 13 101 13 [1,7,9,0,0,4,6,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step391100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391101⟩, step391102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324119 : Forces 13 101 13 [1,7,9,0,0,4,6,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230152 : Forces 13 101 12 [1,7,9,0,0,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step324115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324116⟩, step324117⟩, True.intro⟩, True.intro⟩, step324118⟩, True.intro⟩, step324119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230153 : Forces 13 101 12 [1,7,9,0,0,4,6,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150732 : Forces 13 101 11 [1,7,9,0,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230149⟩, step230150⟩, True.intro⟩, True.intro⟩, step230151⟩, step230152⟩, step230153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88389 : Forces 13 101 10 [1,7,9,0,0,4,6,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150732
  decide +kernel

theorem step230154 : Forces 13 101 12 [1,7,0,9,0,4,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step324120 : Forces 13 101 13 [1,7,11,9,0,4,6,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step391104 : Forces 13 101 14 [1,7,11,9,12,4,6,0,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step391105 : Forces 13 101 14 [1,7,11,9,12,4,6,13,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step426481 : Forces 13 101 15 [1,7,11,9,12,4,6,0,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426482 : Forces 13 101 15 [1,7,11,9,12,4,6,14,13,0,3,2] [] Required := by
  refine collision 1 4 7 9 27 ?_
  decide +kernel

theorem step426483 : Forces 13 101 15 [1,7,11,9,12,4,6,0,13,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391106 : Forces 13 101 14 [1,7,11,9,12,4,6,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step426481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426482⟩, True.intro⟩, step426483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391107 : Forces 13 101 14 [1,7,11,9,12,4,6,0,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324121 : Forces 13 101 13 [1,7,11,9,12,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step391104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391105⟩, step391106⟩, step391107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324122 : Forces 13 101 13 [1,7,11,9,0,4,6,12,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step391108 : Forces 13 101 14 [1,7,11,9,0,4,6,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step426484 : Forces 13 101 15 [1,7,11,9,13,4,6,0,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426485 : Forces 13 101 15 [1,7,11,9,13,4,6,14,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 26 ?_
  decide +kernel

theorem step426486 : Forces 13 101 15 [1,7,11,9,13,4,6,0,12,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391109 : Forces 13 101 14 [1,7,11,9,13,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step426484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426485⟩, True.intro⟩, step426486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391110 : Forces 13 101 14 [1,7,11,9,0,4,6,13,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step391111 : Forces 13 101 14 [1,7,11,9,0,4,6,0,12,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324123 : Forces 13 101 13 [1,7,11,9,0,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step391108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391109⟩, True.intro⟩, True.intro⟩, step391110⟩, True.intro⟩, step391111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391112 : Forces 13 101 14 [1,7,11,9,0,4,6,0,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x65925071283111ca40a51852882942),(1,p 0xca64a0e21061e3148),(1,p 0x4d321071a2948)] ?_
  decide +kernel

theorem step391113 : Forces 13 101 14 [1,7,11,9,13,4,6,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step391114 : Forces 13 101 14 [1,7,11,9,0,4,6,13,0,12,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step391115 : Forces 13 101 14 [1,7,11,9,0,4,6,0,13,12,3,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step324124 : Forces 13 101 13 [1,7,11,9,0,4,6,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step391112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391113⟩, True.intro⟩, True.intro⟩, step391114⟩, step391115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230155 : Forces 13 101 12 [1,7,11,9,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step324120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324121⟩, True.intro⟩, True.intro⟩, step324122⟩, step324123⟩, step324124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324125 : Forces 13 101 13 [1,7,0,9,11,4,6,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step324126 : Forces 13 101 13 [1,7,12,9,11,4,6,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step391116 : Forces 13 101 14 [1,7,0,9,11,4,6,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step391117 : Forces 13 101 14 [1,7,13,9,11,4,6,12,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step426487 : Forces 13 101 15 [1,7,0,9,11,4,6,12,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426488 : Forces 13 101 15 [1,7,14,9,11,4,6,12,13,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step426489 : Forces 13 101 15 [1,7,0,9,11,4,6,12,13,14,3,2] [] Required := by
  refine collision 3 7 8 11 30 ?_
  decide +kernel

theorem step391118 : Forces 13 101 14 [1,7,0,9,11,4,6,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step426487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391119 : Forces 13 101 14 [1,7,0,9,11,4,6,12,0,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step324127 : Forces 13 101 13 [1,7,0,9,11,4,6,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step391116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391118⟩, step391119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391120 : Forces 13 101 14 [1,7,0,9,11,4,6,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391121 : Forces 13 101 14 [1,7,13,9,11,4,6,0,12,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step426490 : Forces 13 101 15 [1,7,0,9,11,4,6,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426491 : Forces 13 101 15 [1,7,14,9,11,4,6,13,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step426492 : Forces 13 101 15 [1,7,0,9,11,4,6,13,12,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step391122 : Forces 13 101 14 [1,7,0,9,11,4,6,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step426490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391123 : Forces 13 101 14 [1,7,0,9,11,4,6,0,12,13,3,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step324128 : Forces 13 101 13 [1,7,0,9,11,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step391120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391122⟩, True.intro⟩, step391123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324129 : Forces 13 101 13 [1,7,0,9,11,4,6,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230156 : Forces 13 101 12 [1,7,0,9,11,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step324125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324127⟩, step324128⟩, step324129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324130 : Forces 13 101 13 [1,7,0,9,0,4,6,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step324131 : Forces 13 101 13 [1,7,12,9,0,4,6,11,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step324132 : Forces 13 101 13 [1,7,0,9,12,4,6,11,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step391124 : Forces 13 101 14 [1,7,0,9,0,4,6,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391125 : Forces 13 101 14 [1,7,13,9,0,4,6,11,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step391126 : Forces 13 101 14 [1,7,0,9,13,4,6,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step426493 : Forces 13 101 15 [1,7,0,9,0,4,6,11,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426494 : Forces 13 101 15 [1,7,14,9,0,4,6,11,12,13,3,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step426495 : Forces 13 101 15 [1,7,0,9,14,4,6,11,12,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step391127 : Forces 13 101 14 [1,7,0,9,0,4,6,11,12,13,3,2] [] Required := by
  refine splitGap ?_ step426493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426494⟩, True.intro⟩, step426495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324133 : Forces 13 101 13 [1,7,0,9,0,4,6,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step391124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391125⟩, True.intro⟩, step391126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324134 : Forces 13 101 13 [1,7,0,9,0,4,6,11,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230157 : Forces 13 101 12 [1,7,0,9,0,4,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step324130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324131⟩, True.intro⟩, step324132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324133⟩, step324134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324135 : Forces 13 101 13 [1,7,0,9,0,4,6,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step391128 : Forces 13 101 14 [1,7,12,9,0,4,6,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step426496 : Forces 13 101 15 [1,7,12,9,13,4,6,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426497 : Forces 13 101 15 [1,7,12,9,13,4,6,14,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step426498 : Forces 13 101 15 [1,7,12,9,13,4,6,0,11,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step391129 : Forces 13 101 14 [1,7,12,9,13,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step426496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426497⟩, True.intro⟩, step426498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391130 : Forces 13 101 14 [1,7,12,9,0,4,6,13,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step391131 : Forces 13 101 14 [1,7,12,9,0,4,6,0,11,13,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step324136 : Forces 13 101 13 [1,7,12,9,0,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step391128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391129⟩, True.intro⟩, True.intro⟩, step391130⟩, True.intro⟩, step391131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391132 : Forces 13 101 14 [1,7,0,9,12,4,6,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391133 : Forces 13 101 14 [1,7,13,9,12,4,6,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step426499 : Forces 13 101 15 [1,7,0,9,12,4,6,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426500 : Forces 13 101 15 [1,7,14,9,12,4,6,13,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step426501 : Forces 13 101 15 [1,7,0,9,12,4,6,13,11,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step391134 : Forces 13 101 14 [1,7,0,9,12,4,6,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step426499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391135 : Forces 13 101 14 [1,7,0,9,12,4,6,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step324137 : Forces 13 101 13 [1,7,0,9,12,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step391132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391134⟩, True.intro⟩, step391135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391136 : Forces 13 101 14 [1,7,0,9,0,4,6,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391137 : Forces 13 101 14 [1,7,13,9,0,4,6,12,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step391138 : Forces 13 101 14 [1,7,0,9,13,4,6,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step391139 : Forces 13 101 14 [1,7,0,9,0,4,6,12,11,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step324138 : Forces 13 101 13 [1,7,0,9,0,4,6,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step391136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391137⟩, True.intro⟩, step391138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391140 : Forces 13 101 14 [1,7,0,9,0,4,6,0,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step426502 : Forces 13 101 15 [1,7,13,9,0,4,6,0,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step426503 : Forces 13 101 15 [1,7,13,9,14,4,6,0,11,12,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step426504 : Forces 13 101 15 [1,7,13,9,0,4,6,14,11,12,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step391141 : Forces 13 101 14 [1,7,13,9,0,4,6,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step426502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426503⟩, True.intro⟩, True.intro⟩, step426504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391142 : Forces 13 101 14 [1,7,0,9,13,4,6,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step391143 : Forces 13 101 14 [1,7,0,9,0,4,6,13,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step324139 : Forces 13 101 13 [1,7,0,9,0,4,6,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step391140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391141⟩, True.intro⟩, step391142⟩, True.intro⟩, True.intro⟩, step391143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230158 : Forces 13 101 12 [1,7,0,9,0,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step324135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324136⟩, True.intro⟩, step324137⟩, True.intro⟩, True.intro⟩, step324138⟩, True.intro⟩, step324139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324140 : Forces 13 101 13 [1,7,0,9,0,4,6,0,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step391144 : Forces 13 101 14 [1,7,12,9,0,4,6,0,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x65925071283111ca40a51852882942),(1,p 0xca64a0e21061e3148),(1,p 0x4d321071a2948)] ?_
  decide +kernel

theorem step391145 : Forces 13 101 14 [1,7,12,9,13,4,6,0,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e)] ?_
  decide +kernel

theorem step391146 : Forces 13 101 14 [1,7,12,9,0,4,6,13,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step391147 : Forces 13 101 14 [1,7,12,9,0,4,6,0,13,11,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step324141 : Forces 13 101 13 [1,7,12,9,0,4,6,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step391144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391145⟩, True.intro⟩, True.intro⟩, step391146⟩, step391147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324142 : Forces 13 101 13 [1,7,0,9,12,4,6,0,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step391148 : Forces 13 101 14 [1,7,0,9,0,4,6,12,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step391149 : Forces 13 101 14 [1,7,13,9,0,4,6,12,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step391150 : Forces 13 101 14 [1,7,0,9,13,4,6,12,0,11,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step442326 : Forces 13 101 16 [1,7,0,9,0,4,6,12,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step442327 : Forces 13 101 16 [1,7,15,9,0,4,6,12,13,11,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step442328 : Forces 13 101 16 [1,7,0,9,15,4,6,12,13,11,3,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step426505 : Forces 13 101 15 [1,7,0,9,0,4,6,12,13,11,3,2] [] Required := by
  refine splitGap ?_ step442326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442327⟩, True.intro⟩, step442328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391151 : Forces 13 101 14 [1,7,0,9,0,4,6,12,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426505
  decide +kernel

theorem step324143 : Forces 13 101 13 [1,7,0,9,0,4,6,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step391148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391149⟩, True.intro⟩, step391150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391152 : Forces 13 101 14 [1,7,0,9,0,4,6,0,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step442329 : Forces 13 101 16 [1,7,13,9,0,4,6,0,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step442330 : Forces 13 101 16 [1,7,13,9,15,4,6,0,12,11,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step442331 : Forces 13 101 16 [1,7,13,9,0,4,6,15,12,11,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step426506 : Forces 13 101 15 [1,7,13,9,0,4,6,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step442329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442330⟩, True.intro⟩, True.intro⟩, step442331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391153 : Forces 13 101 14 [1,7,13,9,0,4,6,0,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426506
  decide +kernel

theorem step391154 : Forces 13 101 14 [1,7,0,9,13,4,6,0,12,11,3,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step391155 : Forces 13 101 14 [1,7,0,9,0,4,6,13,12,11,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step324144 : Forces 13 101 13 [1,7,0,9,0,4,6,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step391152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391153⟩, True.intro⟩, step391154⟩, True.intro⟩, True.intro⟩, step391155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230159 : Forces 13 101 12 [1,7,0,9,0,4,6,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step324140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324141⟩, True.intro⟩, step324142⟩, True.intro⟩, True.intro⟩, step324143⟩, step324144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150733 : Forces 13 101 11 [1,7,0,9,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230155⟩, True.intro⟩, step230156⟩, True.intro⟩, True.intro⟩, step230157⟩, step230158⟩, step230159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88390 : Forces 13 101 10 [1,7,0,9,0,4,6,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150733
  decide +kernel

theorem step230160 : Forces 13 101 12 [1,7,0,0,9,4,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step230161 : Forces 13 101 12 [1,7,11,0,9,4,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step324145 : Forces 13 101 13 [1,7,0,11,9,4,6,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step324146 : Forces 13 101 13 [1,7,12,11,9,4,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step324147 : Forces 13 101 13 [1,7,0,11,9,4,6,12,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0xca64a501c318818c2),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step426507 : Forces 13 101 15 [1,7,0,11,9,4,6,0,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step442332 : Forces 13 101 16 [1,7,14,11,9,4,6,0,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442333 : Forces 13 101 16 [1,7,14,11,9,4,6,15,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step442334 : Forces 13 101 16 [1,7,14,11,9,4,6,0,12,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step426508 : Forces 13 101 15 [1,7,14,11,9,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step442332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442333⟩, True.intro⟩, step442334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426509 : Forces 13 101 15 [1,7,0,11,9,4,6,14,12,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step426510 : Forces 13 101 15 [1,7,0,11,9,4,6,0,12,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step391156 : Forces 13 101 14 [1,7,0,11,9,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step426507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426509⟩, True.intro⟩, step426510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324148 : Forces 13 101 13 [1,7,0,11,9,4,6,0,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391156
  decide +kernel

theorem step324149 : Forces 13 101 13 [1,7,0,11,9,4,6,0,0,12,3,2] [] Required := by
  refine priced 2 [(1,p 0x1344841c18c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step230162 : Forces 13 101 12 [1,7,0,11,9,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step324145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324147⟩, step324148⟩, step324149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230163 : Forces 13 101 12 [1,7,0,0,9,4,6,11,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x32992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step324150 : Forces 13 101 13 [1,7,0,0,9,4,6,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step324151 : Forces 13 101 13 [1,7,12,0,9,4,6,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step426511 : Forces 13 101 15 [1,7,0,12,9,4,6,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step426512 : Forces 13 101 15 [1,7,14,12,9,4,6,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step426513 : Forces 13 101 15 [1,7,0,12,9,4,6,14,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step426514 : Forces 13 101 15 [1,7,0,12,9,4,6,0,11,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step391157 : Forces 13 101 14 [1,7,0,12,9,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step426511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426513⟩, True.intro⟩, step426514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324152 : Forces 13 101 13 [1,7,0,12,9,4,6,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391157
  decide +kernel

theorem step426515 : Forces 13 101 15 [1,7,0,0,9,4,6,12,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step426516 : Forces 13 101 15 [1,7,14,0,9,4,6,12,11,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step426517 : Forces 13 101 15 [1,7,0,14,9,4,6,12,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step426518 : Forces 13 101 15 [1,7,0,0,9,4,6,12,11,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step391158 : Forces 13 101 14 [1,7,0,0,9,4,6,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step426515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426516⟩, step426517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324153 : Forces 13 101 13 [1,7,0,0,9,4,6,12,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step391158
  decide +kernel

theorem step324154 : Forces 13 101 13 [1,7,0,0,9,4,6,0,11,12,3,2] [] Required := by
  refine priced 2 [(1,p 0x1121071218c6),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step230164 : Forces 13 101 12 [1,7,0,0,9,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step324150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324151⟩, step324152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324153⟩, True.intro⟩, step324154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230165 : Forces 13 101 12 [1,7,0,0,9,4,6,0,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x32890838b1c318818c2),(1,p 0x2a890838b1c318818c2),(2,p 0x4d121071618c6)] ?_
  decide +kernel

theorem step150734 : Forces 13 101 11 [1,7,0,0,9,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230161⟩, step230162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230163⟩, step230164⟩, step230165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88391 : Forces 13 101 10 [1,7,0,0,9,4,6,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150734
  decide +kernel

theorem step230166 : Forces 13 101 12 [1,7,0,0,0,4,6,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step230167 : Forces 13 101 12 [1,7,11,0,0,4,6,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step324155 : Forces 13 101 13 [1,7,0,11,0,4,6,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step324156 : Forces 13 101 13 [1,7,12,11,0,4,6,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step391159 : Forces 13 101 14 [1,7,0,11,12,4,6,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step391160 : Forces 13 101 14 [1,7,13,11,12,4,6,9,0,0,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step391161 : Forces 13 101 14 [1,7,0,11,12,4,6,9,13,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step391162 : Forces 13 101 14 [1,7,0,11,12,4,6,9,0,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step324157 : Forces 13 101 13 [1,7,0,11,12,4,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step391159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391161⟩, step391162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391163 : Forces 13 101 14 [1,7,0,11,0,4,6,9,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391164 : Forces 13 101 14 [1,7,13,11,0,4,6,9,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step426519 : Forces 13 101 15 [1,7,0,11,13,4,6,9,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426520 : Forces 13 101 15 [1,7,14,11,13,4,6,9,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step426521 : Forces 13 101 15 [1,7,0,11,13,4,6,9,12,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step391165 : Forces 13 101 14 [1,7,0,11,13,4,6,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step426519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426522 : Forces 13 101 15 [1,7,0,11,0,4,6,9,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426523 : Forces 13 101 15 [1,7,14,11,0,4,6,9,12,13,3,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step426524 : Forces 13 101 15 [1,7,0,11,14,4,6,9,12,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step391166 : Forces 13 101 14 [1,7,0,11,0,4,6,9,12,13,3,2] [] Required := by
  refine splitGap ?_ step426522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426523⟩, True.intro⟩, step426524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324158 : Forces 13 101 13 [1,7,0,11,0,4,6,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step391163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391164⟩, True.intro⟩, step391165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324159 : Forces 13 101 13 [1,7,0,11,0,4,6,9,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step230168 : Forces 13 101 12 [1,7,0,11,0,4,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step324155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324156⟩, True.intro⟩, step324157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324158⟩, step324159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230169 : Forces 13 101 12 [1,7,0,0,11,4,6,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step324160 : Forces 13 101 13 [1,7,0,0,0,4,6,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step324161 : Forces 13 101 13 [1,7,12,0,0,4,6,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step391167 : Forces 13 101 14 [1,7,0,12,0,4,6,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391168 : Forces 13 101 14 [1,7,13,12,0,4,6,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426525 : Forces 13 101 15 [1,7,0,12,13,4,6,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426526 : Forces 13 101 15 [1,7,14,12,13,4,6,9,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step426527 : Forces 13 101 15 [1,7,0,12,13,4,6,9,11,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step391169 : Forces 13 101 14 [1,7,0,12,13,4,6,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step426525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426528 : Forces 13 101 15 [1,7,0,12,0,4,6,9,11,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426529 : Forces 13 101 15 [1,7,14,12,0,4,6,9,11,13,3,2] [] Required := by
  refine collision 1 4 7 10 33 ?_
  decide +kernel

theorem step426530 : Forces 13 101 15 [1,7,0,12,14,4,6,9,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step391170 : Forces 13 101 14 [1,7,0,12,0,4,6,9,11,13,3,2] [] Required := by
  refine splitGap ?_ step426528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426529⟩, True.intro⟩, step426530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324162 : Forces 13 101 13 [1,7,0,12,0,4,6,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step391167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391168⟩, True.intro⟩, step391169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391171 : Forces 13 101 14 [1,7,0,0,12,4,6,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step391172 : Forces 13 101 14 [1,7,13,0,12,4,6,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426531 : Forces 13 101 15 [1,7,0,13,12,4,6,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426532 : Forces 13 101 15 [1,7,14,13,12,4,6,9,11,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step426533 : Forces 13 101 15 [1,7,0,13,12,4,6,9,11,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step391173 : Forces 13 101 14 [1,7,0,13,12,4,6,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step426531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391174 : Forces 13 101 14 [1,7,0,0,12,4,6,9,11,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step324163 : Forces 13 101 13 [1,7,0,0,12,4,6,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step391171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391172⟩, step391173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324164 : Forces 13 101 13 [1,7,0,0,0,4,6,9,11,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step230170 : Forces 13 101 12 [1,7,0,0,0,4,6,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step324160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324161⟩, step324162⟩, step324163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230171 : Forces 13 101 12 [1,7,0,0,0,4,6,9,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x94a469218c6),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step150735 : Forces 13 101 11 [1,7,0,0,0,4,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step230166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230167⟩, step230168⟩, step230169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230170⟩, step230171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88392 : Forces 13 101 10 [1,7,0,0,0,4,6,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step150735
  decide +kernel

end Pure13L101
