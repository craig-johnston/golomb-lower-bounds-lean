import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7761 : Forces 13 101 7 [1,0,0,5,0,3,0,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc4472905962882),(1,p 0x19316a329a641cc3c62904922082),(1,p 0x19316a269a239cc34529038e1882)] ?_
  decide +kernel

theorem step37410 : Forces 13 101 9 [1,6,0,5,0,3,0,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step37411 : Forces 13 101 9 [1,6,8,5,0,3,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(156,p 0x64c5a8caa990730f18a40c51862883142),(625,p 0xc98b51955320e61e3148),(157,p 0xc98b51955120e61e3148),(312,p 0xc98b51555120e61a3148),(625,p 0xc98b5154d120e61a3148),(156,p 0xc98b5154d11ce61a3148)] ?_
  decide +kernel

theorem step37412 : Forces 13 101 9 [1,6,0,5,8,3,0,0,0,4,0,2] [] Required := by
  refine priced 10005 [(202,p 0x64c5a8cb2a94730939441c834618830c2),(556,p 0x64c5a8cb2992730839441c834618830c2),(909,p 0x3262d45513c739818c6),(151,p 0xc5ac4210)] ?_
  decide +kernel

theorem step78737 : Forces 13 101 10 [1,6,0,5,0,3,8,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step78738 : Forces 13 101 10 [1,6,9,5,0,3,8,0,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step78739 : Forces 13 101 10 [1,6,0,5,9,3,8,0,0,4,0,2] [] Required := by
  refine priced 10005 [(333,p 0x3262d4659310718830a41442083c718838c2),(223,p 0x3262d4659290714830941442083c718838c2),(555,p 0x19316a2a42101c318818c2)] ?_
  decide +kernel

theorem step139012 : Forces 13 101 11 [1,6,0,5,0,3,8,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step139013 : Forces 13 101 11 [1,6,10,5,0,3,8,9,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step139014 : Forces 13 101 11 [1,6,0,5,10,3,8,9,0,4,0,2] [] Required := by
  refine priced 34 [(1,p 0xc98b519312818938c4984a4a44718838c2),(1,p 0x64c5a8c94940a49c4a4c24418820c2),(2,p 0x3262d45494a04a4e24418820c2)] ?_
  decide +kernel

theorem step139015 : Forces 13 101 11 [1,6,0,5,0,3,8,9,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step380924 : Forces 13 101 14 [1,6,0,5,0,3,8,9,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380925 : Forces 13 101 14 [1,6,13,5,0,3,8,9,0,4,10,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step380926 : Forces 13 101 14 [1,6,0,5,13,3,8,9,0,4,10,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step380927 : Forces 13 101 14 [1,6,0,5,0,3,8,9,13,4,10,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step308917 : Forces 13 101 13 [1,6,0,5,0,3,8,9,0,4,10,2] [] Required := by
  refine splitGap ?_ step380924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380925⟩, True.intro⟩, step380926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216104 : Forces 13 101 12 [1,6,0,5,0,3,8,9,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step308917
  decide +kernel

theorem step139016 : Forces 13 101 11 [1,6,0,5,0,3,8,9,0,4,10,2] [] Required := by
  refine advance 5 7 ?_ step216104
  decide +kernel

theorem step78740 : Forces 13 101 10 [1,6,0,5,0,3,8,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step139012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139013⟩, True.intro⟩, step139014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139015⟩, True.intro⟩, step139016⟩, True.intro⟩
  decide +kernel

theorem step78741 : Forces 13 101 10 [1,6,0,5,0,3,8,0,9,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d431692a4a0e25061e394834418820c2),(1,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d43169264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step78742 : Forces 13 101 10 [1,6,0,5,0,3,8,0,0,4,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37413 : Forces 13 101 9 [1,6,0,5,0,3,8,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step78737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78738⟩, True.intro⟩, step78739⟩, True.intro⟩, True.intro⟩, step78740⟩, step78741⟩, True.intro⟩, step78742⟩, True.intro⟩
  decide +kernel

theorem step78743 : Forces 13 101 10 [1,6,0,5,0,3,0,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78744 : Forces 13 101 10 [1,6,9,5,0,3,0,8,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78745 : Forces 13 101 10 [1,6,0,5,9,3,0,8,0,4,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step139017 : Forces 13 101 11 [1,6,0,5,0,3,9,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step139018 : Forces 13 101 11 [1,6,10,5,0,3,9,8,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step139019 : Forces 13 101 11 [1,6,0,5,10,3,9,8,0,4,0,2] [] Required := by
  refine priced 34 [(1,p 0xc98b519312818938c4984a4a44718838c2),(1,p 0x64c5a8c94940a49c4a4c24418820c2),(2,p 0x3262d45494a04a4e24418820c2)] ?_
  decide +kernel

theorem step139020 : Forces 13 101 11 [1,6,0,5,0,3,9,8,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step139021 : Forces 13 101 11 [1,6,0,5,0,3,9,8,0,4,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step78746 : Forces 13 101 10 [1,6,0,5,0,3,9,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step139017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139018⟩, True.intro⟩, step139019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139020⟩, True.intro⟩, step139021⟩, True.intro⟩
  decide +kernel

theorem step78747 : Forces 13 101 10 [1,6,0,5,0,3,0,8,9,4,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step139022 : Forces 13 101 11 [1,6,0,5,0,3,0,8,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step139023 : Forces 13 101 11 [1,6,10,5,0,3,0,8,0,4,9,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step139024 : Forces 13 101 11 [1,6,0,5,10,3,0,8,0,4,9,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step139025 : Forces 13 101 11 [1,6,0,5,0,3,10,8,0,4,9,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step139026 : Forces 13 101 11 [1,6,0,5,0,3,0,8,10,4,9,2] [] Required := by
  refine priced 16 [(3,p 0x1120e61a314824318818c2),(1,p 0xf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step78748 : Forces 13 101 10 [1,6,0,5,0,3,0,8,0,4,9,2] [] Required := by
  refine splitGap ?_ step139022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139023⟩, True.intro⟩, step139024⟩, True.intro⟩, step139025⟩, True.intro⟩, step139026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37414 : Forces 13 101 9 [1,6,0,5,0,3,0,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step78743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78744⟩, True.intro⟩, step78745⟩, True.intro⟩, step78746⟩, True.intro⟩, step78747⟩, True.intro⟩, step78748⟩, True.intro⟩
  decide +kernel

theorem step37415 : Forces 13 101 9 [1,6,0,5,0,3,0,0,8,4,0,2] [] Required := by
  refine priced 10000 [(70,p 0x64c5a862d265930e62a51483c718838c2),(194,p 0x64c5a862d265528e622394834518828c2),(53,p 0x64c5a862d255524e61e394824418820c2),(915,p 0x64c5a862d255120e61e314824418820c2),(300,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step78749 : Forces 13 101 10 [1,6,0,5,0,3,0,0,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78750 : Forces 13 101 10 [1,6,9,5,0,3,0,0,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step78751 : Forces 13 101 10 [1,6,0,5,9,3,0,0,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step78752 : Forces 13 101 10 [1,6,0,5,0,3,9,0,0,4,8,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step216105 : Forces 13 101 12 [1,6,0,5,0,3,0,9,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216106 : Forces 13 101 12 [1,6,11,5,0,3,0,9,0,4,8,2] [] Required := by
  refine priced 10000 [(238,p 0x1931282649cc3462903146),(238,p 0xc98941120e61a3148),(1905,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step216107 : Forces 13 101 12 [1,6,0,5,11,3,0,9,0,4,8,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step216108 : Forces 13 101 12 [1,6,0,5,0,3,11,9,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step216109 : Forces 13 101 12 [1,6,0,5,0,3,0,9,11,4,8,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a314824318818c2)] ?_
  decide +kernel

theorem step139027 : Forces 13 101 11 [1,6,0,5,0,3,0,9,0,4,8,2] [] Required := by
  refine splitGap ?_ step216105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216106⟩, True.intro⟩, step216107⟩, True.intro⟩, step216108⟩, True.intro⟩, step216109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78753 : Forces 13 101 10 [1,6,0,5,0,3,0,9,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step139027
  decide +kernel

theorem step78754 : Forces 13 101 10 [1,6,0,5,0,3,0,0,9,4,8,2] [] Required := by
  refine priced 20 [(1,p 0x55320e61e314824418820c2),(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824318818c2),(1,p 0x5511ce61e314824318818c2)] ?_
  decide +kernel

theorem step37416 : Forces 13 101 9 [1,6,0,5,0,3,0,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step78749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78750⟩, True.intro⟩, step78751⟩, True.intro⟩, step78752⟩, step78753⟩, step78754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16773 : Forces 13 101 8 [1,6,0,5,0,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step37410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37411⟩, True.intro⟩, step37412⟩, True.intro⟩, step37413⟩, step37414⟩, step37415⟩, True.intro⟩, step37416⟩, True.intro⟩
  decide +kernel

theorem step7762 : Forces 13 101 7 [1,6,0,5,0,3,0,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step16773
  decide +kernel

theorem step7763 : Forces 13 101 7 [1,0,6,5,0,3,0,0,0,4,0,2] [] Required := by
  refine priced 10002 [(185,p 0xc98b51965930e622414820a31a3082),(906,p 0xc98b51955120e61e314818a3122082),(205,p 0x64c5a8baa890730d14a4122082),(83,p 0x19316a2a8a241cc14a5122082),(164,p 0xc98b51545120e60e1882),(83,p 0xc98b51345120e60e1882)] ?_
  decide +kernel

theorem step7764 : Forces 13 101 7 [1,0,0,5,6,3,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(433,p 0xc98b51965324e610728839069a3082),(34,p 0xc98b51965324e61072873905962882),(433,p 0xc98b51965320e61072873905962882),(300,p 0xc98b5154511ce60e728739048a1082),(400,p 0x3262d44d11ce70a1082)] ?_
  decide +kernel

theorem step16774 : Forces 13 101 8 [1,0,0,5,0,3,6,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step139028 : Forces 13 101 11 [1,7,0,5,0,3,6,0,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step139029 : Forces 13 101 11 [1,7,10,5,0,3,6,0,0,4,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x64c5a8aa6420e21061e3148),(833,p 0x19316a2a9908388418314a)] ?_
  decide +kernel

theorem step139030 : Forces 13 101 11 [1,7,0,5,10,3,6,0,0,4,0,2] [] Required := by
  refine priced 3332 [(66,p 0x3262d4659310718830a414520844718838c2),(53,p 0x3262d46552907148309414420844718838c2),(238,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step139031 : Forces 13 101 11 [1,7,0,5,0,3,6,10,0,4,0,2] [] Required := by
  refine priced 10001 [(526,p 0x3262d464a4a0524e25262239482c418820c2),(527,p 0x19316a32525025271e394824418820c2),(526,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step139032 : Forces 13 101 11 [1,7,0,5,0,3,6,0,10,4,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step216110 : Forces 13 101 12 [1,7,0,5,0,3,6,0,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step216111 : Forces 13 101 12 [1,7,11,5,0,3,6,0,0,4,10,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step216112 : Forces 13 101 12 [1,7,0,5,11,3,6,0,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step380928 : Forces 13 101 14 [1,7,0,5,0,3,6,11,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380929 : Forces 13 101 14 [1,7,13,5,0,3,6,11,0,4,10,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step380930 : Forces 13 101 14 [1,7,0,5,13,3,6,11,0,4,10,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step380931 : Forces 13 101 14 [1,7,0,5,0,3,6,11,13,4,10,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step308918 : Forces 13 101 13 [1,7,0,5,0,3,6,11,0,4,10,2] [] Required := by
  refine splitGap ?_ step380928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380929⟩, True.intro⟩, step380930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216113 : Forces 13 101 12 [1,7,0,5,0,3,6,11,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step308918
  decide +kernel

theorem step216114 : Forces 13 101 12 [1,7,0,5,0,3,6,0,11,4,10,2] [] Required := by
  refine priced 10000 [(909,p 0x2a4a0e25061e394824418820c2),(455,p 0x264a0e21061e314824418820c2),(454,p 0x1321071e314824318818c2)] ?_
  decide +kernel

theorem step139033 : Forces 13 101 11 [1,7,0,5,0,3,6,0,0,4,10,2] [] Required := by
  refine splitGap ?_ step216110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216111⟩, True.intro⟩, step216112⟩, True.intro⟩, True.intro⟩, step216113⟩, step216114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78755 : Forces 13 101 10 [1,7,0,5,0,3,6,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step139028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139029⟩, True.intro⟩, step139030⟩, True.intro⟩, True.intro⟩, step139031⟩, step139032⟩, True.intro⟩, step139033⟩, True.intro⟩
  decide +kernel

theorem step37417 : Forces 13 101 9 [1,7,0,5,0,3,6,0,0,4,0,2] [] Required := by
  refine advance 5 7 ?_ step78755
  decide +kernel

theorem step16775 : Forces 13 101 8 [1,7,0,5,0,3,6,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step37417
  decide +kernel

theorem step16776 : Forces 13 101 8 [1,0,7,5,0,3,6,0,0,4,0,2] [] Required := by
  refine priced 100 [(10,p 0x64c5a8caa520e25061e394818a3122082),(3,p 0x64c5a8aa2420e21061e314814a3122082),(2,p 0xc98b51544841c420c14a5122082),(5,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step16777 : Forces 13 101 8 [1,0,0,5,7,3,6,0,0,4,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb25a0e2d0612828841079a3082),(128,p 0x64c5a8cb25a0e2d0610828841069a3082),(45,p 0x3262d4659290714830841469a3082),(21,p 0x3262d465921071083084146922082),(12,p 0x3262d465921071083084144922082),(145,p 0x19316a32c9083884184922082),(160,p 0x19316a32a9083884184922082),(602,p 0x19316a2ea9083884184922082),(21,p 0x19316a2ea90838841848e1882),(157,p 0x19316a2ea90838841838e1882),(20,p 0x19316a2e990838841838e1882),(140,p 0x19316a2e890838841838e1882),(66,p 0x19316a26890838841838e1882),(140,p 0x3262d44c842038e1882)] ?_
  decide +kernel

theorem step16778 : Forces 13 101 8 [1,0,0,5,0,3,6,7,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step16779 : Forces 13 101 8 [1,0,0,5,0,3,6,0,7,4,0,2] [] Required := by
  refine priced 10002 [(463,p 0x64c5a862d254a41c4a0c4472905922082),(93,p 0x64c5a862d24c941c420c3c72904922082),(1018,p 0x64c5a862d24c941c420c3c62904922082),(93,p 0x3262d4316926420e3c629038a1082)] ?_
  decide +kernel

theorem step16780 : Forces 13 101 8 [1,0,0,5,0,3,6,0,0,4,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step7765 : Forces 13 101 7 [1,0,0,5,0,3,6,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step16774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16775⟩, step16776⟩, True.intro⟩, step16777⟩, True.intro⟩, True.intro⟩, step16778⟩, step16779⟩, True.intro⟩, step16780⟩, True.intro⟩
  decide +kernel

theorem step16781 : Forces 13 101 8 [1,0,0,5,0,3,0,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step78756 : Forces 13 101 10 [1,7,0,5,0,3,0,6,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78757 : Forces 13 101 10 [1,7,9,5,0,3,0,6,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78758 : Forces 13 101 10 [1,7,0,5,9,3,0,6,0,4,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step139034 : Forces 13 101 11 [1,7,0,5,0,3,9,6,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step139035 : Forces 13 101 11 [1,7,10,5,0,3,9,6,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step139036 : Forces 13 101 11 [1,7,0,5,10,3,9,6,0,4,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step139037 : Forces 13 101 11 [1,7,0,5,0,3,9,6,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step139038 : Forces 13 101 11 [1,7,0,5,0,3,9,6,0,4,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step78759 : Forces 13 101 10 [1,7,0,5,0,3,9,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step139034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139035⟩, True.intro⟩, step139036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139037⟩, True.intro⟩, step139038⟩, True.intro⟩
  decide +kernel

theorem step78760 : Forces 13 101 10 [1,7,0,5,0,3,0,6,9,4,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step139039 : Forces 13 101 11 [1,7,0,5,0,3,0,6,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step139040 : Forces 13 101 11 [1,7,10,5,0,3,0,6,0,4,9,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step139041 : Forces 13 101 11 [1,7,0,5,10,3,0,6,0,4,9,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step139042 : Forces 13 101 11 [1,7,0,5,0,3,10,6,0,4,9,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step139043 : Forces 13 101 11 [1,7,0,5,0,3,0,6,10,4,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78761 : Forces 13 101 10 [1,7,0,5,0,3,0,6,0,4,9,2] [] Required := by
  refine splitGap ?_ step139039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139040⟩, True.intro⟩, step139041⟩, True.intro⟩, step139042⟩, True.intro⟩, step139043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37418 : Forces 13 101 9 [1,7,0,5,0,3,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step78756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78757⟩, True.intro⟩, step78758⟩, True.intro⟩, step78759⟩, True.intro⟩, step78760⟩, True.intro⟩, step78761⟩, True.intro⟩
  decide +kernel

theorem step16782 : Forces 13 101 8 [1,7,0,5,0,3,0,6,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step37418
  decide +kernel

theorem step16783 : Forces 13 101 8 [1,0,7,5,0,3,0,6,0,4,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step16784 : Forces 13 101 8 [1,0,0,5,7,3,0,6,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step16785 : Forces 13 101 8 [1,0,0,5,0,3,7,6,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step16786 : Forces 13 101 8 [1,0,0,5,0,3,0,6,7,4,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step37419 : Forces 13 101 9 [1,0,0,5,0,3,0,6,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step37420 : Forces 13 101 9 [1,8,0,5,0,3,0,6,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step37421 : Forces 13 101 9 [1,0,8,5,0,3,0,6,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step37422 : Forces 13 101 9 [1,0,0,5,8,3,0,6,0,4,7,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step37423 : Forces 13 101 9 [1,0,0,5,0,3,8,6,0,4,7,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step37424 : Forces 13 101 9 [1,0,0,5,0,3,0,6,8,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step16787 : Forces 13 101 8 [1,0,0,5,0,3,0,6,0,4,7,2] [] Required := by
  refine splitGap ?_ step37419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37420⟩, step37421⟩, True.intro⟩, step37422⟩, True.intro⟩, step37423⟩, True.intro⟩, step37424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7766 : Forces 13 101 7 [1,0,0,5,0,3,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step16781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16782⟩, step16783⟩, True.intro⟩, step16784⟩, True.intro⟩, step16785⟩, True.intro⟩, step16786⟩, True.intro⟩, step16787⟩, True.intro⟩
  decide +kernel

theorem step7767 : Forces 13 101 7 [1,0,0,5,0,3,0,0,6,4,0,2] [] Required := by
  refine priced 10003 [(147,p 0xc98b50c5a4ca649cc3c729069a3082),(453,p 0xc98b50c5a4ca649cc3c72905922082),(133,p 0xc98b50c5a4aa641cc3c72905922082),(534,p 0xc98b50c5a4aa641cc3c72904922082),(133,p 0xc98b50c5a4a9e39cc3c62904922082),(67,p 0xc98b50c5a4a9e39cc34629048a1082)] ?_
  decide +kernel

theorem step16788 : Forces 13 101 8 [1,0,0,5,0,3,0,0,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step16789 : Forces 13 101 8 [1,7,0,5,0,3,0,0,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16790 : Forces 13 101 8 [1,0,7,5,0,3,0,0,0,4,6,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step16791 : Forces 13 101 8 [1,0,0,5,7,3,0,0,0,4,6,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step16792 : Forces 13 101 8 [1,0,0,5,0,3,7,0,0,4,6,2] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step78762 : Forces 13 101 10 [1,0,0,5,0,3,0,7,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step78763 : Forces 13 101 10 [1,9,0,5,0,3,0,7,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step78764 : Forces 13 101 10 [1,0,9,5,0,3,0,7,0,4,6,2] [] Required := by
  refine priced 9998 [(256,p 0xc98941528e622394818a3122082),(1026,p 0xc94941120e61e314818a3122082),(128,p 0x64a4a0890730d18a4122082),(769,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step78765 : Forces 13 101 10 [1,0,0,5,9,3,0,7,0,4,6,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step78766 : Forces 13 101 10 [1,0,0,5,0,3,9,7,0,4,6,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step78767 : Forces 13 101 10 [1,0,0,5,0,3,0,7,9,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step37425 : Forces 13 101 9 [1,0,0,5,0,3,0,7,0,4,6,2] [] Required := by
  refine splitGap ?_ step78762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78763⟩, step78764⟩, True.intro⟩, step78765⟩, True.intro⟩, step78766⟩, True.intro⟩, step78767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16793 : Forces 13 101 8 [1,0,0,5,0,3,0,7,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step37425
  decide +kernel

theorem step16794 : Forces 13 101 8 [1,0,0,5,0,3,0,0,7,4,6,2] [] Required := by
  refine priced 10001 [(182,p 0xcaa49cc4472905922082),(545,p 0xca641cc3c72905922082),(182,p 0x9a641cc3c62904922082),(546,p 0x9a241cc3c62904922082),(272,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step7768 : Forces 13 101 7 [1,0,0,5,0,3,0,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step16788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16789⟩, step16790⟩, True.intro⟩, step16791⟩, True.intro⟩, step16792⟩, step16793⟩, step16794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3037 : Forces 13 101 6 [1,0,0,5,0,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step7761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7762⟩, step7763⟩, True.intro⟩, step7764⟩, True.intro⟩, step7765⟩, step7766⟩, step7767⟩, True.intro⟩, step7768⟩, True.intro⟩
  decide +kernel

end Pure13L101
