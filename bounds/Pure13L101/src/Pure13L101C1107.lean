import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7256 : Forces 13 101 7 [1,0,0,3,0,0,5,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c9283934472905962882),(1,p 0x19316a3299283913c62904922082),(1,p 0x19316a26990838f34529038e1882)] ?_
  decide +kernel

theorem step35243 : Forces 13 101 9 [1,6,0,3,0,0,5,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step35244 : Forces 13 101 9 [1,6,8,3,0,0,5,0,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step35245 : Forces 13 101 9 [1,6,0,3,8,0,5,0,0,4,0,2] [] Required := by
  refine priced 9999 [(1111,p 0x64c5a8caa520e44831439882c518828c2),(278,p 0xc98b51544841c398c),(555,p 0x3262d44c8420318c)] ?_
  decide +kernel

theorem step75077 : Forces 13 101 10 [1,6,0,3,0,8,5,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step75078 : Forces 13 101 10 [1,6,9,3,0,8,5,0,0,4,0,2] [] Required := by
  refine priced 10002 [(62,p 0x3262d4655290712831120a40e51872883942),(247,p 0x3262d4655290712830f1ca40c51852882942),(740,p 0x64c5a8ca64a0e21061e3148),(926,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step75079 : Forces 13 101 10 [1,6,0,3,9,8,5,0,0,4,0,2] [] Required := by
  refine priced 10000 [(77,p 0x3262d46592907128308414420834518828c2),(461,p 0x3262d46552907108308414420834518828c2),(539,p 0xc98b51954941c420c2c418820c2),(846,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step134928 : Forces 13 101 11 [1,6,0,3,0,8,5,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134929 : Forces 13 101 11 [1,6,10,3,0,8,5,9,0,4,0,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step134930 : Forces 13 101 11 [1,6,0,3,10,8,5,9,0,4,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step134931 : Forces 13 101 11 [1,6,0,3,0,8,5,9,10,4,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step134932 : Forces 13 101 11 [1,6,0,3,0,8,5,9,0,4,10,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step75080 : Forces 13 101 10 [1,6,0,3,0,8,5,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step134928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134929⟩, True.intro⟩, step134930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134931⟩, True.intro⟩, step134932⟩, True.intro⟩
  decide +kernel

theorem step75081 : Forces 13 101 10 [1,6,0,3,0,8,5,0,9,4,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step75082 : Forces 13 101 10 [1,6,0,3,0,8,5,0,0,4,9,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step35246 : Forces 13 101 9 [1,6,0,3,0,8,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step75077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75078⟩, True.intro⟩, step75079⟩, True.intro⟩, True.intro⟩, step75080⟩, step75081⟩, True.intro⟩, step75082⟩, True.intro⟩
  decide +kernel

theorem step75083 : Forces 13 101 10 [1,6,0,3,0,0,5,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step75084 : Forces 13 101 10 [1,6,9,3,0,0,5,8,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step75085 : Forces 13 101 10 [1,6,0,3,9,0,5,8,0,4,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step134933 : Forces 13 101 11 [1,6,0,3,0,9,5,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134934 : Forces 13 101 11 [1,6,10,3,0,9,5,8,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step134935 : Forces 13 101 11 [1,6,0,3,10,9,5,8,0,4,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step134936 : Forces 13 101 11 [1,6,0,3,0,9,5,8,10,4,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step134937 : Forces 13 101 11 [1,6,0,3,0,9,5,8,0,4,10,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step75086 : Forces 13 101 10 [1,6,0,3,0,9,5,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step134933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134934⟩, True.intro⟩, step134935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134936⟩, True.intro⟩, step134937⟩, True.intro⟩
  decide +kernel

theorem step75087 : Forces 13 101 10 [1,6,0,3,0,0,5,8,9,4,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step75088 : Forces 13 101 10 [1,6,0,3,0,0,5,8,0,4,9,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step35247 : Forces 13 101 9 [1,6,0,3,0,0,5,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step75083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75084⟩, True.intro⟩, step75085⟩, step75086⟩, True.intro⟩, True.intro⟩, step75087⟩, True.intro⟩, step75088⟩, True.intro⟩
  decide +kernel

theorem step35248 : Forces 13 101 9 [1,6,0,3,0,0,5,0,8,4,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step75089 : Forces 13 101 10 [1,6,0,3,0,0,5,0,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step75090 : Forces 13 101 10 [1,6,9,3,0,0,5,0,0,4,8,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step75091 : Forces 13 101 10 [1,6,0,3,9,0,5,0,0,4,8,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step75092 : Forces 13 101 10 [1,6,0,3,0,9,5,0,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step75093 : Forces 13 101 10 [1,6,0,3,0,0,5,9,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step75094 : Forces 13 101 10 [1,6,0,3,0,0,5,0,9,4,8,2] [] Required := by
  refine priced 10002 [(161,p 0x5ca41c89e39482c518828c2),(645,p 0x5ca41c89e39482c418820c2),(162,p 0x54941c89e39482c418820c2),(322,p 0x54941c89e394824418820c2),(162,p 0x54841c79e394824418820c2)] ?_
  decide +kernel

theorem step35249 : Forces 13 101 9 [1,6,0,3,0,0,5,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step75089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75090⟩, True.intro⟩, step75091⟩, step75092⟩, True.intro⟩, step75093⟩, step75094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15753 : Forces 13 101 8 [1,6,0,3,0,0,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step35243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35244⟩, True.intro⟩, step35245⟩, step35246⟩, True.intro⟩, step35247⟩, step35248⟩, True.intro⟩, step35249⟩, True.intro⟩
  decide +kernel

theorem step7257 : Forces 13 101 7 [1,6,0,3,0,0,5,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step15753
  decide +kernel

theorem step7258 : Forces 13 101 7 [1,0,6,3,0,0,5,0,0,4,0,2] [] Required := by
  refine priced 4999 [(104,p 0xc98b51964c41caa2414820a31e3882),(417,p 0xc98b51954941c89e314814a3122082),(208,p 0xc98b5154c841c896294814a3122082)] ?_
  decide +kernel

theorem step7259 : Forces 13 101 7 [1,0,0,3,6,0,5,0,0,4,0,2] [] Required := by
  refine priced 10002 [(368,p 0xc98b51964c41c89062883106962882),(147,p 0xc98b51954a41c89062873106962882),(367,p 0xc98b51954a41c89062873105962882),(147,p 0xc98b51954941c88e62873105962882),(221,p 0x19316a2a42103c631438a1082),(368,p 0x3262d418c60a1082)] ?_
  decide +kernel

theorem step15754 : Forces 13 101 8 [1,0,0,3,0,6,5,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step75095 : Forces 13 101 10 [1,7,0,3,0,6,5,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step75096 : Forces 13 101 10 [1,7,9,3,0,6,5,0,0,4,0,2] [] Required := by
  refine priced 10002 [(62,p 0x3262d4655290712831120a40e51872883942),(247,p 0x3262d4655290712830f1ca40c51852882942),(740,p 0x64c5a8ca64a0e21061e3148),(926,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step75097 : Forces 13 101 10 [1,7,0,3,9,6,5,0,0,4,0,2] [] Required := by
  refine priced 10000 [(77,p 0x3262d46592907128308414420834518828c2),(461,p 0x3262d46552907108308414420834518828c2),(539,p 0xc98b51954941c420c2c418820c2),(846,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step134938 : Forces 13 101 11 [1,7,0,3,0,6,5,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134939 : Forces 13 101 11 [1,7,10,3,0,6,5,9,0,4,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step134940 : Forces 13 101 11 [1,7,0,3,10,6,5,9,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step134941 : Forces 13 101 11 [1,7,0,3,0,6,5,9,10,4,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step134942 : Forces 13 101 11 [1,7,0,3,0,6,5,9,0,4,10,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step75098 : Forces 13 101 10 [1,7,0,3,0,6,5,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step134938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134939⟩, True.intro⟩, step134940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134941⟩, True.intro⟩, step134942⟩, True.intro⟩
  decide +kernel

theorem step75099 : Forces 13 101 10 [1,7,0,3,0,6,5,0,9,4,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step75100 : Forces 13 101 10 [1,7,0,3,0,6,5,0,0,4,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step35250 : Forces 13 101 9 [1,7,0,3,0,6,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step75095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75096⟩, True.intro⟩, step75097⟩, True.intro⟩, True.intro⟩, step75098⟩, step75099⟩, True.intro⟩, step75100⟩, True.intro⟩
  decide +kernel

theorem step15755 : Forces 13 101 8 [1,7,0,3,0,6,5,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step35250
  decide +kernel

theorem step15756 : Forces 13 101 8 [1,0,7,3,0,6,5,0,0,4,0,2] [] Required := by
  refine priced 100 [(10,p 0x64c5a8caa520e25061e394818a3122082),(3,p 0x64c5a8aa2420e21061e314814a3122082),(2,p 0xc98b51544841c420c14a5122082),(5,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step15757 : Forces 13 101 8 [1,0,0,3,7,6,5,0,0,4,0,2] [] Required := by
  refine priced 9999 [(86,p 0x64c5a8cb2620e31061882894108a24082),(29,p 0x64c5a8cb2620e31061282894108a24082),(86,p 0x3262d4659310718830941479e3882),(891,p 0x19316a3299283884184922082),(431,p 0xc98b5134c841c38e1882)] ?_
  decide +kernel

theorem step15758 : Forces 13 101 8 [1,0,0,3,0,6,5,7,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step15759 : Forces 13 101 8 [1,0,0,3,0,6,5,0,7,4,0,2] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step15760 : Forces 13 101 8 [1,0,0,3,0,6,5,0,0,4,7,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step7260 : Forces 13 101 7 [1,0,0,3,0,6,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step15754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15755⟩, step15756⟩, True.intro⟩, step15757⟩, True.intro⟩, True.intro⟩, step15758⟩, step15759⟩, True.intro⟩, step15760⟩, True.intro⟩
  decide +kernel

theorem step15761 : Forces 13 101 8 [1,0,0,3,0,0,5,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step75101 : Forces 13 101 10 [1,7,0,3,0,0,5,6,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step75102 : Forces 13 101 10 [1,7,9,3,0,0,5,6,0,4,0,2] [] Required := by
  refine priced 10006 [(556,p 0x3262d464c4a0624e55120a40c51852882942),(1111,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step75103 : Forces 13 101 10 [1,7,0,3,9,0,5,6,0,4,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step134943 : Forces 13 101 11 [1,7,0,3,0,9,5,6,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134944 : Forces 13 101 11 [1,7,10,3,0,9,5,6,0,4,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step134945 : Forces 13 101 11 [1,7,0,3,10,9,5,6,0,4,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8c98940c49c524c34518828c2),(909,p 0x3262d45494a04a4e24418820c2)] ?_
  decide +kernel

theorem step134946 : Forces 13 101 11 [1,7,0,3,0,9,5,6,10,4,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step134947 : Forces 13 101 11 [1,7,0,3,0,9,5,6,0,4,10,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step75104 : Forces 13 101 10 [1,7,0,3,0,9,5,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step134943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134944⟩, True.intro⟩, step134945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134946⟩, True.intro⟩, step134947⟩, True.intro⟩
  decide +kernel

theorem step75105 : Forces 13 101 10 [1,7,0,3,0,0,5,6,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step75106 : Forces 13 101 10 [1,7,0,3,0,0,5,6,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step35251 : Forces 13 101 9 [1,7,0,3,0,0,5,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step75101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75102⟩, True.intro⟩, step75103⟩, step75104⟩, True.intro⟩, True.intro⟩, step75105⟩, True.intro⟩, step75106⟩, True.intro⟩
  decide +kernel

theorem step15762 : Forces 13 101 8 [1,7,0,3,0,0,5,6,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step35251
  decide +kernel

theorem step15763 : Forces 13 101 8 [1,0,7,3,0,0,5,6,0,4,0,2] [] Required := by
  refine priced 10002 [(189,p 0x64c5a8c98940c49cca241481ca3162882),(283,p 0x64c5a8c98940c49c8a239481ca3162882),(94,p 0x64c5a8c94940a49c89a294814a3122082),(943,p 0x3262d45494a089a294814a3122082),(189,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step15764 : Forces 13 101 8 [1,0,0,3,7,0,5,6,0,4,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15765 : Forces 13 101 8 [1,0,0,3,0,7,5,6,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step15766 : Forces 13 101 8 [1,0,0,3,0,0,5,6,7,4,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step15767 : Forces 13 101 8 [1,0,0,3,0,0,5,6,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step7261 : Forces 13 101 7 [1,0,0,3,0,0,5,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step15761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15762⟩, step15763⟩, True.intro⟩, step15764⟩, step15765⟩, True.intro⟩, True.intro⟩, step15766⟩, True.intro⟩, step15767⟩, True.intro⟩
  decide +kernel

theorem step7262 : Forces 13 101 7 [1,0,0,3,0,0,5,0,6,4,0,2] [] Required := by
  refine priced 9999 [(497,p 0xc98b50c5a4c9883933c72905962882),(124,p 0xc98b50c5a4a9283913c72905922082),(559,p 0xc98b50c5a4a92838f3c72905922082),(124,p 0xc98b50c5a4992838f3c62904922082),(62,p 0x325ad43cb14a40a1082)] ?_
  decide +kernel

theorem step7263 : Forces 13 101 7 [1,0,0,3,0,0,5,0,0,4,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step2902 : Forces 13 101 6 [1,0,0,3,0,0,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step7256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7257⟩, step7258⟩, True.intro⟩, step7259⟩, step7260⟩, True.intro⟩, step7261⟩, step7262⟩, True.intro⟩, step7263⟩, True.intro⟩
  decide +kernel

theorem step7264 : Forces 13 101 7 [1,0,0,3,0,0,0,5,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d34472905962882),(1,p 0x19316a324a504d13c62904922082),(1,p 0x19316a264a5044f34529038e1882)] ?_
  decide +kernel

theorem step35252 : Forces 13 101 9 [1,6,0,3,0,0,0,5,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step35253 : Forces 13 101 9 [1,6,8,3,0,0,0,5,0,4,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94941344d18a40a51852882942),(2,p 0xc98b51529282689a2948),(3,p 0xc98b51325282279a2948),(2,p 0xc98b5132528227962948)] ?_
  decide +kernel

theorem step35254 : Forces 13 101 9 [1,6,0,3,8,0,0,5,0,4,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c989415448314418834518828c2),(527,p 0x64c5a8c98941344831439882c518828c2),(526,p 0x316b1e318c)] ?_
  decide +kernel

theorem step75107 : Forces 13 101 10 [1,6,0,3,0,8,0,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step75108 : Forces 13 101 10 [1,6,9,3,0,8,0,5,0,4,0,2] [] Required := by
  refine priced 10002 [(370,p 0x3262d464c4a0b94731120a40c51862883142),(186,p 0x3262d464c4a0890730d18a40c51852882942),(555,p 0x64c5a8a94941120e61a2948),(185,p 0x64c5a899294111ce61a2948),(556,p 0x64c5a899294111ce6162948)] ?_
  decide +kernel

theorem step75109 : Forces 13 101 10 [1,6,0,3,9,8,0,5,0,4,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step134948 : Forces 13 101 11 [1,6,0,3,0,8,9,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134949 : Forces 13 101 11 [1,6,10,3,0,8,9,5,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step134950 : Forces 13 101 11 [1,6,0,3,10,8,9,5,0,4,0,2] [] Required := by
  refine priced 23 [(1,p 0x64c5a8c98940a49c524c3c618830c2),(1,p 0x64c5a8c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step134951 : Forces 13 101 11 [1,6,0,3,0,8,9,5,10,4,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step134952 : Forces 13 101 11 [1,6,0,3,0,8,9,5,0,4,10,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step75110 : Forces 13 101 10 [1,6,0,3,0,8,9,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step134948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134949⟩, True.intro⟩, step134950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134951⟩, True.intro⟩, step134952⟩, True.intro⟩
  decide +kernel

theorem step75111 : Forces 13 101 10 [1,6,0,3,0,8,0,5,9,4,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134953 : Forces 13 101 11 [1,6,0,3,0,8,0,5,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134954 : Forces 13 101 11 [1,6,10,3,0,8,0,5,0,4,9,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step134955 : Forces 13 101 11 [1,6,0,3,10,8,0,5,0,4,9,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step134956 : Forces 13 101 11 [1,6,0,3,0,8,10,5,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step134957 : Forces 13 101 11 [1,6,0,3,0,8,0,5,10,4,9,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step75112 : Forces 13 101 10 [1,6,0,3,0,8,0,5,0,4,9,2] [] Required := by
  refine splitGap ?_ step134953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134954⟩, True.intro⟩, step134955⟩, True.intro⟩, step134956⟩, True.intro⟩, step134957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35255 : Forces 13 101 9 [1,6,0,3,0,8,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step75107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75108⟩, True.intro⟩, step75109⟩, True.intro⟩, step75110⟩, True.intro⟩, step75111⟩, True.intro⟩, step75112⟩, True.intro⟩
  decide +kernel

theorem step75113 : Forces 13 101 10 [1,6,0,3,0,0,8,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step75114 : Forces 13 101 10 [1,6,9,3,0,0,8,5,0,4,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e54f1ca40c51852882942),(2,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step75115 : Forces 13 101 10 [1,6,0,3,9,0,8,5,0,4,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step134958 : Forces 13 101 11 [1,6,0,3,0,9,8,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134959 : Forces 13 101 11 [1,6,10,3,0,9,8,5,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step134960 : Forces 13 101 11 [1,6,0,3,10,9,8,5,0,4,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step134961 : Forces 13 101 11 [1,6,0,3,0,9,8,5,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step211266 : Forces 13 101 12 [1,6,0,3,0,9,8,5,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step211267 : Forces 13 101 12 [1,6,11,3,0,9,8,5,0,4,10,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211268 : Forces 13 101 12 [1,6,0,3,11,9,8,5,0,4,10,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step211269 : Forces 13 101 12 [1,6,0,3,0,9,8,5,11,4,10,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step134962 : Forces 13 101 11 [1,6,0,3,0,9,8,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step211266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211267⟩, True.intro⟩, step211268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75116 : Forces 13 101 10 [1,6,0,3,0,9,8,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step134958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134959⟩, True.intro⟩, step134960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134961⟩, True.intro⟩, step134962⟩, True.intro⟩
  decide +kernel

theorem step75117 : Forces 13 101 10 [1,6,0,3,0,0,8,5,9,4,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step75118 : Forces 13 101 10 [1,6,0,3,0,0,8,5,0,4,9,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step35256 : Forces 13 101 9 [1,6,0,3,0,0,8,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step75113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75114⟩, True.intro⟩, step75115⟩, step75116⟩, True.intro⟩, True.intro⟩, step75117⟩, True.intro⟩, step75118⟩, True.intro⟩
  decide +kernel

theorem step35257 : Forces 13 101 9 [1,6,0,3,0,0,0,5,8,4,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682689e31482c418820c2),(1,p 0x3262d431692689a314824418820c2),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step75119 : Forces 13 101 10 [1,6,0,3,0,0,0,5,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step75120 : Forces 13 101 10 [1,6,9,3,0,0,0,5,0,4,8,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step75121 : Forces 13 101 10 [1,6,0,3,9,0,0,5,0,4,8,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step211270 : Forces 13 101 12 [1,6,0,3,0,9,0,5,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211271 : Forces 13 101 12 [1,6,11,3,0,9,0,5,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step211272 : Forces 13 101 12 [1,6,0,3,11,9,0,5,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step377268 : Forces 13 101 14 [1,6,0,3,0,9,11,5,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377269 : Forces 13 101 14 [1,6,13,3,0,9,11,5,0,4,8,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step377270 : Forces 13 101 14 [1,6,0,3,13,9,11,5,0,4,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step377271 : Forces 13 101 14 [1,6,0,3,0,9,11,5,13,4,8,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step303794 : Forces 13 101 13 [1,6,0,3,0,9,11,5,0,4,8,2] [] Required := by
  refine splitGap ?_ step377268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377269⟩, True.intro⟩, step377270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211273 : Forces 13 101 12 [1,6,0,3,0,9,11,5,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step303794
  decide +kernel

theorem step211274 : Forces 13 101 12 [1,6,0,3,0,9,0,5,11,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134963 : Forces 13 101 11 [1,6,0,3,0,9,0,5,0,4,8,2] [] Required := by
  refine splitGap ?_ step211270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211271⟩, True.intro⟩, step211272⟩, True.intro⟩, step211273⟩, True.intro⟩, step211274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75122 : Forces 13 101 10 [1,6,0,3,0,9,0,5,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step134963
  decide +kernel

theorem step75123 : Forces 13 101 10 [1,6,0,3,0,0,9,5,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step75124 : Forces 13 101 10 [1,6,0,3,0,0,0,5,9,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step35258 : Forces 13 101 9 [1,6,0,3,0,0,0,5,0,4,8,2] [] Required := by
  refine splitGap ?_ step75119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75120⟩, True.intro⟩, step75121⟩, step75122⟩, step75123⟩, True.intro⟩, step75124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15768 : Forces 13 101 8 [1,6,0,3,0,0,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step35252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35253⟩, True.intro⟩, step35254⟩, step35255⟩, step35256⟩, True.intro⟩, step35257⟩, True.intro⟩, step35258⟩, True.intro⟩
  decide +kernel

theorem step7265 : Forces 13 101 7 [1,6,0,3,0,0,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step15768
  decide +kernel

theorem step7266 : Forces 13 101 7 [1,0,6,3,0,0,0,5,0,4,0,2] [] Required := by
  refine priced 9998 [(339,p 0xc98b51931282eaa2414818a3162882),(169,p 0xc98b51931282a9a2394818a3162882),(678,p 0xc98b51529282289a314814a3122082),(255,p 0x64c5a8a94941144b14a4122082),(84,p 0xc98b51134b14a40e1882)] ?_
  decide +kernel

theorem step7267 : Forces 13 101 7 [1,0,0,3,6,0,0,5,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51931282a89062883106962882)] ?_
  decide +kernel

theorem step15769 : Forces 13 101 8 [1,0,0,3,0,6,0,5,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step75125 : Forces 13 101 10 [1,7,0,3,0,6,0,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step75126 : Forces 13 101 10 [1,7,9,3,0,6,0,5,0,4,0,2] [] Required := by
  refine priced 10002 [(370,p 0x3262d464c4a0b94731120a40c51862883142),(186,p 0x3262d464c4a0890730d18a40c51852882942),(555,p 0x64c5a8a94941120e61a2948),(185,p 0x64c5a899294111ce61a2948),(556,p 0x64c5a899294111ce6162948)] ?_
  decide +kernel

theorem step75127 : Forces 13 101 10 [1,7,0,3,9,6,0,5,0,4,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step75128 : Forces 13 101 10 [1,7,0,3,0,6,9,5,0,4,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0xc98b51529281a314824418820c2)] ?_
  decide +kernel

theorem step75129 : Forces 13 101 10 [1,7,0,3,0,6,0,5,9,4,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134964 : Forces 13 101 11 [1,7,0,3,0,6,0,5,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134965 : Forces 13 101 11 [1,7,10,3,0,6,0,5,0,4,9,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step134966 : Forces 13 101 11 [1,7,0,3,10,6,0,5,0,4,9,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step134967 : Forces 13 101 11 [1,7,0,3,0,6,10,5,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step134968 : Forces 13 101 11 [1,7,0,3,0,6,0,5,10,4,9,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step75130 : Forces 13 101 10 [1,7,0,3,0,6,0,5,0,4,9,2] [] Required := by
  refine splitGap ?_ step134964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134965⟩, True.intro⟩, step134966⟩, True.intro⟩, step134967⟩, True.intro⟩, step134968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35259 : Forces 13 101 9 [1,7,0,3,0,6,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step75125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75126⟩, True.intro⟩, step75127⟩, True.intro⟩, step75128⟩, True.intro⟩, step75129⟩, True.intro⟩, step75130⟩, True.intro⟩
  decide +kernel

theorem step15770 : Forces 13 101 8 [1,7,0,3,0,6,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step35259
  decide +kernel

theorem step15771 : Forces 13 101 8 [1,0,7,3,0,6,0,5,0,4,0,2] [] Required := by
  refine priced 10004 [(156,p 0x64c5a8c98941528e62241481ca31a3082),(313,p 0x64c5a8c98941528e61e314818a3122082),(1094,p 0x64c5a8a94941120e61a314814a3122082)] ?_
  decide +kernel

theorem step15772 : Forces 13 101 8 [1,0,0,3,7,6,0,5,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step15773 : Forces 13 101 8 [1,0,0,3,0,6,7,5,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step15774 : Forces 13 101 8 [1,0,0,3,0,6,0,5,7,4,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step35260 : Forces 13 101 9 [1,0,0,3,0,6,0,5,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step35261 : Forces 13 101 9 [1,8,0,3,0,6,0,5,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35262 : Forces 13 101 9 [1,0,8,3,0,6,0,5,0,4,7,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step35263 : Forces 13 101 9 [1,0,0,3,8,6,0,5,0,4,7,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step35264 : Forces 13 101 9 [1,0,0,3,0,6,8,5,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step35265 : Forces 13 101 9 [1,0,0,3,0,6,0,5,8,4,7,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step15775 : Forces 13 101 8 [1,0,0,3,0,6,0,5,0,4,7,2] [] Required := by
  refine splitGap ?_ step35260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35261⟩, step35262⟩, True.intro⟩, step35263⟩, True.intro⟩, step35264⟩, True.intro⟩, step35265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7268 : Forces 13 101 7 [1,0,0,3,0,6,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step15769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15770⟩, step15771⟩, True.intro⟩, step15772⟩, True.intro⟩, step15773⟩, True.intro⟩, step15774⟩, True.intro⟩, step15775⟩, True.intro⟩
  decide +kernel

theorem step15776 : Forces 13 101 8 [1,0,0,3,0,0,6,5,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step75131 : Forces 13 101 10 [1,7,0,3,0,0,6,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step75132 : Forces 13 101 10 [1,7,9,3,0,0,6,5,0,4,0,2] [] Required := by
  refine priced 10006 [(556,p 0x3262d464c4a0624e55120a40c51852882942),(1111,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step75133 : Forces 13 101 10 [1,7,0,3,9,0,6,5,0,4,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step134969 : Forces 13 101 11 [1,7,0,3,0,9,6,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134970 : Forces 13 101 11 [1,7,10,3,0,9,6,5,0,4,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step134971 : Forces 13 101 11 [1,7,0,3,10,9,6,5,0,4,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8c98940c49c524c34518828c2),(909,p 0x3262d45494a04a4e24418820c2)] ?_
  decide +kernel

theorem step134972 : Forces 13 101 11 [1,7,0,3,0,9,6,5,10,4,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step377272 : Forces 13 101 14 [1,7,0,3,0,9,6,5,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377273 : Forces 13 101 14 [1,7,13,3,0,9,6,5,0,4,10,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step377274 : Forces 13 101 14 [1,7,0,3,13,9,6,5,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step377275 : Forces 13 101 14 [1,7,0,3,0,9,6,5,13,4,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step303795 : Forces 13 101 13 [1,7,0,3,0,9,6,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step377272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377273⟩, True.intro⟩, step377274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211275 : Forces 13 101 12 [1,7,0,3,0,9,6,5,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step303795
  decide +kernel

theorem step134973 : Forces 13 101 11 [1,7,0,3,0,9,6,5,0,4,10,2] [] Required := by
  refine advance 6 8 ?_ step211275
  decide +kernel

theorem step75134 : Forces 13 101 10 [1,7,0,3,0,9,6,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step134969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134970⟩, True.intro⟩, step134971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134972⟩, True.intro⟩, step134973⟩, True.intro⟩
  decide +kernel

theorem step75135 : Forces 13 101 10 [1,7,0,3,0,0,6,5,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step75136 : Forces 13 101 10 [1,7,0,3,0,0,6,5,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step35266 : Forces 13 101 9 [1,7,0,3,0,0,6,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step75131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75132⟩, True.intro⟩, step75133⟩, step75134⟩, True.intro⟩, True.intro⟩, step75135⟩, True.intro⟩, step75136⟩, True.intro⟩
  decide +kernel

theorem step15777 : Forces 13 101 8 [1,7,0,3,0,0,6,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step35266
  decide +kernel

theorem step15778 : Forces 13 101 8 [1,0,7,3,0,0,6,5,0,4,0,2] [] Required := by
  refine priced 10002 [(189,p 0x64c5a8c98940c49cca241481ca3162882),(283,p 0x64c5a8c98940c49c8a239481ca3162882),(94,p 0x64c5a8c94940a49c89a294814a3122082),(943,p 0x3262d45494a089a294814a3122082),(189,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step15779 : Forces 13 101 8 [1,0,0,3,7,0,6,5,0,4,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15780 : Forces 13 101 8 [1,0,0,3,0,7,6,5,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step15781 : Forces 13 101 8 [1,0,0,3,0,0,6,5,7,4,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step15782 : Forces 13 101 8 [1,0,0,3,0,0,6,5,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step7269 : Forces 13 101 7 [1,0,0,3,0,0,6,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step15776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15777⟩, step15778⟩, True.intro⟩, step15779⟩, step15780⟩, True.intro⟩, True.intro⟩, step15781⟩, True.intro⟩, step15782⟩, True.intro⟩
  decide +kernel

theorem step7270 : Forces 13 101 7 [1,0,0,3,0,0,0,5,6,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d34472905962882),(1,p 0x64c5a862d24d13c62904922082),(1,p 0x3262d444f34529038e1882)] ?_
  decide +kernel

theorem step15783 : Forces 13 101 8 [1,0,0,3,0,0,0,5,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step15784 : Forces 13 101 8 [1,7,0,3,0,0,0,5,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15785 : Forces 13 101 8 [1,0,7,3,0,0,0,5,0,4,6,2] [] Required := by
  refine collision 2 4 9 11 10 ?_
  decide +kernel

theorem step15786 : Forces 13 101 8 [1,0,0,3,7,0,0,5,0,4,6,2] [] Required := by
  refine collision 3 5 9 11 10 ?_
  decide +kernel

theorem step75137 : Forces 13 101 10 [1,0,0,3,0,7,0,5,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step75138 : Forces 13 101 10 [1,9,0,3,0,7,0,5,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step75139 : Forces 13 101 10 [1,0,9,3,0,7,0,5,0,4,6,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step75140 : Forces 13 101 10 [1,0,0,3,9,7,0,5,0,4,6,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step75141 : Forces 13 101 10 [1,0,0,3,0,7,9,5,0,4,6,2] [] Required := by
  refine priced 10000 [(909,p 0xc98940a49c4a4c4482906922082),(909,p 0x529448a1082),(909,p 0x38a1082),(455,p 0xa1082)] ?_
  decide +kernel

theorem step75142 : Forces 13 101 10 [1,0,0,3,0,7,0,5,9,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step35267 : Forces 13 101 9 [1,0,0,3,0,7,0,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step75137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75138⟩, step75139⟩, True.intro⟩, step75140⟩, True.intro⟩, step75141⟩, True.intro⟩, step75142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15787 : Forces 13 101 8 [1,0,0,3,0,7,0,5,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step35267
  decide +kernel

theorem step15788 : Forces 13 101 8 [1,0,0,3,0,0,7,5,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step15789 : Forces 13 101 8 [1,0,0,3,0,0,0,5,7,4,6,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step7271 : Forces 13 101 7 [1,0,0,3,0,0,0,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step15783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15784⟩, step15785⟩, True.intro⟩, step15786⟩, step15787⟩, step15788⟩, True.intro⟩, step15789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2903 : Forces 13 101 6 [1,0,0,3,0,0,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step7264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7265⟩, step7266⟩, True.intro⟩, step7267⟩, step7268⟩, step7269⟩, True.intro⟩, step7270⟩, True.intro⟩, step7271⟩, True.intro⟩
  decide +kernel

theorem step2904 : Forces 13 101 6 [1,0,0,3,0,0,0,0,5,4,0,2] [] Required := by
  refine priced 9999 [(81,p 0x19316a18b4995533c72905962882),(488,p 0x19316a18b4995533c72905922082),(732,p 0x19316a18b4954cf3c72905922082),(81,p 0x19316a18b4954cf3462905922082),(81,p 0x19316a18b4953cf34629048a1082),(41,p 0x62d618c60a1082)] ?_
  decide +kernel

end Pure13L101
