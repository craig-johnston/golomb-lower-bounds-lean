import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7248 : Forces 13 101 7 [1,0,0,3,0,5,0,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc4472905962882),(1,p 0x19316a329a641cc3c62904922082),(1,p 0x19316a269a239cc34529038e1882)] ?_
  decide +kernel

theorem step35227 : Forces 13 101 9 [1,6,0,3,0,5,0,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step35228 : Forces 13 101 9 [1,6,8,3,0,5,0,0,0,4,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb2b96731320a40e51862883142),(128,p 0x64c5a8cb2b96731120a40c51862883142),(45,p 0x64c5a8cb2a9473111ca40c51862883142),(21,p 0x19316a32ca241cc4472903146),(12,p 0xc98b51965120e6223148),(145,p 0xc98b51965120e61e3148),(160,p 0xc98b51955120e61e3148),(780,p 0xc98b51755120e61e3148),(20,p 0xc98b5174d120e61e3148),(140,p 0xc98b51745120e61e3148),(66,p 0x3262d44d1448398314a),(140,p 0x3262d44d13c7398314a)] ?_
  decide +kernel

theorem step35229 : Forces 13 101 9 [1,6,0,3,8,5,0,0,0,4,0,2] [] Required := by
  refine priced 13 [(1,p 0x64c5a8cb2a92730839441c834618830c2),(1,p 0x3262d45513c739818c6)] ?_
  decide +kernel

theorem step75041 : Forces 13 101 10 [1,6,0,3,0,5,8,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step75042 : Forces 13 101 10 [1,6,9,3,0,5,8,0,0,4,0,2] [] Required := by
  refine priced 10002 [(62,p 0x3262d4655290712831120a40e51872883942),(247,p 0x3262d4655290712830f1ca40c51852882942),(740,p 0x64c5a8ca64a0e21061e3148),(926,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step75043 : Forces 13 101 10 [1,6,0,3,9,5,8,0,0,4,0,2] [] Required := by
  refine priced 10000 [(77,p 0x3262d46592907128308414420834518828c2),(461,p 0x3262d46552907108308414420834518828c2),(539,p 0xc98b51954941c420c2c418820c2),(846,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step134897 : Forces 13 101 11 [1,6,0,3,0,5,8,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134898 : Forces 13 101 11 [1,6,10,3,0,5,8,9,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step134899 : Forces 13 101 11 [1,6,0,3,10,5,8,9,0,4,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step134900 : Forces 13 101 11 [1,6,0,3,0,5,8,9,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step211256 : Forces 13 101 12 [1,6,0,3,0,5,8,9,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step211257 : Forces 13 101 12 [1,6,11,3,0,5,8,9,0,4,10,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211258 : Forces 13 101 12 [1,6,0,3,11,5,8,9,0,4,10,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step211259 : Forces 13 101 12 [1,6,0,3,0,5,8,9,11,4,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step134901 : Forces 13 101 11 [1,6,0,3,0,5,8,9,0,4,10,2] [] Required := by
  refine splitGap ?_ step211256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211257⟩, True.intro⟩, step211258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75044 : Forces 13 101 10 [1,6,0,3,0,5,8,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step134897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134898⟩, True.intro⟩, step134899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134900⟩, True.intro⟩, step134901⟩, True.intro⟩
  decide +kernel

theorem step75045 : Forces 13 101 10 [1,6,0,3,0,5,8,0,9,4,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step75046 : Forces 13 101 10 [1,6,0,3,0,5,8,0,0,4,9,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step35230 : Forces 13 101 9 [1,6,0,3,0,5,8,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step75041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75042⟩, True.intro⟩, step75043⟩, True.intro⟩, True.intro⟩, step75044⟩, step75045⟩, True.intro⟩, step75046⟩, True.intro⟩
  decide +kernel

theorem step75047 : Forces 13 101 10 [1,6,0,3,0,5,0,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step75048 : Forces 13 101 10 [1,6,9,3,0,5,0,8,0,4,0,2] [] Required := by
  refine priced 10002 [(370,p 0x3262d464c4a0b94731120a40c51862883142),(186,p 0x3262d464c4a0890730d18a40c51852882942),(555,p 0x64c5a8a94941120e61a2948),(185,p 0x64c5a899294111ce61a2948),(556,p 0x64c5a899294111ce6162948)] ?_
  decide +kernel

theorem step75049 : Forces 13 101 10 [1,6,0,3,9,5,0,8,0,4,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step134902 : Forces 13 101 11 [1,6,0,3,0,5,9,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134903 : Forces 13 101 11 [1,6,10,3,0,5,9,8,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step134904 : Forces 13 101 11 [1,6,0,3,10,5,9,8,0,4,0,2] [] Required := by
  refine priced 23 [(1,p 0x64c5a8c98940a49c524c3c618830c2),(1,p 0x64c5a8c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step134905 : Forces 13 101 11 [1,6,0,3,0,5,9,8,10,4,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step134906 : Forces 13 101 11 [1,6,0,3,0,5,9,8,0,4,10,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step75050 : Forces 13 101 10 [1,6,0,3,0,5,9,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step134902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134903⟩, True.intro⟩, step134904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134905⟩, True.intro⟩, step134906⟩, True.intro⟩
  decide +kernel

theorem step75051 : Forces 13 101 10 [1,6,0,3,0,5,0,8,9,4,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134907 : Forces 13 101 11 [1,6,0,3,0,5,0,8,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134908 : Forces 13 101 11 [1,6,10,3,0,5,0,8,0,4,9,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step134909 : Forces 13 101 11 [1,6,0,3,10,5,0,8,0,4,9,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step134910 : Forces 13 101 11 [1,6,0,3,0,5,10,8,0,4,9,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step134911 : Forces 13 101 11 [1,6,0,3,0,5,0,8,10,4,9,2] [] Required := by
  refine priced 33 [(3,p 0x1320e61e39482c418820c2),(2,p 0x111ce61e314824418820c2),(1,p 0x1ce7162948)] ?_
  decide +kernel

theorem step75052 : Forces 13 101 10 [1,6,0,3,0,5,0,8,0,4,9,2] [] Required := by
  refine splitGap ?_ step134907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134908⟩, True.intro⟩, step134909⟩, True.intro⟩, step134910⟩, True.intro⟩, step134911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35231 : Forces 13 101 9 [1,6,0,3,0,5,0,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step75047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75048⟩, True.intro⟩, step75049⟩, True.intro⟩, step75050⟩, True.intro⟩, step75051⟩, True.intro⟩, step75052⟩, True.intro⟩
  decide +kernel

theorem step35232 : Forces 13 101 9 [1,6,0,3,0,5,0,0,8,4,0,2] [] Required := by
  refine priced 10003 [(714,p 0x64c5a862d265520e61e39482c418820c2),(238,p 0x64c5a862d255520e61e39482c418820c2),(477,p 0x64c5a862d25511ce61e39482c418820c2)] ?_
  decide +kernel

theorem step75053 : Forces 13 101 10 [1,6,0,3,0,5,0,0,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step75054 : Forces 13 101 10 [1,6,9,3,0,5,0,0,0,4,8,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step75055 : Forces 13 101 10 [1,6,0,3,9,5,0,0,0,4,8,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step75056 : Forces 13 101 10 [1,6,0,3,0,5,9,0,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step211260 : Forces 13 101 12 [1,6,0,3,0,5,0,9,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211261 : Forces 13 101 12 [1,6,11,3,0,5,0,9,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step211262 : Forces 13 101 12 [1,6,0,3,11,5,0,9,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step377260 : Forces 13 101 14 [1,6,0,3,0,5,11,9,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377261 : Forces 13 101 14 [1,6,13,3,0,5,11,9,0,4,8,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step377262 : Forces 13 101 14 [1,6,0,3,13,5,11,9,0,4,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step377263 : Forces 13 101 14 [1,6,0,3,0,5,11,9,13,4,8,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step303792 : Forces 13 101 13 [1,6,0,3,0,5,11,9,0,4,8,2] [] Required := by
  refine splitGap ?_ step377260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377261⟩, True.intro⟩, step377262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211263 : Forces 13 101 12 [1,6,0,3,0,5,11,9,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step303792
  decide +kernel

theorem step211264 : Forces 13 101 12 [1,6,0,3,0,5,0,9,11,4,8,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step134912 : Forces 13 101 11 [1,6,0,3,0,5,0,9,0,4,8,2] [] Required := by
  refine splitGap ?_ step211260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211261⟩, True.intro⟩, step211262⟩, True.intro⟩, step211263⟩, True.intro⟩, step211264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75057 : Forces 13 101 10 [1,6,0,3,0,5,0,9,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step134912
  decide +kernel

theorem step75058 : Forces 13 101 10 [1,6,0,3,0,5,0,0,9,4,8,2] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e394824418820c2),(370,p 0x5d120e61e314824418820c2),(555,p 0x55120e61e314824418820c2),(186,p 0x5511ce61e314824418820c2),(370,p 0x44f1ce61a2948)] ?_
  decide +kernel

theorem step35233 : Forces 13 101 9 [1,6,0,3,0,5,0,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step75053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75054⟩, True.intro⟩, step75055⟩, True.intro⟩, step75056⟩, step75057⟩, step75058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15731 : Forces 13 101 8 [1,6,0,3,0,5,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step35227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35228⟩, True.intro⟩, step35229⟩, True.intro⟩, step35230⟩, step35231⟩, step35232⟩, True.intro⟩, step35233⟩, True.intro⟩
  decide +kernel

theorem step7249 : Forces 13 101 7 [1,6,0,3,0,5,0,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step15731
  decide +kernel

theorem step7250 : Forces 13 101 7 [1,0,6,3,0,5,0,0,0,4,0,2] [] Required := by
  refine priced 10002 [(27,p 0xc98b51965930e622414820a31a3082),(245,p 0xc98b51965528e62241481ca31a3082),(27,p 0xc98b51965528e62241481ca3162882),(924,p 0xc98b51955120e61a314818a3122082),(380,p 0xc98b51545120e60e1882),(218,p 0xc5ac89e39cc)] ?_
  decide +kernel

theorem step7251 : Forces 13 101 7 [1,0,0,3,6,5,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(433,p 0xc98b51965324e610728839069a3082),(34,p 0xc98b51965324e61072873905962882),(433,p 0xc98b51965320e61072873905962882),(300,p 0xc98b5154511ce60e728739048a1082),(400,p 0x3262d44d11ce70a1082)] ?_
  decide +kernel

theorem step15732 : Forces 13 101 8 [1,0,0,3,0,5,6,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step75059 : Forces 13 101 10 [1,7,0,3,0,5,6,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step75060 : Forces 13 101 10 [1,7,9,3,0,5,6,0,0,4,0,2] [] Required := by
  refine priced 10002 [(62,p 0x3262d4655290712831120a40e51872883942),(247,p 0x3262d4655290712830f1ca40c51852882942),(740,p 0x64c5a8ca64a0e21061e3148),(926,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step75061 : Forces 13 101 10 [1,7,0,3,9,5,6,0,0,4,0,2] [] Required := by
  refine priced 10000 [(77,p 0x3262d46592907128308414420834518828c2),(461,p 0x3262d46552907108308414420834518828c2),(539,p 0xc98b51954941c420c2c418820c2),(846,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step134913 : Forces 13 101 11 [1,7,0,3,0,5,6,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134914 : Forces 13 101 11 [1,7,10,3,0,5,6,9,0,4,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step134915 : Forces 13 101 11 [1,7,0,3,10,5,6,9,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step134916 : Forces 13 101 11 [1,7,0,3,0,5,6,9,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step377264 : Forces 13 101 14 [1,7,0,3,0,5,6,9,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377265 : Forces 13 101 14 [1,7,13,3,0,5,6,9,0,4,10,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step377266 : Forces 13 101 14 [1,7,0,3,13,5,6,9,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step377267 : Forces 13 101 14 [1,7,0,3,0,5,6,9,13,4,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step303793 : Forces 13 101 13 [1,7,0,3,0,5,6,9,0,4,10,2] [] Required := by
  refine splitGap ?_ step377264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377265⟩, True.intro⟩, step377266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211265 : Forces 13 101 12 [1,7,0,3,0,5,6,9,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step303793
  decide +kernel

theorem step134917 : Forces 13 101 11 [1,7,0,3,0,5,6,9,0,4,10,2] [] Required := by
  refine advance 5 7 ?_ step211265
  decide +kernel

theorem step75062 : Forces 13 101 10 [1,7,0,3,0,5,6,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step134913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134914⟩, True.intro⟩, step134915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134916⟩, True.intro⟩, step134917⟩, True.intro⟩
  decide +kernel

theorem step75063 : Forces 13 101 10 [1,7,0,3,0,5,6,0,9,4,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step75064 : Forces 13 101 10 [1,7,0,3,0,5,6,0,0,4,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step35234 : Forces 13 101 9 [1,7,0,3,0,5,6,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step75059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75060⟩, True.intro⟩, step75061⟩, True.intro⟩, True.intro⟩, step75062⟩, step75063⟩, True.intro⟩, step75064⟩, True.intro⟩
  decide +kernel

theorem step15733 : Forces 13 101 8 [1,7,0,3,0,5,6,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step35234
  decide +kernel

theorem step15734 : Forces 13 101 8 [1,0,7,3,0,5,6,0,0,4,0,2] [] Required := by
  refine priced 100 [(10,p 0x64c5a8caa520e25061e394818a3122082),(3,p 0x64c5a8aa2420e21061e314814a3122082),(2,p 0xc98b51544841c420c14a5122082),(5,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step15735 : Forces 13 101 8 [1,0,0,3,7,5,6,0,0,4,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb25a0e2d0612828841079a3082),(128,p 0x64c5a8cb25a0e2d0610828841069a3082),(45,p 0x3262d4659290714830841469a3082),(21,p 0x3262d465921071083084146922082),(12,p 0x3262d465921071083084144922082),(145,p 0x19316a32c9083884184922082),(160,p 0x19316a32a9083884184922082),(602,p 0x19316a2ea9083884184922082),(21,p 0x19316a2ea90838841848e1882),(157,p 0x19316a2ea90838841838e1882),(20,p 0x19316a2e990838841838e1882),(140,p 0x19316a2e890838841838e1882),(66,p 0x19316a26890838841838e1882),(140,p 0x3262d44c842038e1882)] ?_
  decide +kernel

theorem step15736 : Forces 13 101 8 [1,0,0,3,0,5,6,7,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step15737 : Forces 13 101 8 [1,0,0,3,0,5,6,0,7,4,0,2] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step15738 : Forces 13 101 8 [1,0,0,3,0,5,6,0,0,4,7,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step7252 : Forces 13 101 7 [1,0,0,3,0,5,6,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step15732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15733⟩, step15734⟩, True.intro⟩, step15735⟩, True.intro⟩, True.intro⟩, step15736⟩, step15737⟩, True.intro⟩, step15738⟩, True.intro⟩
  decide +kernel

theorem step15739 : Forces 13 101 8 [1,0,0,3,0,5,0,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step75065 : Forces 13 101 10 [1,7,0,3,0,5,0,6,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step75066 : Forces 13 101 10 [1,7,9,3,0,5,0,6,0,4,0,2] [] Required := by
  refine priced 10002 [(370,p 0x3262d464c4a0b94731120a40c51862883142),(186,p 0x3262d464c4a0890730d18a40c51852882942),(555,p 0x64c5a8a94941120e61a2948),(185,p 0x64c5a899294111ce61a2948),(556,p 0x64c5a899294111ce6162948)] ?_
  decide +kernel

theorem step75067 : Forces 13 101 10 [1,7,0,3,9,5,0,6,0,4,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step134918 : Forces 13 101 11 [1,7,0,3,0,5,9,6,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134919 : Forces 13 101 11 [1,7,10,3,0,5,9,6,0,4,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step134920 : Forces 13 101 11 [1,7,0,3,10,5,9,6,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step134921 : Forces 13 101 11 [1,7,0,3,0,5,9,6,10,4,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step134922 : Forces 13 101 11 [1,7,0,3,0,5,9,6,0,4,10,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step75068 : Forces 13 101 10 [1,7,0,3,0,5,9,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step134918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134919⟩, True.intro⟩, step134920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134921⟩, True.intro⟩, step134922⟩, True.intro⟩
  decide +kernel

theorem step75069 : Forces 13 101 10 [1,7,0,3,0,5,0,6,9,4,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134923 : Forces 13 101 11 [1,7,0,3,0,5,0,6,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134924 : Forces 13 101 11 [1,7,10,3,0,5,0,6,0,4,9,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step134925 : Forces 13 101 11 [1,7,0,3,10,5,0,6,0,4,9,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step134926 : Forces 13 101 11 [1,7,0,3,0,5,10,6,0,4,9,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step134927 : Forces 13 101 11 [1,7,0,3,0,5,0,6,10,4,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step75070 : Forces 13 101 10 [1,7,0,3,0,5,0,6,0,4,9,2] [] Required := by
  refine splitGap ?_ step134923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134924⟩, True.intro⟩, step134925⟩, True.intro⟩, step134926⟩, True.intro⟩, step134927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35235 : Forces 13 101 9 [1,7,0,3,0,5,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step75065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75066⟩, True.intro⟩, step75067⟩, True.intro⟩, step75068⟩, True.intro⟩, step75069⟩, True.intro⟩, step75070⟩, True.intro⟩
  decide +kernel

theorem step15740 : Forces 13 101 8 [1,7,0,3,0,5,0,6,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step35235
  decide +kernel

theorem step15741 : Forces 13 101 8 [1,0,7,3,0,5,0,6,0,4,0,2] [] Required := by
  refine priced 10004 [(156,p 0x64c5a8c98941528e62241481ca31a3082),(313,p 0x64c5a8c98941528e61e314818a3122082),(1094,p 0x64c5a8a94941120e61a314814a3122082)] ?_
  decide +kernel

theorem step15742 : Forces 13 101 8 [1,0,0,3,7,5,0,6,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step15743 : Forces 13 101 8 [1,0,0,3,0,5,7,6,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step15744 : Forces 13 101 8 [1,0,0,3,0,5,0,6,7,4,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step35236 : Forces 13 101 9 [1,0,0,3,0,5,0,6,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step35237 : Forces 13 101 9 [1,8,0,3,0,5,0,6,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35238 : Forces 13 101 9 [1,0,8,3,0,5,0,6,0,4,7,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step35239 : Forces 13 101 9 [1,0,0,3,8,5,0,6,0,4,7,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step35240 : Forces 13 101 9 [1,0,0,3,0,5,8,6,0,4,7,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step35241 : Forces 13 101 9 [1,0,0,3,0,5,0,6,8,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step15745 : Forces 13 101 8 [1,0,0,3,0,5,0,6,0,4,7,2] [] Required := by
  refine splitGap ?_ step35236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35237⟩, step35238⟩, True.intro⟩, step35239⟩, True.intro⟩, step35240⟩, True.intro⟩, step35241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7253 : Forces 13 101 7 [1,0,0,3,0,5,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step15739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15740⟩, step15741⟩, True.intro⟩, step15742⟩, True.intro⟩, step15743⟩, True.intro⟩, step15744⟩, True.intro⟩, step15745⟩, True.intro⟩
  decide +kernel

theorem step7254 : Forces 13 101 7 [1,0,0,3,0,5,0,0,6,4,0,2] [] Required := by
  refine priced 10003 [(147,p 0xc98b50c5a4ca649cc3c729069a3082),(453,p 0xc98b50c5a4ca649cc3c72905922082),(133,p 0xc98b50c5a4aa641cc3c72905922082),(534,p 0xc98b50c5a4aa641cc3c72904922082),(133,p 0xc98b50c5a4a9e39cc3c62904922082),(67,p 0xc98b50c5a4a9e39cc34629048a1082)] ?_
  decide +kernel

theorem step15746 : Forces 13 101 8 [1,0,0,3,0,5,0,0,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step15747 : Forces 13 101 8 [1,7,0,3,0,5,0,0,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15748 : Forces 13 101 8 [1,0,7,3,0,5,0,0,0,4,6,2] [] Required := by
  refine collision 2 4 9 11 10 ?_
  decide +kernel

theorem step15749 : Forces 13 101 8 [1,0,0,3,7,5,0,0,0,4,6,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step15750 : Forces 13 101 8 [1,0,0,3,0,5,7,0,0,4,6,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step75071 : Forces 13 101 10 [1,0,0,3,0,5,0,7,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step75072 : Forces 13 101 10 [1,9,0,3,0,5,0,7,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step75073 : Forces 13 101 10 [1,0,9,3,0,5,0,7,0,4,6,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step75074 : Forces 13 101 10 [1,0,0,3,9,5,0,7,0,4,6,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step75075 : Forces 13 101 10 [1,0,0,3,0,5,9,7,0,4,6,2] [] Required := by
  refine priced 10000 [(909,p 0xc98940a49c4a4c4482906922082),(909,p 0x529448a1082),(909,p 0x38a1082),(455,p 0xa1082)] ?_
  decide +kernel

theorem step75076 : Forces 13 101 10 [1,0,0,3,0,5,0,7,9,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step35242 : Forces 13 101 9 [1,0,0,3,0,5,0,7,0,4,6,2] [] Required := by
  refine splitGap ?_ step75071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75072⟩, step75073⟩, True.intro⟩, step75074⟩, True.intro⟩, step75075⟩, True.intro⟩, step75076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15751 : Forces 13 101 8 [1,0,0,3,0,5,0,7,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step35242
  decide +kernel

theorem step15752 : Forces 13 101 8 [1,0,0,3,0,5,0,0,7,4,6,2] [] Required := by
  refine priced 10001 [(182,p 0xcaa49cc4472905922082),(545,p 0xca641cc3c72905922082),(182,p 0x9a641cc3c62904922082),(546,p 0x9a241cc3c62904922082),(272,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step7255 : Forces 13 101 7 [1,0,0,3,0,5,0,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step15746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15747⟩, step15748⟩, True.intro⟩, step15749⟩, True.intro⟩, step15750⟩, step15751⟩, step15752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2901 : Forces 13 101 6 [1,0,0,3,0,5,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step7248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7249⟩, step7250⟩, True.intro⟩, step7251⟩, True.intro⟩, step7252⟩, step7253⟩, step7254⟩, True.intro⟩, step7255⟩, True.intro⟩
  decide +kernel

end Pure13L101
