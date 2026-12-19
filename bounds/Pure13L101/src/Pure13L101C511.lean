import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13412 : Forces 13 101 8 [1,5,0,0,0,4,0,0,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step13413 : Forces 13 101 8 [1,5,7,0,0,4,0,0,0,2,0,3] [] Required := by
  refine priced 10000 [(370,p 0xc98b51965528e62278c41862083102),(371,p 0xc98b51955120e61e68841842082102),(370,p 0xc98b51755120e61e68841842082102),(741,p 0xc98b5154511ce61a2108)] ?_
  decide +kernel

theorem step29253 : Forces 13 101 9 [1,5,0,7,0,4,0,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step29254 : Forces 13 101 9 [1,5,8,7,0,4,0,0,0,2,0,3] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb2b96731320a40e51862883142),(128,p 0x64c5a8cb2b96731120a40c51862883142),(45,p 0x64c5a8cb2a9473111ca40c51862883142),(21,p 0x19316a32ca241cc4472903146),(12,p 0xc98b51965120e6223148),(145,p 0xc98b51965120e61e3148),(160,p 0xc98b51955120e61e3148),(780,p 0xc98b51755120e61e3148),(20,p 0xc98b5174d120e61e3148),(140,p 0xc98b51745120e61e3148),(66,p 0x3262d44d1448398314a),(140,p 0x3262d44d13c7398314a)] ?_
  decide +kernel

theorem step29255 : Forces 13 101 9 [1,5,0,7,8,4,0,0,0,2,0,3] [] Required := by
  refine priced 10003 [(283,p 0x64c5a8cb2a94730839441c834618830c2),(472,p 0x64c5a8cb2a90730839441c834618830c2),(943,p 0x3262d45513c739818c6),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step62238 : Forces 13 101 10 [1,5,0,7,0,4,8,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step62239 : Forces 13 101 10 [1,5,9,7,0,4,8,0,0,2,0,3] [] Required := by
  refine priced 9998 [(45,p 0x3262d46592d0716831320a40e51862883142),(128,p 0x3262d46592d0716831120a40c51862883142),(45,p 0x3262d465929071483111ca40c51862883142),(21,p 0xc98b51964841c420c4472903146),(12,p 0x64c5a8cb2420e2106223148),(145,p 0x64c5a8cb2420e21061e3148),(160,p 0x64c5a8caa420e21061e3148),(780,p 0x64c5a8baa420e21061e3148),(20,p 0x64c5a8ba6420e21061e3148),(140,p 0x64c5a8ba2420e21061e3148),(66,p 0x19316a268908388418314a),(140,p 0x3262d44c8420314a)] ?_
  decide +kernel

theorem step62240 : Forces 13 101 10 [1,5,0,7,9,4,8,0,0,2,0,3] [] Required := by
  refine priced 10002 [(244,p 0x3262d4659310716830a41442083c718838c2),(732,p 0xc98b51954841c420c24418820c2),(609,p 0xc98b51544841c420c1c318818c2),(122,p 0x3262d454842018c6)] ?_
  decide +kernel

theorem step115030 : Forces 13 101 11 [1,5,0,7,0,4,8,9,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115031 : Forces 13 101 11 [1,5,10,7,0,4,8,9,0,2,0,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step115032 : Forces 13 101 11 [1,5,0,7,10,4,8,9,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step115033 : Forces 13 101 11 [1,5,0,7,0,4,8,9,10,2,0,3] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step115034 : Forces 13 101 11 [1,5,0,7,0,4,8,9,0,2,10,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step62241 : Forces 13 101 10 [1,5,0,7,0,4,8,9,0,2,0,3] [] Required := by
  refine splitGap ?_ step115030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115031⟩, True.intro⟩, step115032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115033⟩, True.intro⟩, step115034⟩, True.intro⟩
  decide +kernel

theorem step62242 : Forces 13 101 10 [1,5,0,7,0,4,8,0,9,2,0,3] [] Required := by
  refine priced 7 [(1,p 0x3262d431692a520e21061e39482c418820c2)] ?_
  decide +kernel

theorem step62243 : Forces 13 101 10 [1,5,0,7,0,4,8,0,0,2,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step29256 : Forces 13 101 9 [1,5,0,7,0,4,8,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step62238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62239⟩, True.intro⟩, step62240⟩, True.intro⟩, True.intro⟩, step62241⟩, step62242⟩, True.intro⟩, step62243⟩, True.intro⟩
  decide +kernel

theorem step62244 : Forces 13 101 10 [1,5,0,7,0,4,0,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62245 : Forces 13 101 10 [1,5,9,7,0,4,0,8,0,2,0,3] [] Required := by
  refine priced 9998 [(45,p 0x3262d464c4a0b96731320a40e51862883142),(128,p 0x3262d464c4a0b96731120a40c51862883142),(45,p 0x3262d464c4a0a9473111ca40c51862883142),(21,p 0xc98b51931282241cc4472903146),(12,p 0x64c5a8c98941120e6223148),(145,p 0x64c5a8c98941120e61e3148),(160,p 0x64c5a8c94941120e61e3148),(780,p 0x64c5a8b94941120e61e3148),(20,p 0x64c5a8b92941120e61e3148),(140,p 0x19316a16949120e61e3148),(66,p 0x64c5a84a52448398314a),(140,p 0x64c5a84a523c7398314a)] ?_
  decide +kernel

theorem step62246 : Forces 13 101 10 [1,5,0,7,9,4,0,8,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step115035 : Forces 13 101 11 [1,5,0,7,0,4,9,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115036 : Forces 13 101 11 [1,5,10,7,0,4,9,8,0,2,0,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step115037 : Forces 13 101 11 [1,5,0,7,10,4,9,8,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step115038 : Forces 13 101 11 [1,5,0,7,0,4,9,8,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step115039 : Forces 13 101 11 [1,5,0,7,0,4,9,8,0,2,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step62247 : Forces 13 101 10 [1,5,0,7,0,4,9,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step115035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115036⟩, True.intro⟩, step115037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115038⟩, True.intro⟩, step115039⟩, True.intro⟩
  decide +kernel

theorem step62248 : Forces 13 101 10 [1,5,0,7,0,4,0,8,9,2,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step115040 : Forces 13 101 11 [1,5,0,7,0,4,0,8,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115041 : Forces 13 101 11 [1,5,10,7,0,4,0,8,0,2,9,3] [] Required := by
  refine priced 10001 [(833,p 0xc96941120e61e3148),(834,p 0xb94941120e61a3148),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step115042 : Forces 13 101 11 [1,5,0,7,10,4,0,8,0,2,9,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step115043 : Forces 13 101 11 [1,5,0,7,0,4,10,8,0,2,9,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step115044 : Forces 13 101 11 [1,5,0,7,0,4,0,8,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62249 : Forces 13 101 10 [1,5,0,7,0,4,0,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step115040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115041⟩, True.intro⟩, step115042⟩, True.intro⟩, step115043⟩, True.intro⟩, step115044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29257 : Forces 13 101 9 [1,5,0,7,0,4,0,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step62244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62245⟩, True.intro⟩, step62246⟩, True.intro⟩, step62247⟩, True.intro⟩, step62248⟩, True.intro⟩, step62249⟩, True.intro⟩
  decide +kernel

theorem step29258 : Forces 13 101 9 [1,5,0,7,0,4,0,0,8,2,0,3] [] Required := by
  refine priced 10002 [(253,p 0x64c5a862d265528e622394834618830c2),(443,p 0x64c5a862d25d524e61e394824418820c2),(718,p 0x64c5a862d25511ce61e314824418820c2),(105,p 0x3262d444f1ce61a2948),(148,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step29259 : Forces 13 101 9 [1,5,0,7,0,4,0,0,0,2,8,3] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(833,p 0x113c7398314a)] ?_
  decide +kernel

theorem step13414 : Forces 13 101 8 [1,5,0,7,0,4,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29254⟩, True.intro⟩, step29255⟩, True.intro⟩, step29256⟩, step29257⟩, step29258⟩, True.intro⟩, step29259⟩, True.intro⟩
  decide +kernel

theorem step29260 : Forces 13 101 9 [1,5,0,0,7,4,0,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step29261 : Forces 13 101 9 [1,5,8,0,7,4,0,0,0,2,0,3] [] Required := by
  refine priced 9998 [(571,p 0x64c5a8cb2a94730839478c41862083102),(143,p 0x64c5a8caa890730739468c41852082902),(715,p 0x3262d45514473982108),(428,p 0x3262d45513c73982108)] ?_
  decide +kernel

theorem step29262 : Forces 13 101 9 [1,5,0,8,7,4,0,0,0,2,0,3] [] Required := by
  refine priced 10003 [(283,p 0x64c5a8cb2a94730839441c834618830c2),(472,p 0x64c5a8cb2a90730839441c834618830c2),(943,p 0x3262d45513c739818c6),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step29263 : Forces 13 101 9 [1,5,0,0,7,4,8,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e210610828f2c418820c2),(1,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step62250 : Forces 13 101 10 [1,5,0,0,7,4,0,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step62251 : Forces 13 101 10 [1,5,9,0,7,4,0,8,0,2,0,3] [] Required := by
  refine priced 10004 [(541,p 0x3262d464c4a0a94730839478c41862083102),(270,p 0x3262d45ca4a0890730739468a41842082102),(540,p 0x64c5a852524473982108),(541,p 0x64c5a852523c73982108)] ?_
  decide +kernel

theorem step62252 : Forces 13 101 10 [1,5,0,9,7,4,0,8,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62253 : Forces 13 101 10 [1,5,0,0,7,4,9,8,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62254 : Forces 13 101 10 [1,5,0,0,7,4,0,8,9,2,0,3] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step62255 : Forces 13 101 10 [1,5,0,0,7,4,0,8,0,2,9,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step29264 : Forces 13 101 9 [1,5,0,0,7,4,0,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step62250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62251⟩, step62252⟩, True.intro⟩, True.intro⟩, step62253⟩, True.intro⟩, step62254⟩, True.intro⟩, step62255⟩, True.intro⟩
  decide +kernel

theorem step29265 : Forces 13 101 9 [1,5,0,0,7,4,0,0,8,2,0,3] [] Required := by
  refine priced 9999 [(103,p 0x64c5a862d265928e614728f34618830c2),(464,p 0x64c5a862d265528e612728f34618830c2),(309,p 0x64c5a862d254f1ce60e728d24318818c2),(258,p 0x64c5a862d254f1ce60e728b24318818c2),(309,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step29266 : Forces 13 101 9 [1,5,0,0,7,4,0,0,0,2,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step13415 : Forces 13 101 8 [1,5,0,0,7,4,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29261⟩, step29262⟩, True.intro⟩, True.intro⟩, step29263⟩, step29264⟩, step29265⟩, True.intro⟩, step29266⟩, True.intro⟩
  decide +kernel

theorem step29267 : Forces 13 101 9 [1,5,0,0,0,4,7,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step29268 : Forces 13 101 9 [1,5,8,0,0,4,7,0,0,2,0,3] [] Required := by
  refine priced 10001 [(385,p 0x64c5a8cb2520e29062278c41862083102),(384,p 0x64c5a8caa520e21062268a41842082102),(1154,p 0xc98b51544841c6922106)] ?_
  decide +kernel

theorem step62256 : Forces 13 101 10 [1,5,0,8,0,4,7,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step62257 : Forces 13 101 10 [1,5,9,8,0,4,7,0,0,2,0,3] [] Required := by
  refine priced 9998 [(45,p 0x3262d46592d0716831320a40e51862883142),(128,p 0x3262d46592d0716831120a40c51862883142),(45,p 0x3262d465929071483111ca40c51862883142),(21,p 0xc98b51964841c420c4472903146),(12,p 0x64c5a8cb2420e2106223148),(145,p 0x64c5a8cb2420e21061e3148),(160,p 0x64c5a8caa420e21061e3148),(780,p 0x64c5a8baa420e21061e3148),(20,p 0x64c5a8ba6420e21061e3148),(140,p 0x64c5a8ba2420e21061e3148),(66,p 0x19316a268908388418314a),(140,p 0x3262d44c8420314a)] ?_
  decide +kernel

theorem step62258 : Forces 13 101 10 [1,5,0,8,9,4,7,0,0,2,0,3] [] Required := by
  refine priced 10002 [(244,p 0x3262d4659310716830a41442083c718838c2),(732,p 0xc98b51954841c420c24418820c2),(609,p 0xc98b51544841c420c1c318818c2),(122,p 0x3262d454842018c6)] ?_
  decide +kernel

theorem step115045 : Forces 13 101 11 [1,5,0,8,0,4,7,9,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115046 : Forces 13 101 11 [1,5,10,8,0,4,7,9,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step115047 : Forces 13 101 11 [1,5,0,8,10,4,7,9,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(2,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step115048 : Forces 13 101 11 [1,5,0,8,0,4,7,9,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step409162 : Forces 13 101 15 [1,5,0,8,0,4,7,9,0,2,10,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409163 : Forces 13 101 15 [1,5,14,8,0,4,7,9,0,2,10,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step449454 : Forces 13 101 18 [1,5,0,8,14,4,7,9,0,2,10,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449455 : Forces 13 101 18 [1,5,17,8,14,4,7,9,0,2,10,3] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step449456 : Forces 13 101 18 [1,5,0,8,14,4,7,9,17,2,10,3] [] Required := by
  refine collision 3 6 7 9 26 ?_
  decide +kernel

theorem step445305 : Forces 13 101 17 [1,5,0,8,14,4,7,9,0,2,10,3] [] Required := by
  refine splitGap ?_ step449454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434377 : Forces 13 101 16 [1,5,0,8,14,4,7,9,0,2,10,3] [] Required := by
  refine advance 6 8 ?_ step445305
  decide +kernel

theorem step409164 : Forces 13 101 15 [1,5,0,8,14,4,7,9,0,2,10,3] [] Required := by
  refine advance 9 12 ?_ step434377
  decide +kernel

theorem step409165 : Forces 13 101 15 [1,5,0,8,0,4,7,9,14,2,10,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step359146 : Forces 13 101 14 [1,5,0,8,0,4,7,9,0,2,10,3] [] Required := by
  refine splitGap ?_ step409162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409163⟩, True.intro⟩, step409164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270619 : Forces 13 101 13 [1,5,0,8,0,4,7,9,0,2,10,3] [] Required := by
  refine advance 10 12 ?_ step359146
  decide +kernel

theorem step182860 : Forces 13 101 12 [1,5,0,8,0,4,7,9,0,2,10,3] [] Required := by
  refine advance 9 11 ?_ step270619
  decide +kernel

theorem step115049 : Forces 13 101 11 [1,5,0,8,0,4,7,9,0,2,10,3] [] Required := by
  refine advance 5 7 ?_ step182860
  decide +kernel

theorem step62259 : Forces 13 101 10 [1,5,0,8,0,4,7,9,0,2,0,3] [] Required := by
  refine splitGap ?_ step115045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115046⟩, True.intro⟩, step115047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115048⟩, True.intro⟩, step115049⟩, True.intro⟩
  decide +kernel

theorem step62260 : Forces 13 101 10 [1,5,0,8,0,4,7,0,9,2,0,3] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step62261 : Forces 13 101 10 [1,5,0,8,0,4,7,0,0,2,9,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step29269 : Forces 13 101 9 [1,5,0,8,0,4,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step62256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62257⟩, True.intro⟩, step62258⟩, True.intro⟩, True.intro⟩, step62259⟩, step62260⟩, True.intro⟩, step62261⟩, True.intro⟩
  decide +kernel

theorem step29270 : Forces 13 101 9 [1,5,0,0,8,4,7,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e210610828f2c418820c2),(1,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step62262 : Forces 13 101 10 [1,5,0,0,0,4,7,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step62263 : Forces 13 101 10 [1,5,9,0,0,4,7,8,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step115050 : Forces 13 101 11 [1,5,0,9,0,4,7,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115051 : Forces 13 101 11 [1,5,10,9,0,4,7,8,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step115052 : Forces 13 101 11 [1,5,0,9,10,4,7,8,0,2,0,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step115053 : Forces 13 101 11 [1,5,0,9,0,4,7,8,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step115054 : Forces 13 101 11 [1,5,0,9,0,4,7,8,0,2,10,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step62264 : Forces 13 101 10 [1,5,0,9,0,4,7,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step115050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115051⟩, True.intro⟩, step115052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115053⟩, True.intro⟩, step115054⟩, True.intro⟩
  decide +kernel

theorem step62265 : Forces 13 101 10 [1,5,0,0,9,4,7,8,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62266 : Forces 13 101 10 [1,5,0,0,0,4,7,8,9,2,0,3] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step62267 : Forces 13 101 10 [1,5,0,0,0,4,7,8,0,2,9,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step29271 : Forces 13 101 9 [1,5,0,0,0,4,7,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step62262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62263⟩, step62264⟩, step62265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62266⟩, True.intro⟩, step62267⟩, True.intro⟩
  decide +kernel

theorem step29272 : Forces 13 101 9 [1,5,0,0,0,4,7,0,8,2,0,3] [] Required := by
  refine priced 10002 [(455,p 0x64c5a862d254a41c420c3cf2c418820c2),(454,p 0x64c5a862d254a41c420c3cf24418820c2),(455,p 0x64c5a862d254a41c420c3cd24418820c2),(454,p 0x64c5a842103491c318818c2)] ?_
  decide +kernel

theorem step29273 : Forces 13 101 9 [1,5,0,0,0,4,7,0,0,2,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step13416 : Forces 13 101 8 [1,5,0,0,0,4,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29268⟩, step29269⟩, step29270⟩, True.intro⟩, True.intro⟩, step29271⟩, step29272⟩, True.intro⟩, step29273⟩, True.intro⟩
  decide +kernel

theorem step29274 : Forces 13 101 9 [1,5,0,0,0,4,0,7,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62268 : Forces 13 101 10 [1,5,8,0,0,4,0,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step62269 : Forces 13 101 10 [1,5,8,9,0,4,0,7,0,2,0,3] [] Required := by
  refine priced 9998 [(45,p 0x3262d464c4a0b96731320a40e51862883142),(128,p 0x3262d464c4a0b96731120a40c51862883142),(45,p 0x3262d464c4a0a9473111ca40c51862883142),(21,p 0xc98b51931282241cc4472903146),(12,p 0x64c5a8c98941120e6223148),(145,p 0x64c5a8c98941120e61e3148),(160,p 0x64c5a8c94941120e61e3148),(780,p 0x64c5a8b94941120e61e3148),(20,p 0x64c5a8b92941120e61e3148),(140,p 0x19316a16949120e61e3148),(66,p 0x64c5a84a52448398314a),(140,p 0x64c5a84a523c7398314a)] ?_
  decide +kernel

theorem step62270 : Forces 13 101 10 [1,5,8,0,9,4,0,7,0,2,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step62271 : Forces 13 101 10 [1,5,8,0,0,4,9,7,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step62272 : Forces 13 101 10 [1,5,8,0,0,4,0,7,9,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e62689041862083102),(104,p 0x3262d4316918b41728e62678e41862083102),(48,p 0x3262d4316918b41728e62278e41862083102),(19,p 0x3262d4316918b41720e62278e41852082902),(200,p 0x3262d4316918b41720e62268c41852082902),(200,p 0x3262d4316918b41520e62268c41852082902),(19,p 0x3262d4316916b41520e62268c41852082902),(19,p 0x3262d4316916b41120e61e68a41852082902),(57,p 0x3262d4316916b41120e61e58a41842082102),(38,p 0x19316a18b49120e61e58a41842082102),(19,p 0xc98b51120e61a58a41842082102),(915,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step62273 : Forces 13 101 10 [1,5,8,0,0,4,0,7,0,2,9,3] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step29275 : Forces 13 101 9 [1,5,8,0,0,4,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step62268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62269⟩, step62270⟩, True.intro⟩, step62271⟩, True.intro⟩, step62272⟩, True.intro⟩, step62273⟩, True.intro⟩
  decide +kernel

theorem step62274 : Forces 13 101 10 [1,5,0,8,0,4,0,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62275 : Forces 13 101 10 [1,5,9,8,0,4,0,7,0,2,0,3] [] Required := by
  refine priced 9998 [(45,p 0x3262d464c4a0b96731320a40e51862883142),(128,p 0x3262d464c4a0b96731120a40c51862883142),(45,p 0x3262d464c4a0a9473111ca40c51862883142),(21,p 0xc98b51931282241cc4472903146),(12,p 0x64c5a8c98941120e6223148),(145,p 0x64c5a8c98941120e61e3148),(160,p 0x64c5a8c94941120e61e3148),(780,p 0x64c5a8b94941120e61e3148),(20,p 0x64c5a8b92941120e61e3148),(140,p 0x19316a16949120e61e3148),(66,p 0x64c5a84a52448398314a),(140,p 0x64c5a84a523c7398314a)] ?_
  decide +kernel

theorem step62276 : Forces 13 101 10 [1,5,0,8,9,4,0,7,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step115055 : Forces 13 101 11 [1,5,0,8,0,4,9,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115056 : Forces 13 101 11 [1,5,10,8,0,4,9,7,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step115057 : Forces 13 101 11 [1,5,0,8,10,4,9,7,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(2,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step115058 : Forces 13 101 11 [1,5,0,8,0,4,9,7,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step115059 : Forces 13 101 11 [1,5,0,8,0,4,9,7,0,2,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step62277 : Forces 13 101 10 [1,5,0,8,0,4,9,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step115055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115056⟩, True.intro⟩, step115057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115058⟩, True.intro⟩, step115059⟩, True.intro⟩
  decide +kernel

theorem step62278 : Forces 13 101 10 [1,5,0,8,0,4,0,7,9,2,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step115060 : Forces 13 101 11 [1,5,0,8,0,4,0,7,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115061 : Forces 13 101 11 [1,5,10,8,0,4,0,7,0,2,9,3] [] Required := by
  refine priced 10001 [(833,p 0xc96941120e61e3148),(834,p 0xb94941120e61a3148),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step115062 : Forces 13 101 11 [1,5,0,8,10,4,0,7,0,2,9,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step115063 : Forces 13 101 11 [1,5,0,8,0,4,10,7,0,2,9,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step115064 : Forces 13 101 11 [1,5,0,8,0,4,0,7,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62279 : Forces 13 101 10 [1,5,0,8,0,4,0,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step115060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115061⟩, True.intro⟩, step115062⟩, True.intro⟩, step115063⟩, True.intro⟩, step115064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29276 : Forces 13 101 9 [1,5,0,8,0,4,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step62274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62275⟩, True.intro⟩, step62276⟩, True.intro⟩, step62277⟩, True.intro⟩, step62278⟩, True.intro⟩, step62279⟩, True.intro⟩
  decide +kernel

theorem step62280 : Forces 13 101 10 [1,5,0,0,8,4,0,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step115065 : Forces 13 101 11 [1,5,9,0,8,4,0,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step115066 : Forces 13 101 11 [1,5,9,10,8,4,0,7,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step115067 : Forces 13 101 11 [1,5,9,0,8,4,10,7,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step115068 : Forces 13 101 11 [1,5,9,0,8,4,0,7,10,2,0,3] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step115069 : Forces 13 101 11 [1,5,9,0,8,4,0,7,0,2,10,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step62281 : Forces 13 101 10 [1,5,9,0,8,4,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step115065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115066⟩, True.intro⟩, True.intro⟩, step115067⟩, True.intro⟩, step115068⟩, True.intro⟩, step115069⟩, True.intro⟩
  decide +kernel

theorem step62282 : Forces 13 101 10 [1,5,0,9,8,4,0,7,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62283 : Forces 13 101 10 [1,5,0,0,8,4,9,7,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62284 : Forces 13 101 10 [1,5,0,0,8,4,0,7,9,2,0,3] [] Required := by
  refine priced 10002 [(667,p 0x3262d4316918b41528e610728d34618830c2),(666,p 0x3262d4316916b41120e60e728d1c318818c2)] ?_
  decide +kernel

theorem step62285 : Forces 13 101 10 [1,5,0,0,8,4,0,7,0,2,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step29277 : Forces 13 101 9 [1,5,0,0,8,4,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step62280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62281⟩, step62282⟩, True.intro⟩, True.intro⟩, step62283⟩, True.intro⟩, step62284⟩, True.intro⟩, step62285⟩, True.intro⟩
  decide +kernel

theorem step62286 : Forces 13 101 10 [1,5,0,0,0,4,8,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step62287 : Forces 13 101 10 [1,5,9,0,0,4,8,7,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step115070 : Forces 13 101 11 [1,5,0,9,0,4,8,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step115071 : Forces 13 101 11 [1,5,10,9,0,4,8,7,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step115072 : Forces 13 101 11 [1,5,0,9,10,4,8,7,0,2,0,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step115073 : Forces 13 101 11 [1,5,0,9,0,4,8,7,10,2,0,3] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step115074 : Forces 13 101 11 [1,5,0,9,0,4,8,7,0,2,10,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step62288 : Forces 13 101 10 [1,5,0,9,0,4,8,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step115070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115071⟩, True.intro⟩, step115072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115073⟩, True.intro⟩, step115074⟩, True.intro⟩
  decide +kernel

theorem step62289 : Forces 13 101 10 [1,5,0,0,9,4,8,7,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62290 : Forces 13 101 10 [1,5,0,0,0,4,8,7,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step62291 : Forces 13 101 10 [1,5,0,0,0,4,8,7,0,2,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step29278 : Forces 13 101 9 [1,5,0,0,0,4,8,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step62286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62287⟩, step62288⟩, step62289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62290⟩, True.intro⟩, step62291⟩, True.intro⟩
  decide +kernel

theorem step29279 : Forces 13 101 9 [1,5,0,0,0,4,0,7,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62292 : Forces 13 101 10 [1,5,0,0,0,4,0,7,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62293 : Forces 13 101 10 [1,5,9,0,0,4,0,7,0,2,8,3] [] Required := by
  refine priced 2 [(1,p 0x14948f1ce61a2108)] ?_
  decide +kernel

theorem step270620 : Forces 13 101 13 [1,5,0,9,0,4,0,7,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step270621 : Forces 13 101 13 [1,5,12,9,0,4,0,7,0,2,8,3] [] Required := by
  refine priced 10001 [(1667,p 0xb94941120e61a3148),(833,p 0x992941120e61a3148)] ?_
  decide +kernel

theorem step409166 : Forces 13 101 15 [1,5,0,9,12,4,0,7,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step409167 : Forces 13 101 15 [1,5,14,9,12,4,0,7,0,2,8,3] [] Required := by
  refine priced 10002 [(1667,p 0x32525044839839ca),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step409168 : Forces 13 101 15 [1,5,0,9,12,4,14,7,0,2,8,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step409169 : Forces 13 101 15 [1,5,0,9,12,4,0,7,14,2,8,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step359147 : Forces 13 101 14 [1,5,0,9,12,4,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step409166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409168⟩, True.intro⟩, step409169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270622 : Forces 13 101 13 [1,5,0,9,12,4,0,7,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359147
  decide +kernel

theorem step409170 : Forces 13 101 15 [1,5,0,9,0,4,12,7,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409171 : Forces 13 101 15 [1,5,14,9,0,4,12,7,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step409172 : Forces 13 101 15 [1,5,0,9,14,4,12,7,0,2,8,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step409173 : Forces 13 101 15 [1,5,0,9,0,4,12,7,14,2,8,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step359148 : Forces 13 101 14 [1,5,0,9,0,4,12,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step409170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409171⟩, True.intro⟩, step409172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270623 : Forces 13 101 13 [1,5,0,9,0,4,12,7,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359148
  decide +kernel

theorem step270624 : Forces 13 101 13 [1,5,0,9,0,4,0,7,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182861 : Forces 13 101 12 [1,5,0,9,0,4,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step270620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270621⟩, True.intro⟩, step270622⟩, True.intro⟩, step270623⟩, True.intro⟩, step270624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115075 : Forces 13 101 11 [1,5,0,9,0,4,0,7,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182861
  decide +kernel

theorem step62294 : Forces 13 101 10 [1,5,0,9,0,4,0,7,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115075
  decide +kernel

theorem step62295 : Forces 13 101 10 [1,5,0,0,9,4,0,7,0,2,8,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step62296 : Forces 13 101 10 [1,5,0,0,0,4,9,7,0,2,8,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step62297 : Forces 13 101 10 [1,5,0,0,0,4,0,7,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29280 : Forces 13 101 9 [1,5,0,0,0,4,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step62292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62293⟩, step62294⟩, step62295⟩, True.intro⟩, step62296⟩, True.intro⟩, step62297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13417 : Forces 13 101 8 [1,5,0,0,0,4,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step29274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29275⟩, step29276⟩, step29277⟩, True.intro⟩, step29278⟩, True.intro⟩, step29279⟩, True.intro⟩, step29280⟩, True.intro⟩
  decide +kernel

theorem step13418 : Forces 13 101 8 [1,5,0,0,0,4,0,0,7,2,0,3] [] Required := by
  refine priced 10002 [(135,p 0xc98b50c5a4caa51cc4cf34618830c2),(61,p 0xc98b50c5a4aaa49cc3cd2c418820c2),(649,p 0xc98b50c5a4aa641cc3cd2c418820c2),(49,p 0xc98b50c5a4aa639cc3cd2c418820c2),(61,p 0xc98b50c5a4aa639cc3cd24418820c2),(587,p 0xc98b50c5a4aa639cc3cd24318818c2),(61,p 0xc98b50c5a4aa639cc3cb24318818c2),(37,p 0x64b5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step13419 : Forces 13 101 8 [1,5,0,0,0,4,0,0,0,2,7,3] [] Required := by
  refine priced 10002 [(1071,p 0x32aa241cc3cd24418820c2),(358,p 0x32aa241cc3cd24318818c2),(357,p 0x2a8a239cc3491c318818c2),(357,p 0xaa239ce3491c318818c2),(1428,p 0x111ce7162108)] ?_
  decide +kernel

theorem step6312 : Forces 13 101 7 [1,5,0,0,0,4,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step13412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13413⟩, step13414⟩, step13415⟩, True.intro⟩, step13416⟩, step13417⟩, step13418⟩, True.intro⟩, step13419⟩, True.intro⟩
  decide +kernel

theorem step2459 : Forces 13 101 6 [1,5,0,0,0,4,0,0,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step6312
  decide +kernel

theorem step2460 : Forces 13 101 6 [1,0,5,0,0,4,0,0,0,2,0,3] [] Required := by
  refine priced 10000 [(310,p 0x19316a32caa51cc44f18831a3082),(44,p 0x19316a32caa51cc44f1883162882),(177,p 0x19316a32caa49cc44d1883122082),(265,p 0x19316a32ba241cc44d1883122082),(974,p 0x19316a2a8a239cc34910830e1882)] ?_
  decide +kernel

end Pure13L101
