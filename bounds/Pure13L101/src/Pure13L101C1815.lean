import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45228 : Forces 13 101 9 [2,1,0,7,0,6,0,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step45229 : Forces 13 101 9 [2,1,8,7,0,6,0,0,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step45230 : Forces 13 101 9 [2,1,0,7,8,6,0,0,0,5,0,4] [] Required := by
  refine priced 10002 [(533,p 0x64c5a8cb2a94730839441c834618830c2),(134,p 0x64c5a8caa990730739439c82c518828c2),(266,p 0x64c5a8caa990730739439c824418820c2),(134,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step93281 : Forces 13 101 10 [2,1,0,7,0,6,8,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step93282 : Forces 13 101 10 [2,1,9,7,0,6,8,0,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d0714831320a41051862883142),(104,p 0x3262d46592d071483131ca40e51862883142),(48,p 0x3262d46592d071483111ca40e51862883142),(19,p 0x3262d46592d071083111ca40e51852882942),(200,p 0x3262d46592d0710831118a40c51852882942),(200,p 0x3262d4659290710831118a40c51852882942),(19,p 0x3262d4657290710831118a40c51852882942),(19,p 0x3262d4657210710830f18a40a51852882942),(57,p 0xc98b5195c841c420c3c52902946),(38,p 0xc98b51954841c420c3c52902946),(19,p 0xc98b51554841c420c3452902946),(915,p 0xc98b51544841c314a)] ?_
  decide +kernel

theorem step93283 : Forces 13 101 10 [2,1,0,7,9,6,8,0,0,5,0,4] [] Required := by
  refine priced 84 [(1,p 0x3262d4659310716830a4144a083c718838c2),(3,p 0x3262d46592d0714830941442083c718838c2),(4,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step93284 : Forces 13 101 10 [2,1,0,7,0,6,8,9,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(625,p 0x19316a2e525025271e314824418820c2),(208,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step93285 : Forces 13 101 10 [2,1,0,7,0,6,8,0,9,5,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step93286 : Forces 13 101 10 [2,1,0,7,0,6,8,0,0,5,9,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step45231 : Forces 13 101 9 [2,1,0,7,0,6,8,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step93281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93282⟩, True.intro⟩, step93283⟩, True.intro⟩, True.intro⟩, step93284⟩, step93285⟩, True.intro⟩, step93286⟩, True.intro⟩
  decide +kernel

theorem step93287 : Forces 13 101 10 [2,1,0,7,0,6,0,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93288 : Forces 13 101 10 [2,1,9,7,0,6,0,8,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0b94731320a41051862883142),(104,p 0x3262d464c4a0b9473131ca40e51862883142),(48,p 0x3262d464c4a0b9473111ca40e51862883142),(19,p 0x3262d464c4a0b9073111ca40e51852882942),(200,p 0x3262d464c4a0b90731118a40c51852882942),(200,p 0x3262d464c4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0890730f18a40a51852882942),(57,p 0xc98b5192d282241cc3c52902946),(38,p 0xc98b51929282241cc3c52902946),(19,p 0xc98b51529282241cc3452902946),(915,p 0x64c5a85252447398314a)] ?_
  decide +kernel

theorem step93289 : Forces 13 101 10 [2,1,0,7,9,6,0,8,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step93290 : Forces 13 101 10 [2,1,0,7,0,6,9,8,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(625,p 0x19316a2e525025271e314824418820c2),(208,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step93291 : Forces 13 101 10 [2,1,0,7,0,6,0,8,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156233 : Forces 13 101 11 [2,1,0,7,0,6,0,8,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156234 : Forces 13 101 11 [2,1,10,7,0,6,0,8,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156235 : Forces 13 101 11 [2,1,0,7,10,6,0,8,0,5,9,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step156236 : Forces 13 101 11 [2,1,0,7,0,6,10,8,0,5,9,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step156237 : Forces 13 101 11 [2,1,0,7,0,6,0,8,10,5,9,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step93292 : Forces 13 101 10 [2,1,0,7,0,6,0,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step156233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156234⟩, True.intro⟩, step156235⟩, True.intro⟩, step156236⟩, True.intro⟩, step156237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45232 : Forces 13 101 9 [2,1,0,7,0,6,0,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step93287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93288⟩, True.intro⟩, step93289⟩, True.intro⟩, step93290⟩, True.intro⟩, step93291⟩, True.intro⟩, step93292⟩, True.intro⟩
  decide +kernel

theorem step45233 : Forces 13 101 9 [2,1,0,7,0,6,0,0,8,5,0,4] [] Required := by
  refine priced 10002 [(408,p 0x64c5a862d265524e622394834618828c2),(102,p 0x64c5a862d25d320e61e394824418820c2),(612,p 0x64c5a862d255320e61e394824418820c2),(102,p 0x64c5a862d255320e61a314824418820c2),(103,p 0x64c5a862d255120e61a314824418820c2)] ?_
  decide +kernel

theorem step93293 : Forces 13 101 10 [2,1,0,7,0,6,0,0,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93294 : Forces 13 101 10 [2,1,9,7,0,6,0,0,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step156238 : Forces 13 101 11 [2,1,0,7,9,6,0,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step156239 : Forces 13 101 11 [2,1,10,7,9,6,0,0,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step156240 : Forces 13 101 11 [2,1,0,7,9,6,10,0,0,5,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step156241 : Forces 13 101 11 [2,1,0,7,9,6,0,10,0,5,8,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b94730839441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step156242 : Forces 13 101 11 [2,1,0,7,9,6,0,0,10,5,8,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step93295 : Forces 13 101 10 [2,1,0,7,9,6,0,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step156238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156240⟩, step156241⟩, step156242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156243 : Forces 13 101 11 [2,1,0,7,0,6,9,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156244 : Forces 13 101 11 [2,1,10,7,0,6,9,0,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step156245 : Forces 13 101 11 [2,1,0,7,10,6,9,0,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step238068 : Forces 13 101 12 [2,1,0,7,0,6,9,10,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238069 : Forces 13 101 12 [2,1,11,7,0,6,9,10,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step238070 : Forces 13 101 12 [2,1,0,7,11,6,9,10,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step238071 : Forces 13 101 12 [2,1,0,7,0,6,9,10,11,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step156246 : Forces 13 101 11 [2,1,0,7,0,6,9,10,0,5,8,4] [] Required := by
  refine splitGap ?_ step238068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238069⟩, True.intro⟩, step238070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156247 : Forces 13 101 11 [2,1,0,7,0,6,9,0,10,5,8,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step93296 : Forces 13 101 10 [2,1,0,7,0,6,9,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step156243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156244⟩, True.intro⟩, step156245⟩, True.intro⟩, True.intro⟩, step156246⟩, step156247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156248 : Forces 13 101 11 [2,1,0,7,0,6,0,9,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156249 : Forces 13 101 11 [2,1,10,7,0,6,0,9,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step156250 : Forces 13 101 11 [2,1,0,7,10,6,0,9,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step238072 : Forces 13 101 12 [2,1,0,7,0,6,10,9,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238073 : Forces 13 101 12 [2,1,11,7,0,6,10,9,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step238074 : Forces 13 101 12 [2,1,0,7,11,6,10,9,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step238075 : Forces 13 101 12 [2,1,0,7,0,6,10,9,11,5,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step156251 : Forces 13 101 11 [2,1,0,7,0,6,10,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step238072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238073⟩, True.intro⟩, step238074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156252 : Forces 13 101 11 [2,1,0,7,0,6,0,9,10,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93297 : Forces 13 101 10 [2,1,0,7,0,6,0,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step156248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156249⟩, True.intro⟩, step156250⟩, True.intro⟩, step156251⟩, True.intro⟩, step156252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93298 : Forces 13 101 10 [2,1,0,7,0,6,0,0,9,5,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step45234 : Forces 13 101 9 [2,1,0,7,0,6,0,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step93293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93294⟩, True.intro⟩, step93295⟩, True.intro⟩, step93296⟩, step93297⟩, step93298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20002 : Forces 13 101 8 [2,1,0,7,0,6,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step45228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45229⟩, True.intro⟩, step45230⟩, True.intro⟩, step45231⟩, step45232⟩, step45233⟩, True.intro⟩, step45234⟩, True.intro⟩
  decide +kernel

theorem step45235 : Forces 13 101 9 [2,1,0,0,7,6,0,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step45236 : Forces 13 101 9 [2,1,8,0,7,6,0,0,0,5,0,4] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8cb2a92730839478c41862083102),(715,p 0x3262d45513c73982108),(357,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step45237 : Forces 13 101 9 [2,1,0,8,7,6,0,0,0,5,0,4] [] Required := by
  refine priced 10002 [(533,p 0x64c5a8cb2a94730839441c834618830c2),(134,p 0x64c5a8caa990730739439c82c518828c2),(266,p 0x64c5a8caa990730739439c824418820c2),(134,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step45238 : Forces 13 101 9 [2,1,0,0,7,6,8,0,0,5,0,4] [] Required := by
  refine priced 10000 [(154,p 0x64c5a8cb2620e2d061482913c718838c2),(102,p 0x64c5a8cb2620e29061482913c718838c2),(154,p 0x64c5a8cb2620e29061482913c718830c2),(205,p 0x19316a32990838d1c318818c2),(308,p 0x19316a2a890838d1c318818c2),(821,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step93299 : Forces 13 101 10 [2,1,0,0,7,6,0,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step93300 : Forces 13 101 10 [2,1,9,0,7,6,0,8,0,5,0,4] [] Required := by
  refine priced 10000 [(714,p 0x3262d464c4a0a92730839478c41862083102),(715,p 0x19316a2a4a504473982108),(714,p 0xb5ac39ce),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step93301 : Forces 13 101 10 [2,1,0,9,7,6,0,8,0,5,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step93302 : Forces 13 101 10 [2,1,0,0,7,6,9,8,0,5,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step93303 : Forces 13 101 10 [2,1,0,0,7,6,0,8,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step93304 : Forces 13 101 10 [2,1,0,0,7,6,0,8,0,5,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step45239 : Forces 13 101 9 [2,1,0,0,7,6,0,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step93299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93300⟩, step93301⟩, True.intro⟩, True.intro⟩, step93302⟩, True.intro⟩, step93303⟩, True.intro⟩, step93304⟩, True.intro⟩
  decide +kernel

theorem step45240 : Forces 13 101 9 [2,1,0,0,7,6,0,0,8,5,0,4] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step45241 : Forces 13 101 9 [2,1,0,0,7,6,0,0,0,5,8,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step20003 : Forces 13 101 8 [2,1,0,0,7,6,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step45235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45236⟩, step45237⟩, True.intro⟩, True.intro⟩, step45238⟩, step45239⟩, step45240⟩, True.intro⟩, step45241⟩, True.intro⟩
  decide +kernel

theorem step45242 : Forces 13 101 9 [2,1,0,0,0,6,7,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step45243 : Forces 13 101 9 [2,1,8,0,0,6,7,0,0,5,0,4] [] Required := by
  refine priced 10002 [(65,p 0x64c5a8cb2620e2d062a88e41872083902),(194,p 0x64c5a8cb2520e29062678c41862083102),(627,p 0x64c5a8caa4a0e21061e58841842082102),(561,p 0x64c5a8aa2420e21061e58841842082102),(432,p 0x3262d455121071e2108)] ?_
  decide +kernel

theorem step93305 : Forces 13 101 10 [2,1,0,8,0,6,7,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step93306 : Forces 13 101 10 [2,1,9,8,0,6,7,0,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d0714831320a41051862883142),(104,p 0x3262d46592d071483131ca40e51862883142),(48,p 0x3262d46592d071483111ca40e51862883142),(19,p 0x3262d46592d071083111ca40e51852882942),(200,p 0x3262d46592d0710831118a40c51852882942),(200,p 0x3262d4659290710831118a40c51852882942),(19,p 0x3262d4657290710831118a40c51852882942),(19,p 0x3262d4657210710830f18a40a51852882942),(57,p 0xc98b5195c841c420c3c52902946),(38,p 0xc98b51954841c420c3c52902946),(19,p 0xc98b51554841c420c3452902946),(915,p 0xc98b51544841c314a)] ?_
  decide +kernel

theorem step93307 : Forces 13 101 10 [2,1,0,8,9,6,7,0,0,5,0,4] [] Required := by
  refine priced 84 [(1,p 0x3262d4659310716830a4144a083c718838c2),(3,p 0x3262d46592d0714830941442083c718838c2),(4,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step93308 : Forces 13 101 10 [2,1,0,8,0,6,7,9,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(625,p 0x19316a2e525025271e314824418820c2),(208,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step93309 : Forces 13 101 10 [2,1,0,8,0,6,7,0,9,5,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step93310 : Forces 13 101 10 [2,1,0,8,0,6,7,0,0,5,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step45244 : Forces 13 101 9 [2,1,0,8,0,6,7,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step93305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93306⟩, True.intro⟩, step93307⟩, True.intro⟩, True.intro⟩, step93308⟩, step93309⟩, True.intro⟩, step93310⟩, True.intro⟩
  decide +kernel

theorem step45245 : Forces 13 101 9 [2,1,0,0,8,6,7,0,0,5,0,4] [] Required := by
  refine priced 10000 [(154,p 0x64c5a8cb2620e2d061482913c718838c2),(102,p 0x64c5a8cb2620e29061482913c718838c2),(154,p 0x64c5a8cb2620e29061482913c718830c2),(205,p 0x19316a32990838d1c318818c2),(308,p 0x19316a2a890838d1c318818c2),(821,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step93311 : Forces 13 101 10 [2,1,0,0,0,6,7,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step93312 : Forces 13 101 10 [2,1,9,0,0,6,7,8,0,5,0,4] [] Required := by
  refine priced 10001 [(89,p 0x3262d464c4a0624e2d262a89041882083902),(415,p 0x19316a2a525025271e58841842082102),(1069,p 0xc98b51529281e58841842082102),(415,p 0xc98b51529281e2108),(475,p 0x325ad425291a2108)] ?_
  decide +kernel

theorem step93313 : Forces 13 101 10 [2,1,0,9,0,6,7,8,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(625,p 0x19316a2e525025271e314824418820c2),(208,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step93314 : Forces 13 101 10 [2,1,0,0,9,6,7,8,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step93315 : Forces 13 101 10 [2,1,0,0,0,6,7,8,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step93316 : Forces 13 101 10 [2,1,0,0,0,6,7,8,0,5,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step45246 : Forces 13 101 9 [2,1,0,0,0,6,7,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step93311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93312⟩, step93313⟩, step93314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93315⟩, True.intro⟩, step93316⟩, True.intro⟩
  decide +kernel

theorem step45247 : Forces 13 101 9 [2,1,0,0,0,6,7,0,8,5,0,4] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step45248 : Forces 13 101 9 [2,1,0,0,0,6,7,0,0,5,8,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step20004 : Forces 13 101 8 [2,1,0,0,0,6,7,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step45242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45243⟩, step45244⟩, step45245⟩, True.intro⟩, True.intro⟩, step45246⟩, step45247⟩, True.intro⟩, step45248⟩, True.intro⟩
  decide +kernel

theorem step45249 : Forces 13 101 9 [2,1,0,0,0,6,0,7,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45250 : Forces 13 101 9 [2,1,8,0,0,6,0,7,0,5,0,4] [] Required := by
  refine priced 10000 [(339,p 0x64c5a8c98941528e62678c41862083102),(1017,p 0x64c5a8a94941120e61a58841842082102),(508,p 0x64c5a8a9294111ce61a2108),(339,p 0x16b58739c294a),(848,p 0xb5ac294a)] ?_
  decide +kernel

theorem step93317 : Forces 13 101 10 [2,1,0,8,0,6,0,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93318 : Forces 13 101 10 [2,1,9,8,0,6,0,7,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0b94731320a41051862883142),(104,p 0x3262d464c4a0b9473131ca40e51862883142),(48,p 0x3262d464c4a0b9473111ca40e51862883142),(19,p 0x3262d464c4a0b9073111ca40e51852882942),(200,p 0x3262d464c4a0b90731118a40c51852882942),(200,p 0x3262d464c4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0890730f18a40a51852882942),(57,p 0xc98b5192d282241cc3c52902946),(38,p 0xc98b51929282241cc3c52902946),(19,p 0xc98b51529282241cc3452902946),(915,p 0x64c5a85252447398314a)] ?_
  decide +kernel

theorem step93319 : Forces 13 101 10 [2,1,0,8,9,6,0,7,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step93320 : Forces 13 101 10 [2,1,0,8,0,6,9,7,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(625,p 0x19316a2e525025271e314824418820c2),(208,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step93321 : Forces 13 101 10 [2,1,0,8,0,6,0,7,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156253 : Forces 13 101 11 [2,1,0,8,0,6,0,7,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156254 : Forces 13 101 11 [2,1,10,8,0,6,0,7,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156255 : Forces 13 101 11 [2,1,0,8,10,6,0,7,0,5,9,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step238076 : Forces 13 101 12 [2,1,0,8,0,6,10,7,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238077 : Forces 13 101 12 [2,1,11,8,0,6,10,7,0,5,9,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step238078 : Forces 13 101 12 [2,1,0,8,11,6,10,7,0,5,9,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step238079 : Forces 13 101 12 [2,1,0,8,0,6,10,7,11,5,9,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step156256 : Forces 13 101 11 [2,1,0,8,0,6,10,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step238076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238077⟩, True.intro⟩, step238078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156257 : Forces 13 101 11 [2,1,0,8,0,6,0,7,10,5,9,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93322 : Forces 13 101 10 [2,1,0,8,0,6,0,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step156253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156254⟩, True.intro⟩, step156255⟩, True.intro⟩, step156256⟩, True.intro⟩, step156257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45251 : Forces 13 101 9 [2,1,0,8,0,6,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step93317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93318⟩, True.intro⟩, step93319⟩, True.intro⟩, step93320⟩, True.intro⟩, step93321⟩, True.intro⟩, step93322⟩, True.intro⟩
  decide +kernel

theorem step93323 : Forces 13 101 10 [2,1,0,0,8,6,0,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step93324 : Forces 13 101 10 [2,1,9,0,8,6,0,7,0,5,0,4] [] Required := by
  refine priced 10000 [(714,p 0x3262d464c4a0a92730839478c41862083102),(715,p 0x19316a2a4a504473982108),(714,p 0xb5ac39ce),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step93325 : Forces 13 101 10 [2,1,0,9,8,6,0,7,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step93326 : Forces 13 101 10 [2,1,0,0,8,6,9,7,0,5,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step93327 : Forces 13 101 10 [2,1,0,0,8,6,0,7,9,5,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step93328 : Forces 13 101 10 [2,1,0,0,8,6,0,7,0,5,9,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step45252 : Forces 13 101 9 [2,1,0,0,8,6,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step93323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93324⟩, step93325⟩, True.intro⟩, True.intro⟩, step93326⟩, True.intro⟩, step93327⟩, True.intro⟩, step93328⟩, True.intro⟩
  decide +kernel

theorem step93329 : Forces 13 101 10 [2,1,0,0,0,6,8,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step93330 : Forces 13 101 10 [2,1,9,0,0,6,8,7,0,5,0,4] [] Required := by
  refine priced 10001 [(89,p 0x3262d464c4a0624e2d262a89041882083902),(415,p 0x19316a2a525025271e58841842082102),(1069,p 0xc98b51529281e58841842082102),(415,p 0xc98b51529281e2108),(475,p 0x325ad425291a2108)] ?_
  decide +kernel

theorem step93331 : Forces 13 101 10 [2,1,0,9,0,6,8,7,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(625,p 0x19316a2e525025271e314824418820c2),(208,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step93332 : Forces 13 101 10 [2,1,0,0,9,6,8,7,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step93333 : Forces 13 101 10 [2,1,0,0,0,6,8,7,9,5,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step93334 : Forces 13 101 10 [2,1,0,0,0,6,8,7,0,5,9,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step45253 : Forces 13 101 9 [2,1,0,0,0,6,8,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step93329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93330⟩, step93331⟩, step93332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93333⟩, True.intro⟩, step93334⟩, True.intro⟩
  decide +kernel

theorem step45254 : Forces 13 101 9 [2,1,0,0,0,6,0,7,8,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93335 : Forces 13 101 10 [2,1,0,0,0,6,0,7,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93336 : Forces 13 101 10 [2,1,9,0,0,6,0,7,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step156258 : Forces 13 101 11 [2,1,0,9,0,6,0,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156259 : Forces 13 101 11 [2,1,10,9,0,6,0,7,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step238080 : Forces 13 101 12 [2,1,0,9,10,6,0,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238081 : Forces 13 101 12 [2,1,11,9,10,6,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step238082 : Forces 13 101 12 [2,1,0,9,10,6,11,7,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step238083 : Forces 13 101 12 [2,1,0,9,10,6,0,7,11,5,8,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step156260 : Forces 13 101 11 [2,1,0,9,10,6,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step238080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238082⟩, True.intro⟩, step238083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156261 : Forces 13 101 11 [2,1,0,9,0,6,10,7,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step156262 : Forces 13 101 11 [2,1,0,9,0,6,0,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93337 : Forces 13 101 10 [2,1,0,9,0,6,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step156258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156259⟩, True.intro⟩, step156260⟩, True.intro⟩, step156261⟩, True.intro⟩, step156262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156263 : Forces 13 101 11 [2,1,0,0,9,6,0,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156264 : Forces 13 101 11 [2,1,10,0,9,6,0,7,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step238084 : Forces 13 101 12 [2,1,0,10,9,6,0,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238085 : Forces 13 101 12 [2,1,11,10,9,6,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step238086 : Forces 13 101 12 [2,1,0,10,9,6,11,7,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step238087 : Forces 13 101 12 [2,1,0,10,9,6,0,7,11,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step156265 : Forces 13 101 11 [2,1,0,10,9,6,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step238084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238086⟩, True.intro⟩, step238087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156266 : Forces 13 101 11 [2,1,0,0,9,6,10,7,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step156267 : Forces 13 101 11 [2,1,0,0,9,6,0,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93338 : Forces 13 101 10 [2,1,0,0,9,6,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step156263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156264⟩, step156265⟩, True.intro⟩, True.intro⟩, step156266⟩, True.intro⟩, step156267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156268 : Forces 13 101 11 [2,1,0,0,0,6,9,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step156269 : Forces 13 101 11 [2,1,10,0,0,6,9,7,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step238088 : Forces 13 101 12 [2,1,0,10,0,6,9,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238089 : Forces 13 101 12 [2,1,11,10,0,6,9,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step238090 : Forces 13 101 12 [2,1,0,10,11,6,9,7,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step238091 : Forces 13 101 12 [2,1,0,10,0,6,9,7,11,5,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step156270 : Forces 13 101 11 [2,1,0,10,0,6,9,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step238088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238089⟩, True.intro⟩, step238090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156271 : Forces 13 101 11 [2,1,0,0,10,6,9,7,0,5,8,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step156272 : Forces 13 101 11 [2,1,0,0,0,6,9,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93339 : Forces 13 101 10 [2,1,0,0,0,6,9,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step156268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156269⟩, step156270⟩, step156271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93340 : Forces 13 101 10 [2,1,0,0,0,6,0,7,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45255 : Forces 13 101 9 [2,1,0,0,0,6,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step93335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93336⟩, step93337⟩, step93338⟩, True.intro⟩, step93339⟩, True.intro⟩, step93340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20005 : Forces 13 101 8 [2,1,0,0,0,6,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step45249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45250⟩, step45251⟩, step45252⟩, True.intro⟩, step45253⟩, True.intro⟩, step45254⟩, True.intro⟩, step45255⟩, True.intro⟩
  decide +kernel

theorem step20006 : Forces 13 101 8 [2,1,0,0,0,6,0,0,7,5,0,4] [] Required := by
  refine priced 10002 [(294,p 0xc98b50c5a4caa51cc44f34618830c2),(662,p 0xc98b50c5a4aa641cc3cd24418820c2),(294,p 0xc98b50c5a4aa241cc3cd24318818c2),(221,p 0xc98b50c5a4aa239cc3cd24318818c2),(147,p 0x64c5a889e39cc3491c318818c2)] ?_
  decide +kernel

end Pure13L101
