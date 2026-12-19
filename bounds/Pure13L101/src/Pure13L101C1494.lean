import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41088 : Forces 13 101 9 [1,5,0,4,0,0,7,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step41089 : Forces 13 101 9 [1,5,8,4,0,0,7,0,0,3,0,2] [] Required := by
  refine priced 10000 [(405,p 0x64c5a8caa520e4cf1ca40c51852882942),(121,p 0x64c5a8caa520e44f18a40a51852882942),(304,p 0xc98b51954941c89e3148),(40,p 0xc98b51954941c89a2948),(81,p 0xc98b5194c941c89a2948),(223,p 0xc98b5154c841c89a2948),(122,p 0xc98b5154c841c79a2948),(607,p 0xc98b5134c841c79a2948),(121,p 0xc98b5134c841c7962948)] ?_
  decide +kernel

theorem step85226 : Forces 13 101 10 [1,5,0,4,8,0,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step85227 : Forces 13 101 10 [1,5,9,4,8,0,7,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step146499 : Forces 13 101 11 [1,5,0,4,8,9,7,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step146500 : Forces 13 101 11 [1,5,10,4,8,9,7,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step146501 : Forces 13 101 11 [1,5,0,4,8,9,7,10,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step146502 : Forces 13 101 11 [1,5,0,4,8,9,7,0,10,3,0,2] [] Required := by
  refine priced 5001 [(682,p 0x64c5a862d254a41c420c2c418820c2),(227,p 0xc98b50842018c6)] ?_
  decide +kernel

theorem step146503 : Forces 13 101 11 [1,5,0,4,8,9,7,0,0,3,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step85228 : Forces 13 101 10 [1,5,0,4,8,9,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step146499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146501⟩, step146502⟩, True.intro⟩, step146503⟩, True.intro⟩
  decide +kernel

theorem step85229 : Forces 13 101 10 [1,5,0,4,8,0,7,9,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step85230 : Forces 13 101 10 [1,5,0,4,8,0,7,0,9,3,0,2] [] Required := by
  refine collision 3 5 8 10 12 ?_
  decide +kernel

theorem step85231 : Forces 13 101 10 [1,5,0,4,8,0,7,0,0,3,9,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step41090 : Forces 13 101 9 [1,5,0,4,8,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85227⟩, True.intro⟩, True.intro⟩, step85228⟩, True.intro⟩, step85229⟩, step85230⟩, True.intro⟩, step85231⟩, True.intro⟩
  decide +kernel

theorem step85232 : Forces 13 101 10 [1,5,0,4,0,8,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85233 : Forces 13 101 10 [1,5,9,4,0,8,7,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step146504 : Forces 13 101 11 [1,5,0,4,9,8,7,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step146505 : Forces 13 101 11 [1,5,10,4,9,8,7,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step146506 : Forces 13 101 11 [1,5,0,4,9,8,7,10,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step146507 : Forces 13 101 11 [1,5,0,4,9,8,7,0,10,3,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step146508 : Forces 13 101 11 [1,5,0,4,9,8,7,0,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step85234 : Forces 13 101 10 [1,5,0,4,9,8,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step146504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146506⟩, step146507⟩, True.intro⟩, step146508⟩, True.intro⟩
  decide +kernel

theorem step146509 : Forces 13 101 11 [1,5,0,4,0,8,7,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146510 : Forces 13 101 11 [1,5,10,4,0,8,7,9,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146511 : Forces 13 101 11 [1,5,0,4,10,8,7,9,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x3262d464a4a0524e34518828c2)] ?_
  decide +kernel

theorem step146512 : Forces 13 101 11 [1,5,0,4,0,8,7,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146513 : Forces 13 101 11 [1,5,0,4,0,8,7,9,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step85235 : Forces 13 101 10 [1,5,0,4,0,8,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146510⟩, True.intro⟩, step146511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146512⟩, True.intro⟩, step146513⟩, True.intro⟩
  decide +kernel

theorem step85236 : Forces 13 101 10 [1,5,0,4,0,8,7,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step146514 : Forces 13 101 11 [1,5,0,4,0,8,7,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step146515 : Forces 13 101 11 [1,5,10,4,0,8,7,0,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146516 : Forces 13 101 11 [1,5,0,4,10,8,7,0,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step387335 : Forces 13 101 14 [1,5,0,4,0,8,7,10,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387336 : Forces 13 101 14 [1,5,13,4,0,8,7,10,0,3,9,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step387337 : Forces 13 101 14 [1,5,0,4,13,8,7,10,0,3,9,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step387338 : Forces 13 101 14 [1,5,0,4,0,8,7,10,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step318293 : Forces 13 101 13 [1,5,0,4,0,8,7,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step387335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387336⟩, True.intro⟩, step387337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225014 : Forces 13 101 12 [1,5,0,4,0,8,7,10,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318293
  decide +kernel

theorem step146517 : Forces 13 101 11 [1,5,0,4,0,8,7,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225014
  decide +kernel

theorem step146518 : Forces 13 101 11 [1,5,0,4,0,8,7,0,10,3,9,2] [] Required := by
  refine priced 10002 [(1250,p 0x2a520e21061e314824418820c2),(417,p 0x1321071e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step85237 : Forces 13 101 10 [1,5,0,4,0,8,7,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step146514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146515⟩, True.intro⟩, step146516⟩, True.intro⟩, True.intro⟩, step146517⟩, step146518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41091 : Forces 13 101 9 [1,5,0,4,0,8,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85233⟩, True.intro⟩, step85234⟩, True.intro⟩, True.intro⟩, step85235⟩, step85236⟩, True.intro⟩, step85237⟩, True.intro⟩
  decide +kernel

theorem step85238 : Forces 13 101 10 [1,5,0,4,0,0,7,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step85239 : Forces 13 101 10 [1,5,9,4,0,0,7,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step85240 : Forces 13 101 10 [1,5,0,4,9,0,7,8,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step146519 : Forces 13 101 11 [1,5,0,4,0,9,7,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146520 : Forces 13 101 11 [1,5,10,4,0,9,7,8,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step146521 : Forces 13 101 11 [1,5,0,4,10,9,7,8,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x3262d464a4a0524e34518828c2)] ?_
  decide +kernel

theorem step146522 : Forces 13 101 11 [1,5,0,4,0,9,7,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146523 : Forces 13 101 11 [1,5,0,4,0,9,7,8,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step85241 : Forces 13 101 10 [1,5,0,4,0,9,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146520⟩, True.intro⟩, step146521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146522⟩, True.intro⟩, step146523⟩, True.intro⟩
  decide +kernel

theorem step85242 : Forces 13 101 10 [1,5,0,4,0,0,7,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step146524 : Forces 13 101 11 [1,5,0,4,0,0,7,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step146525 : Forces 13 101 11 [1,5,10,4,0,0,7,8,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146526 : Forces 13 101 11 [1,5,0,4,10,0,7,8,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step387339 : Forces 13 101 14 [1,5,0,4,0,10,7,8,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387340 : Forces 13 101 14 [1,5,13,4,0,10,7,8,0,3,9,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step387341 : Forces 13 101 14 [1,5,0,4,13,10,7,8,0,3,9,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step387342 : Forces 13 101 14 [1,5,0,4,0,10,7,8,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step318294 : Forces 13 101 13 [1,5,0,4,0,10,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step387339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387340⟩, True.intro⟩, step387341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225015 : Forces 13 101 12 [1,5,0,4,0,10,7,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318294
  decide +kernel

theorem step146527 : Forces 13 101 11 [1,5,0,4,0,10,7,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225015
  decide +kernel

theorem step146528 : Forces 13 101 11 [1,5,0,4,0,0,7,8,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step85243 : Forces 13 101 10 [1,5,0,4,0,0,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step146524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146525⟩, True.intro⟩, step146526⟩, step146527⟩, True.intro⟩, True.intro⟩, step146528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41092 : Forces 13 101 9 [1,5,0,4,0,0,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85239⟩, True.intro⟩, step85240⟩, step85241⟩, True.intro⟩, True.intro⟩, step85242⟩, True.intro⟩, step85243⟩, True.intro⟩
  decide +kernel

theorem step41093 : Forces 13 101 9 [1,5,0,4,0,0,7,0,8,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c89e394824418820c2),(834,p 0x64c5a862d254941c79e314824418820c2)] ?_
  decide +kernel

theorem step85244 : Forces 13 101 10 [1,5,0,4,0,0,7,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step85245 : Forces 13 101 10 [1,5,9,4,0,0,7,0,0,3,8,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step85246 : Forces 13 101 10 [1,5,0,4,9,0,7,0,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step318295 : Forces 13 101 13 [1,5,0,4,0,9,7,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step318296 : Forces 13 101 13 [1,5,12,4,0,9,7,0,0,3,8,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step318297 : Forces 13 101 13 [1,5,0,4,12,9,7,0,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step424051 : Forces 13 101 15 [1,5,0,4,0,9,7,12,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424052 : Forces 13 101 15 [1,5,14,4,0,9,7,12,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441169 : Forces 13 101 16 [1,5,0,4,14,9,7,12,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441170 : Forces 13 101 16 [1,5,15,4,14,9,7,12,0,3,8,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441171 : Forces 13 101 16 [1,5,0,4,14,9,7,12,15,3,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step424053 : Forces 13 101 15 [1,5,0,4,14,9,7,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step441169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441172 : Forces 13 101 16 [1,5,0,4,0,9,7,12,14,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441173 : Forces 13 101 16 [1,5,15,4,0,9,7,12,14,3,8,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step441174 : Forces 13 101 16 [1,5,0,4,15,9,7,12,14,3,8,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step424054 : Forces 13 101 15 [1,5,0,4,0,9,7,12,14,3,8,2] [] Required := by
  refine splitGap ?_ step441172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441173⟩, True.intro⟩, step441174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387343 : Forces 13 101 14 [1,5,0,4,0,9,7,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step424051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424052⟩, True.intro⟩, step424053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318298 : Forces 13 101 13 [1,5,0,4,0,9,7,12,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387343
  decide +kernel

theorem step318299 : Forces 13 101 13 [1,5,0,4,0,9,7,0,12,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step225016 : Forces 13 101 12 [1,5,0,4,0,9,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step318295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318296⟩, True.intro⟩, step318297⟩, True.intro⟩, True.intro⟩, step318298⟩, step318299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146529 : Forces 13 101 11 [1,5,0,4,0,9,7,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225016
  decide +kernel

theorem step85247 : Forces 13 101 10 [1,5,0,4,0,9,7,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146529
  decide +kernel

theorem step318300 : Forces 13 101 13 [1,5,0,4,0,0,7,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step318301 : Forces 13 101 13 [1,5,12,4,0,0,7,9,0,3,8,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step318302 : Forces 13 101 13 [1,5,0,4,12,0,7,9,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step424055 : Forces 13 101 15 [1,5,0,4,0,12,7,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424056 : Forces 13 101 15 [1,5,14,4,0,12,7,9,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step441175 : Forces 13 101 16 [1,5,0,4,14,12,7,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441176 : Forces 13 101 16 [1,5,15,4,14,12,7,9,0,3,8,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step441177 : Forces 13 101 16 [1,5,0,4,14,12,7,9,15,3,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step424057 : Forces 13 101 15 [1,5,0,4,14,12,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step441175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424058 : Forces 13 101 15 [1,5,0,4,0,12,7,9,14,3,8,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step387344 : Forces 13 101 14 [1,5,0,4,0,12,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step424055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424056⟩, True.intro⟩, step424057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318303 : Forces 13 101 13 [1,5,0,4,0,12,7,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387344
  decide +kernel

theorem step318304 : Forces 13 101 13 [1,5,0,4,0,0,7,9,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step225017 : Forces 13 101 12 [1,5,0,4,0,0,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step318300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318301⟩, True.intro⟩, step318302⟩, step318303⟩, True.intro⟩, True.intro⟩, step318304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146530 : Forces 13 101 11 [1,5,0,4,0,0,7,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225017
  decide +kernel

theorem step85248 : Forces 13 101 10 [1,5,0,4,0,0,7,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146530
  decide +kernel

theorem step85249 : Forces 13 101 10 [1,5,0,4,0,0,7,0,9,3,8,2] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step41094 : Forces 13 101 9 [1,5,0,4,0,0,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step85244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85245⟩, True.intro⟩, step85246⟩, step85247⟩, True.intro⟩, step85248⟩, step85249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18517 : Forces 13 101 8 [1,5,0,4,0,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41089⟩, True.intro⟩, step41090⟩, step41091⟩, True.intro⟩, step41092⟩, step41093⟩, True.intro⟩, step41094⟩, True.intro⟩
  decide +kernel

theorem step41095 : Forces 13 101 9 [1,5,0,4,0,0,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step41096 : Forces 13 101 9 [1,5,8,4,0,0,0,7,0,3,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94941344d18a40a51852882942),(257,p 0xc98b51529282689a2948),(769,p 0xc98b51529282289a2948),(513,p 0xc98b51325282279a2948),(256,p 0x1e318c)] ?_
  decide +kernel

theorem step41097 : Forces 13 101 9 [1,5,0,4,8,0,0,7,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step85250 : Forces 13 101 10 [1,5,0,4,0,8,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85251 : Forces 13 101 10 [1,5,9,4,0,8,0,7,0,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d454a4a0990730f18a40c51852882942),(750,p 0x64c5a8a94941320e61a2948),(416,p 0x64c5a8a94941120e61a2948),(334,p 0x64c5a8a9494111ce61a2948),(250,p 0x64c5a899294111ce61a2948),(333,p 0x19316a264a501ce71a2948)] ?_
  decide +kernel

theorem step85252 : Forces 13 101 10 [1,5,0,4,9,8,0,7,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step146531 : Forces 13 101 11 [1,5,0,4,0,8,9,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146532 : Forces 13 101 11 [1,5,10,4,0,8,9,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146533 : Forces 13 101 11 [1,5,0,4,10,8,9,7,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x3262d464a4a0524e34518828c2)] ?_
  decide +kernel

theorem step146534 : Forces 13 101 11 [1,5,0,4,0,8,9,7,10,3,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step225018 : Forces 13 101 12 [1,5,0,4,0,8,9,7,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step225019 : Forces 13 101 12 [1,5,11,4,0,8,9,7,0,3,10,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step225020 : Forces 13 101 12 [1,5,0,4,11,8,9,7,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step225021 : Forces 13 101 12 [1,5,0,4,0,8,9,7,11,3,10,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step146535 : Forces 13 101 11 [1,5,0,4,0,8,9,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step225018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225019⟩, True.intro⟩, step225020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85253 : Forces 13 101 10 [1,5,0,4,0,8,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146532⟩, True.intro⟩, step146533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146534⟩, True.intro⟩, step146535⟩, True.intro⟩
  decide +kernel

theorem step85254 : Forces 13 101 10 [1,5,0,4,0,8,0,7,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step146536 : Forces 13 101 11 [1,5,0,4,0,8,0,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step146537 : Forces 13 101 11 [1,5,10,4,0,8,0,7,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146538 : Forces 13 101 11 [1,5,0,4,10,8,0,7,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step387345 : Forces 13 101 14 [1,5,0,4,0,8,10,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387346 : Forces 13 101 14 [1,5,13,4,0,8,10,7,0,3,9,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step387347 : Forces 13 101 14 [1,5,0,4,13,8,10,7,0,3,9,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step387348 : Forces 13 101 14 [1,5,0,4,0,8,10,7,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step318305 : Forces 13 101 13 [1,5,0,4,0,8,10,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step387345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387346⟩, True.intro⟩, step387347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225022 : Forces 13 101 12 [1,5,0,4,0,8,10,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318305
  decide +kernel

theorem step146539 : Forces 13 101 11 [1,5,0,4,0,8,10,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225022
  decide +kernel

theorem step146540 : Forces 13 101 11 [1,5,0,4,0,8,0,7,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85255 : Forces 13 101 10 [1,5,0,4,0,8,0,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step146536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146537⟩, True.intro⟩, step146538⟩, True.intro⟩, step146539⟩, True.intro⟩, step146540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41098 : Forces 13 101 9 [1,5,0,4,0,8,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step85250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85251⟩, True.intro⟩, step85252⟩, True.intro⟩, step85253⟩, True.intro⟩, step85254⟩, True.intro⟩, step85255⟩, True.intro⟩
  decide +kernel

theorem step85256 : Forces 13 101 10 [1,5,0,4,0,0,8,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step85257 : Forces 13 101 10 [1,5,9,4,0,0,8,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step85258 : Forces 13 101 10 [1,5,0,4,9,0,8,7,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step146541 : Forces 13 101 11 [1,5,0,4,0,9,8,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146542 : Forces 13 101 11 [1,5,10,4,0,9,8,7,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step146543 : Forces 13 101 11 [1,5,0,4,10,9,8,7,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x3262d464a4a0524e34518828c2)] ?_
  decide +kernel

theorem step146544 : Forces 13 101 11 [1,5,0,4,0,9,8,7,10,3,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step146545 : Forces 13 101 11 [1,5,0,4,0,9,8,7,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step85259 : Forces 13 101 10 [1,5,0,4,0,9,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146542⟩, True.intro⟩, step146543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146544⟩, True.intro⟩, step146545⟩, True.intro⟩
  decide +kernel

theorem step85260 : Forces 13 101 10 [1,5,0,4,0,0,8,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step146546 : Forces 13 101 11 [1,5,0,4,0,0,8,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step146547 : Forces 13 101 11 [1,5,10,4,0,0,8,7,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146548 : Forces 13 101 11 [1,5,0,4,10,0,8,7,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step387349 : Forces 13 101 14 [1,5,0,4,0,10,8,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387350 : Forces 13 101 14 [1,5,13,4,0,10,8,7,0,3,9,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step448202 : Forces 13 101 17 [1,5,0,4,13,10,8,7,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448203 : Forces 13 101 17 [1,5,16,4,13,10,8,7,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step448204 : Forces 13 101 17 [1,5,0,4,13,10,8,7,16,3,9,2] [] Required := by
  refine collision 3 7 7 11 35 ?_
  decide +kernel

theorem step441178 : Forces 13 101 16 [1,5,0,4,13,10,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step448202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424059 : Forces 13 101 15 [1,5,0,4,13,10,8,7,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step441178
  decide +kernel

theorem step387351 : Forces 13 101 14 [1,5,0,4,13,10,8,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424059
  decide +kernel

theorem step387352 : Forces 13 101 14 [1,5,0,4,0,10,8,7,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step318306 : Forces 13 101 13 [1,5,0,4,0,10,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step387349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387350⟩, True.intro⟩, step387351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225023 : Forces 13 101 12 [1,5,0,4,0,10,8,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318306
  decide +kernel

theorem step146549 : Forces 13 101 11 [1,5,0,4,0,10,8,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225023
  decide +kernel

theorem step146550 : Forces 13 101 11 [1,5,0,4,0,0,8,7,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step85261 : Forces 13 101 10 [1,5,0,4,0,0,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step146546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146547⟩, True.intro⟩, step146548⟩, step146549⟩, True.intro⟩, True.intro⟩, step146550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41099 : Forces 13 101 9 [1,5,0,4,0,0,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step85256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85257⟩, True.intro⟩, step85258⟩, step85259⟩, True.intro⟩, True.intro⟩, step85260⟩, True.intro⟩, step85261⟩, True.intro⟩
  decide +kernel

theorem step41100 : Forces 13 101 9 [1,5,0,4,0,0,0,7,8,3,0,2] [] Required := by
  refine priced 10000 [(111,p 0x64c5a862d2316832aa641482c518828c2),(556,p 0x64c5a862d23168269a239482c518828c2),(222,p 0x64c5a862d231682689e314824418820c2),(222,p 0x3262d431692689e314824418820c2),(222,p 0x3262d431692279a314824418820c2)] ?_
  decide +kernel

theorem step85262 : Forces 13 101 10 [1,5,0,4,0,0,0,7,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step85263 : Forces 13 101 10 [1,5,9,4,0,0,0,7,0,3,8,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step85264 : Forces 13 101 10 [1,5,0,4,9,0,0,7,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step318307 : Forces 13 101 13 [1,5,0,4,0,9,0,7,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318308 : Forces 13 101 13 [1,5,12,4,0,9,0,7,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step424060 : Forces 13 101 15 [1,5,0,4,12,9,0,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424061 : Forces 13 101 15 [1,5,14,4,12,9,0,7,0,3,8,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839839ca)] ?_
  decide +kernel

theorem step424062 : Forces 13 101 15 [1,5,0,4,12,9,14,7,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step424063 : Forces 13 101 15 [1,5,0,4,12,9,0,7,14,3,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step387353 : Forces 13 101 14 [1,5,0,4,12,9,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step424060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424062⟩, True.intro⟩, step424063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318309 : Forces 13 101 13 [1,5,0,4,12,9,0,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387353
  decide +kernel

theorem step424064 : Forces 13 101 15 [1,5,0,4,0,9,12,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424065 : Forces 13 101 15 [1,5,14,4,0,9,12,7,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441179 : Forces 13 101 16 [1,5,0,4,14,9,12,7,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441180 : Forces 13 101 16 [1,5,15,4,14,9,12,7,0,3,8,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441181 : Forces 13 101 16 [1,5,0,4,14,9,12,7,15,3,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step424066 : Forces 13 101 15 [1,5,0,4,14,9,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step441179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424067 : Forces 13 101 15 [1,5,0,4,0,9,12,7,14,3,8,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step387354 : Forces 13 101 14 [1,5,0,4,0,9,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step424064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424065⟩, True.intro⟩, step424066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318310 : Forces 13 101 13 [1,5,0,4,0,9,12,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387354
  decide +kernel

theorem step318311 : Forces 13 101 13 [1,5,0,4,0,9,0,7,12,3,8,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step225024 : Forces 13 101 12 [1,5,0,4,0,9,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step318307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318308⟩, True.intro⟩, step318309⟩, True.intro⟩, step318310⟩, True.intro⟩, step318311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146551 : Forces 13 101 11 [1,5,0,4,0,9,0,7,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225024
  decide +kernel

theorem step85265 : Forces 13 101 10 [1,5,0,4,0,9,0,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146551
  decide +kernel

theorem step318312 : Forces 13 101 13 [1,5,0,4,0,0,9,7,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step318313 : Forces 13 101 13 [1,5,12,4,0,0,9,7,0,3,8,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step318314 : Forces 13 101 13 [1,5,0,4,12,0,9,7,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step424068 : Forces 13 101 15 [1,5,0,4,0,12,9,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424069 : Forces 13 101 15 [1,5,14,4,0,12,9,7,0,3,8,2] [] Required := by
  refine priced 3 [(1,p 0x152528162948)] ?_
  decide +kernel

theorem step441182 : Forces 13 101 16 [1,5,0,4,14,12,9,7,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441183 : Forces 13 101 16 [1,5,15,4,14,12,9,7,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step441184 : Forces 13 101 16 [1,5,0,4,14,12,9,7,15,3,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step424070 : Forces 13 101 15 [1,5,0,4,14,12,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step441182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424071 : Forces 13 101 15 [1,5,0,4,0,12,9,7,14,3,8,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step387355 : Forces 13 101 14 [1,5,0,4,0,12,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step424068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424069⟩, True.intro⟩, step424070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318315 : Forces 13 101 13 [1,5,0,4,0,12,9,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387355
  decide +kernel

theorem step318316 : Forces 13 101 13 [1,5,0,4,0,0,9,7,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step225025 : Forces 13 101 12 [1,5,0,4,0,0,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step318312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318313⟩, True.intro⟩, step318314⟩, step318315⟩, True.intro⟩, True.intro⟩, step318316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146552 : Forces 13 101 11 [1,5,0,4,0,0,9,7,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225025
  decide +kernel

theorem step85266 : Forces 13 101 10 [1,5,0,4,0,0,9,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146552
  decide +kernel

theorem step85267 : Forces 13 101 10 [1,5,0,4,0,0,0,7,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step41101 : Forces 13 101 9 [1,5,0,4,0,0,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step85262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85263⟩, True.intro⟩, step85264⟩, step85265⟩, step85266⟩, True.intro⟩, step85267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18518 : Forces 13 101 8 [1,5,0,4,0,0,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41096⟩, True.intro⟩, step41097⟩, step41098⟩, step41099⟩, True.intro⟩, step41100⟩, True.intro⟩, step41101⟩, True.intro⟩
  decide +kernel

theorem step18519 : Forces 13 101 8 [1,5,0,4,0,0,0,0,7,3,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a4baa89e39482c418820c2),(1,p 0xc98b50c5a4aa279e314824418820c2),(1,p 0x1a294a)] ?_
  decide +kernel

end Pure13L101
