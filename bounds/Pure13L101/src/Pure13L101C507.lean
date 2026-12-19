import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13377 : Forces 13 101 8 [1,5,0,4,0,0,0,0,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step13378 : Forces 13 101 8 [1,5,7,4,0,0,0,0,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0xc98b51965755320a41051862883142),(104,p 0xc98b5196575531ca40e51862883142),(48,p 0xc98b5196575511ca40e51862883142),(19,p 0xc98b5196574511ca40e51852882942),(200,p 0xc98b51965745118a40c51852882942),(200,p 0xc98b51965545118a40c51852882942),(19,p 0xc98b5195d545118a40c51852882942),(19,p 0xc98b5195d144f18a40a51852882942),(57,p 0x3262d46574513c52902946),(38,p 0x3262d46554513c52902946),(19,p 0x3262d45554513452902946),(915,p 0x64c5a8aa289e314a)] ?_
  decide +kernel

theorem step13379 : Forces 13 101 8 [1,5,0,4,7,0,0,0,0,2,0,3] [] Required := by
  refine priced 10000 [(316,p 0xc98b519655448314418834518828c2),(633,p 0xc98b5195d544831439882c518828c2),(127,p 0xc98b5195513c731439882c518828c2),(190,p 0xc98b51544f3c63143188),(126,p 0x19316a2279a318a)] ?_
  decide +kernel

theorem step29176 : Forces 13 101 9 [1,5,0,4,0,7,0,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step29177 : Forces 13 101 9 [1,5,8,4,0,7,0,0,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step29178 : Forces 13 101 9 [1,5,0,4,8,7,0,0,0,2,0,3] [] Required := by
  refine priced 10003 [(283,p 0x64c5a8cb2a94730839441c834618830c2),(472,p 0x64c5a8cb2a90730839441c834618830c2),(943,p 0x3262d45513c739818c6),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step62087 : Forces 13 101 10 [1,5,0,4,0,7,8,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step62088 : Forces 13 101 10 [1,5,9,4,0,7,8,0,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step62089 : Forces 13 101 10 [1,5,0,4,9,7,8,0,0,2,0,3] [] Required := by
  refine priced 10000 [(294,p 0x3262d46592907148308414420834618830c2),(882,p 0x19316a32a908388418420a2c418820c2),(295,p 0xc98b51544841c18c6),(294,p 0x19316a2a4210)] ?_
  decide +kernel

theorem step114886 : Forces 13 101 11 [1,5,0,4,0,7,8,9,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114887 : Forces 13 101 11 [1,5,10,4,0,7,8,9,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step114888 : Forces 13 101 11 [1,5,0,4,10,7,8,9,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step114889 : Forces 13 101 11 [1,5,0,4,0,7,8,9,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114890 : Forces 13 101 11 [1,5,0,4,0,7,8,9,0,2,10,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step62090 : Forces 13 101 10 [1,5,0,4,0,7,8,9,0,2,0,3] [] Required := by
  refine splitGap ?_ step114886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114887⟩, True.intro⟩, step114888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114889⟩, True.intro⟩, step114890⟩, True.intro⟩
  decide +kernel

theorem step62091 : Forces 13 101 10 [1,5,0,4,0,7,8,0,9,2,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step114891 : Forces 13 101 11 [1,5,0,4,0,7,8,0,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step114892 : Forces 13 101 11 [1,5,10,4,0,7,8,0,0,2,9,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step114893 : Forces 13 101 11 [1,5,0,4,10,7,8,0,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step359106 : Forces 13 101 14 [1,5,0,4,0,7,8,10,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359107 : Forces 13 101 14 [1,5,13,4,0,7,8,10,0,2,9,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step445286 : Forces 13 101 17 [1,5,0,4,13,7,8,10,0,2,9,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445287 : Forces 13 101 17 [1,5,16,4,13,7,8,10,0,2,9,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step445288 : Forces 13 101 17 [1,5,0,4,13,7,8,10,16,2,9,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step434350 : Forces 13 101 16 [1,5,0,4,13,7,8,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step445286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409140 : Forces 13 101 15 [1,5,0,4,13,7,8,10,0,2,9,3] [] Required := by
  refine advance 5 7 ?_ step434350
  decide +kernel

theorem step359108 : Forces 13 101 14 [1,5,0,4,13,7,8,10,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409140
  decide +kernel

theorem step359109 : Forces 13 101 14 [1,5,0,4,0,7,8,10,13,2,9,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step270569 : Forces 13 101 13 [1,5,0,4,0,7,8,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step359106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359107⟩, True.intro⟩, step359108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182829 : Forces 13 101 12 [1,5,0,4,0,7,8,10,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270569
  decide +kernel

theorem step114894 : Forces 13 101 11 [1,5,0,4,0,7,8,10,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182829
  decide +kernel

theorem step114895 : Forces 13 101 11 [1,5,0,4,0,7,8,0,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62092 : Forces 13 101 10 [1,5,0,4,0,7,8,0,0,2,9,3] [] Required := by
  refine splitGap ?_ step114891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114892⟩, True.intro⟩, step114893⟩, True.intro⟩, True.intro⟩, step114894⟩, step114895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29179 : Forces 13 101 9 [1,5,0,4,0,7,8,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step62087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62088⟩, True.intro⟩, step62089⟩, True.intro⟩, True.intro⟩, step62090⟩, step62091⟩, True.intro⟩, step62092⟩, True.intro⟩
  decide +kernel

theorem step62093 : Forces 13 101 10 [1,5,0,4,0,7,0,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62094 : Forces 13 101 10 [1,5,9,4,0,7,0,8,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0b94731320a41051862883142),(104,p 0x3262d464c4a0b9473131ca40e51862883142),(48,p 0x3262d464c4a0b9473111ca40e51862883142),(19,p 0x3262d464c4a0b9073111ca40e51852882942),(200,p 0x3262d464c4a0b90731118a40c51852882942),(200,p 0x3262d464c4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0890730f18a40a51852882942),(57,p 0xc98b5192d282241cc3c52902946),(38,p 0xc98b51929282241cc3c52902946),(19,p 0xc98b51529282241cc3452902946),(915,p 0x64c5a85252447398314a)] ?_
  decide +kernel

theorem step62095 : Forces 13 101 10 [1,5,0,4,9,7,0,8,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step114896 : Forces 13 101 11 [1,5,0,4,0,7,9,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114897 : Forces 13 101 11 [1,5,10,4,0,7,9,8,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step114898 : Forces 13 101 11 [1,5,0,4,10,7,9,8,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step114899 : Forces 13 101 11 [1,5,0,4,0,7,9,8,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step182830 : Forces 13 101 12 [1,5,0,4,0,7,9,8,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step182831 : Forces 13 101 12 [1,5,11,4,0,7,9,8,0,2,10,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step182832 : Forces 13 101 12 [1,5,0,4,11,7,9,8,0,2,10,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step182833 : Forces 13 101 12 [1,5,0,4,0,7,9,8,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114900 : Forces 13 101 11 [1,5,0,4,0,7,9,8,0,2,10,3] [] Required := by
  refine splitGap ?_ step182830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182831⟩, True.intro⟩, step182832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62096 : Forces 13 101 10 [1,5,0,4,0,7,9,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step114896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114897⟩, True.intro⟩, step114898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114899⟩, True.intro⟩, step114900⟩, True.intro⟩
  decide +kernel

theorem step62097 : Forces 13 101 10 [1,5,0,4,0,7,0,8,9,2,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step114901 : Forces 13 101 11 [1,5,0,4,0,7,0,8,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114902 : Forces 13 101 11 [1,5,10,4,0,7,0,8,0,2,9,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step114903 : Forces 13 101 11 [1,5,0,4,10,7,0,8,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step359110 : Forces 13 101 14 [1,5,0,4,0,7,10,8,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359111 : Forces 13 101 14 [1,5,13,4,0,7,10,8,0,2,9,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step359112 : Forces 13 101 14 [1,5,0,4,13,7,10,8,0,2,9,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step359113 : Forces 13 101 14 [1,5,0,4,0,7,10,8,13,2,9,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step270570 : Forces 13 101 13 [1,5,0,4,0,7,10,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step359110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359111⟩, True.intro⟩, step359112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182834 : Forces 13 101 12 [1,5,0,4,0,7,10,8,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270570
  decide +kernel

theorem step114904 : Forces 13 101 11 [1,5,0,4,0,7,10,8,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182834
  decide +kernel

theorem step114905 : Forces 13 101 11 [1,5,0,4,0,7,0,8,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62098 : Forces 13 101 10 [1,5,0,4,0,7,0,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step114901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114902⟩, True.intro⟩, step114903⟩, True.intro⟩, step114904⟩, True.intro⟩, step114905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29180 : Forces 13 101 9 [1,5,0,4,0,7,0,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step62093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62094⟩, True.intro⟩, step62095⟩, True.intro⟩, step62096⟩, True.intro⟩, step62097⟩, True.intro⟩, step62098⟩, True.intro⟩
  decide +kernel

theorem step29181 : Forces 13 101 9 [1,5,0,4,0,7,0,0,8,2,0,3] [] Required := by
  refine priced 10002 [(253,p 0x64c5a862d265528e622394834618830c2),(443,p 0x64c5a862d25d524e61e394824418820c2),(718,p 0x64c5a862d25511ce61e314824418820c2),(105,p 0x3262d444f1ce61a2948),(148,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step29182 : Forces 13 101 9 [1,5,0,4,0,7,0,0,0,2,8,3] [] Required := by
  refine priced 10002 [(833,p 0x1955120e61e394824418820c2),(834,p 0x1955120e61a314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step13380 : Forces 13 101 8 [1,5,0,4,0,7,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29177⟩, True.intro⟩, step29178⟩, True.intro⟩, step29179⟩, step29180⟩, step29181⟩, True.intro⟩, step29182⟩, True.intro⟩
  decide +kernel

theorem step29183 : Forces 13 101 9 [1,5,0,4,0,0,7,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step29184 : Forces 13 101 9 [1,5,8,4,0,0,7,0,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step29185 : Forces 13 101 9 [1,5,0,4,8,0,7,0,0,2,0,3] [] Required := by
  refine priced 10002 [(874,p 0x64c5a8cae520e44831439882c518828c2),(194,p 0x64c5a8caa4a0e44831439882c518828c2),(97,p 0x64c5a8aa2420e3c631418c6),(291,p 0x19316a2a42103c631418c6),(292,p 0xc98b508420318c)] ?_
  decide +kernel

theorem step62099 : Forces 13 101 10 [1,5,0,4,0,8,7,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step62100 : Forces 13 101 10 [1,5,9,4,0,8,7,0,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step62101 : Forces 13 101 10 [1,5,0,4,9,8,7,0,0,2,0,3] [] Required := by
  refine priced 10000 [(294,p 0x3262d46592907148308414420834618830c2),(882,p 0x19316a32a908388418420a2c418820c2),(295,p 0xc98b51544841c18c6),(294,p 0x19316a2a4210)] ?_
  decide +kernel

theorem step114906 : Forces 13 101 11 [1,5,0,4,0,8,7,9,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114907 : Forces 13 101 11 [1,5,10,4,0,8,7,9,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step114908 : Forces 13 101 11 [1,5,0,4,10,8,7,9,0,2,0,3] [] Required := by
  refine priced 28 [(1,p 0xc98b519312818938a498524a3c718838c2),(1,p 0x64c5a8c98940a49c524c3c618830c2)] ?_
  decide +kernel

theorem step114909 : Forces 13 101 11 [1,5,0,4,0,8,7,9,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114910 : Forces 13 101 11 [1,5,0,4,0,8,7,9,0,2,10,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step62102 : Forces 13 101 10 [1,5,0,4,0,8,7,9,0,2,0,3] [] Required := by
  refine splitGap ?_ step114906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114907⟩, True.intro⟩, step114908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114909⟩, True.intro⟩, step114910⟩, True.intro⟩
  decide +kernel

theorem step62103 : Forces 13 101 10 [1,5,0,4,0,8,7,0,9,2,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step114911 : Forces 13 101 11 [1,5,0,4,0,8,7,0,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step114912 : Forces 13 101 11 [1,5,10,4,0,8,7,0,0,2,9,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step114913 : Forces 13 101 11 [1,5,0,4,10,8,7,0,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step359114 : Forces 13 101 14 [1,5,0,4,0,8,7,10,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359115 : Forces 13 101 14 [1,5,13,4,0,8,7,10,0,2,9,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step359116 : Forces 13 101 14 [1,5,0,4,13,8,7,10,0,2,9,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step359117 : Forces 13 101 14 [1,5,0,4,0,8,7,10,13,2,9,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step270571 : Forces 13 101 13 [1,5,0,4,0,8,7,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step359114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359115⟩, True.intro⟩, step359116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182835 : Forces 13 101 12 [1,5,0,4,0,8,7,10,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270571
  decide +kernel

theorem step114914 : Forces 13 101 11 [1,5,0,4,0,8,7,10,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182835
  decide +kernel

theorem step114915 : Forces 13 101 11 [1,5,0,4,0,8,7,0,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62104 : Forces 13 101 10 [1,5,0,4,0,8,7,0,0,2,9,3] [] Required := by
  refine splitGap ?_ step114911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114912⟩, True.intro⟩, step114913⟩, True.intro⟩, True.intro⟩, step114914⟩, step114915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29186 : Forces 13 101 9 [1,5,0,4,0,8,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step62099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62100⟩, True.intro⟩, step62101⟩, True.intro⟩, True.intro⟩, step62102⟩, step62103⟩, True.intro⟩, step62104⟩, True.intro⟩
  decide +kernel

theorem step62105 : Forces 13 101 10 [1,5,0,4,0,0,7,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step62106 : Forces 13 101 10 [1,5,9,4,0,0,7,8,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step62107 : Forces 13 101 10 [1,5,0,4,9,0,7,8,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step114916 : Forces 13 101 11 [1,5,0,4,0,9,7,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114917 : Forces 13 101 11 [1,5,10,4,0,9,7,8,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step114918 : Forces 13 101 11 [1,5,0,4,10,9,7,8,0,2,0,3] [] Required := by
  refine priced 28 [(1,p 0xc98b519312818938a498524a3c718838c2),(1,p 0x64c5a8c98940a49c524c3c618830c2)] ?_
  decide +kernel

theorem step114919 : Forces 13 101 11 [1,5,0,4,0,9,7,8,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114920 : Forces 13 101 11 [1,5,0,4,0,9,7,8,0,2,10,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step62108 : Forces 13 101 10 [1,5,0,4,0,9,7,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step114916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114917⟩, True.intro⟩, step114918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114919⟩, True.intro⟩, step114920⟩, True.intro⟩
  decide +kernel

theorem step62109 : Forces 13 101 10 [1,5,0,4,0,0,7,8,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step114921 : Forces 13 101 11 [1,5,0,4,0,0,7,8,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step114922 : Forces 13 101 11 [1,5,10,4,0,0,7,8,0,2,9,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step114923 : Forces 13 101 11 [1,5,0,4,10,0,7,8,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step359118 : Forces 13 101 14 [1,5,0,4,0,10,7,8,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359119 : Forces 13 101 14 [1,5,13,4,0,10,7,8,0,2,9,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step359120 : Forces 13 101 14 [1,5,0,4,13,10,7,8,0,2,9,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step359121 : Forces 13 101 14 [1,5,0,4,0,10,7,8,13,2,9,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step270572 : Forces 13 101 13 [1,5,0,4,0,10,7,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step359118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359119⟩, True.intro⟩, step359120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182836 : Forces 13 101 12 [1,5,0,4,0,10,7,8,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270572
  decide +kernel

theorem step114924 : Forces 13 101 11 [1,5,0,4,0,10,7,8,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182836
  decide +kernel

theorem step114925 : Forces 13 101 11 [1,5,0,4,0,0,7,8,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62110 : Forces 13 101 10 [1,5,0,4,0,0,7,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step114921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114922⟩, True.intro⟩, step114923⟩, step114924⟩, True.intro⟩, True.intro⟩, step114925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29187 : Forces 13 101 9 [1,5,0,4,0,0,7,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step62105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62106⟩, True.intro⟩, step62107⟩, step62108⟩, True.intro⟩, True.intro⟩, step62109⟩, True.intro⟩, step62110⟩, True.intro⟩
  decide +kernel

theorem step29188 : Forces 13 101 9 [1,5,0,4,0,0,7,0,8,2,0,3] [] Required := by
  refine priced 10000 [(244,p 0x64c5a862d264a41c89e39482c418820c2),(976,p 0x64c5a862d254a41c89e39482c418820c2),(243,p 0x64c5a862d254841c79e314824418820c2),(244,p 0x192d6a1a294a)] ?_
  decide +kernel

theorem step62111 : Forces 13 101 10 [1,5,0,4,0,0,7,0,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step62112 : Forces 13 101 10 [1,5,9,4,0,0,7,0,0,2,8,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step62113 : Forces 13 101 10 [1,5,0,4,9,0,7,0,0,2,8,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step270573 : Forces 13 101 13 [1,5,0,4,0,9,7,0,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step270574 : Forces 13 101 13 [1,5,12,4,0,9,7,0,0,2,8,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step270575 : Forces 13 101 13 [1,5,0,4,12,9,7,0,0,2,8,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step409141 : Forces 13 101 15 [1,5,0,4,0,9,7,12,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409142 : Forces 13 101 15 [1,5,14,4,0,9,7,12,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step434351 : Forces 13 101 16 [1,5,0,4,14,9,7,12,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434352 : Forces 13 101 16 [1,5,15,4,14,9,7,12,0,2,8,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step434353 : Forces 13 101 16 [1,5,0,4,14,9,7,12,15,2,8,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step409143 : Forces 13 101 15 [1,5,0,4,14,9,7,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step434351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409144 : Forces 13 101 15 [1,5,0,4,0,9,7,12,14,2,8,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step359122 : Forces 13 101 14 [1,5,0,4,0,9,7,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step409141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409142⟩, True.intro⟩, step409143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270576 : Forces 13 101 13 [1,5,0,4,0,9,7,12,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359122
  decide +kernel

theorem step270577 : Forces 13 101 13 [1,5,0,4,0,9,7,0,12,2,8,3] [] Required := by
  refine priced 10002 [(333,p 0x2e520e21061e394824418820c2),(1334,p 0x264a0e21061e314824418820c2),(666,p 0x2108162948)] ?_
  decide +kernel

theorem step182837 : Forces 13 101 12 [1,5,0,4,0,9,7,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step270573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270574⟩, True.intro⟩, step270575⟩, True.intro⟩, True.intro⟩, step270576⟩, step270577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114926 : Forces 13 101 11 [1,5,0,4,0,9,7,0,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182837
  decide +kernel

theorem step62114 : Forces 13 101 10 [1,5,0,4,0,9,7,0,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114926
  decide +kernel

theorem step270578 : Forces 13 101 13 [1,5,0,4,0,0,7,9,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step270579 : Forces 13 101 13 [1,5,12,4,0,0,7,9,0,2,8,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step270580 : Forces 13 101 13 [1,5,0,4,12,0,7,9,0,2,8,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step409145 : Forces 13 101 15 [1,5,0,4,0,12,7,9,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409146 : Forces 13 101 15 [1,5,14,4,0,12,7,9,0,2,8,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step434354 : Forces 13 101 16 [1,5,0,4,14,12,7,9,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434355 : Forces 13 101 16 [1,5,15,4,14,12,7,9,0,2,8,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step434356 : Forces 13 101 16 [1,5,0,4,14,12,7,9,15,2,8,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step409147 : Forces 13 101 15 [1,5,0,4,14,12,7,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step434354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409148 : Forces 13 101 15 [1,5,0,4,0,12,7,9,14,2,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step359123 : Forces 13 101 14 [1,5,0,4,0,12,7,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step409145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409146⟩, True.intro⟩, step409147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270581 : Forces 13 101 13 [1,5,0,4,0,12,7,9,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359123
  decide +kernel

theorem step270582 : Forces 13 101 13 [1,5,0,4,0,0,7,9,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step182838 : Forces 13 101 12 [1,5,0,4,0,0,7,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step270578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270579⟩, True.intro⟩, step270580⟩, step270581⟩, True.intro⟩, True.intro⟩, step270582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114927 : Forces 13 101 11 [1,5,0,4,0,0,7,9,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182838
  decide +kernel

theorem step62115 : Forces 13 101 10 [1,5,0,4,0,0,7,9,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114927
  decide +kernel

theorem step62116 : Forces 13 101 10 [1,5,0,4,0,0,7,0,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29189 : Forces 13 101 9 [1,5,0,4,0,0,7,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step62111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62112⟩, True.intro⟩, step62113⟩, step62114⟩, True.intro⟩, step62115⟩, step62116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13381 : Forces 13 101 8 [1,5,0,4,0,0,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29184⟩, True.intro⟩, step29185⟩, step29186⟩, True.intro⟩, step29187⟩, step29188⟩, True.intro⟩, step29189⟩, True.intro⟩
  decide +kernel

theorem step29190 : Forces 13 101 9 [1,5,0,4,0,0,0,7,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step29191 : Forces 13 101 9 [1,5,8,4,0,0,0,7,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step29192 : Forces 13 101 9 [1,5,0,4,8,0,0,7,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step62117 : Forces 13 101 10 [1,5,0,4,0,8,0,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62118 : Forces 13 101 10 [1,5,9,4,0,8,0,7,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0b94731320a41051862883142),(104,p 0x3262d464c4a0b9473131ca40e51862883142),(48,p 0x3262d464c4a0b9473111ca40e51862883142),(19,p 0x3262d464c4a0b9073111ca40e51852882942),(200,p 0x3262d464c4a0b90731118a40c51852882942),(200,p 0x3262d464c4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0890730f18a40a51852882942),(57,p 0xc98b5192d282241cc3c52902946),(38,p 0xc98b51929282241cc3c52902946),(19,p 0xc98b51529282241cc3452902946),(915,p 0x64c5a85252447398314a)] ?_
  decide +kernel

theorem step62119 : Forces 13 101 10 [1,5,0,4,9,8,0,7,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step114928 : Forces 13 101 11 [1,5,0,4,0,8,9,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114929 : Forces 13 101 11 [1,5,10,4,0,8,9,7,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step114930 : Forces 13 101 11 [1,5,0,4,10,8,9,7,0,2,0,3] [] Required := by
  refine priced 28 [(1,p 0xc98b519312818938a498524a3c718838c2),(1,p 0x64c5a8c98940a49c524c3c618830c2)] ?_
  decide +kernel

theorem step114931 : Forces 13 101 11 [1,5,0,4,0,8,9,7,10,2,0,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step182839 : Forces 13 101 12 [1,5,0,4,0,8,9,7,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step182840 : Forces 13 101 12 [1,5,11,4,0,8,9,7,0,2,10,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step182841 : Forces 13 101 12 [1,5,0,4,11,8,9,7,0,2,10,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step182842 : Forces 13 101 12 [1,5,0,4,0,8,9,7,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114932 : Forces 13 101 11 [1,5,0,4,0,8,9,7,0,2,10,3] [] Required := by
  refine splitGap ?_ step182839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182840⟩, True.intro⟩, step182841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62120 : Forces 13 101 10 [1,5,0,4,0,8,9,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114929⟩, True.intro⟩, step114930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114931⟩, True.intro⟩, step114932⟩, True.intro⟩
  decide +kernel

theorem step62121 : Forces 13 101 10 [1,5,0,4,0,8,0,7,9,2,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step114933 : Forces 13 101 11 [1,5,0,4,0,8,0,7,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114934 : Forces 13 101 11 [1,5,10,4,0,8,0,7,0,2,9,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step114935 : Forces 13 101 11 [1,5,0,4,10,8,0,7,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step359124 : Forces 13 101 14 [1,5,0,4,0,8,10,7,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359125 : Forces 13 101 14 [1,5,13,4,0,8,10,7,0,2,9,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step359126 : Forces 13 101 14 [1,5,0,4,13,8,10,7,0,2,9,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step359127 : Forces 13 101 14 [1,5,0,4,0,8,10,7,13,2,9,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step270583 : Forces 13 101 13 [1,5,0,4,0,8,10,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step359124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359125⟩, True.intro⟩, step359126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182843 : Forces 13 101 12 [1,5,0,4,0,8,10,7,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270583
  decide +kernel

theorem step114936 : Forces 13 101 11 [1,5,0,4,0,8,10,7,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182843
  decide +kernel

theorem step114937 : Forces 13 101 11 [1,5,0,4,0,8,0,7,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62122 : Forces 13 101 10 [1,5,0,4,0,8,0,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step114933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114934⟩, True.intro⟩, step114935⟩, True.intro⟩, step114936⟩, True.intro⟩, step114937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29193 : Forces 13 101 9 [1,5,0,4,0,8,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step62117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62118⟩, True.intro⟩, step62119⟩, True.intro⟩, step62120⟩, True.intro⟩, step62121⟩, True.intro⟩, step62122⟩, True.intro⟩
  decide +kernel

theorem step62123 : Forces 13 101 10 [1,5,0,4,0,0,8,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step62124 : Forces 13 101 10 [1,5,9,4,0,0,8,7,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step62125 : Forces 13 101 10 [1,5,0,4,9,0,8,7,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step114938 : Forces 13 101 11 [1,5,0,4,0,9,8,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114939 : Forces 13 101 11 [1,5,10,4,0,9,8,7,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step114940 : Forces 13 101 11 [1,5,0,4,10,9,8,7,0,2,0,3] [] Required := by
  refine priced 28 [(1,p 0xc98b519312818938a498524a3c718838c2),(1,p 0x64c5a8c98940a49c524c3c618830c2)] ?_
  decide +kernel

theorem step114941 : Forces 13 101 11 [1,5,0,4,0,9,8,7,10,2,0,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step114942 : Forces 13 101 11 [1,5,0,4,0,9,8,7,0,2,10,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step62126 : Forces 13 101 10 [1,5,0,4,0,9,8,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114939⟩, True.intro⟩, step114940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114941⟩, True.intro⟩, step114942⟩, True.intro⟩
  decide +kernel

theorem step62127 : Forces 13 101 10 [1,5,0,4,0,0,8,7,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step114943 : Forces 13 101 11 [1,5,0,4,0,0,8,7,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step114944 : Forces 13 101 11 [1,5,10,4,0,0,8,7,0,2,9,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step114945 : Forces 13 101 11 [1,5,0,4,10,0,8,7,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step359128 : Forces 13 101 14 [1,5,0,4,0,10,8,7,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359129 : Forces 13 101 14 [1,5,13,4,0,10,8,7,0,2,9,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step445289 : Forces 13 101 17 [1,5,0,4,13,10,8,7,0,2,9,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445290 : Forces 13 101 17 [1,5,16,4,13,10,8,7,0,2,9,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step445291 : Forces 13 101 17 [1,5,0,4,13,10,8,7,16,2,9,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step434357 : Forces 13 101 16 [1,5,0,4,13,10,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step445289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409149 : Forces 13 101 15 [1,5,0,4,13,10,8,7,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step434357
  decide +kernel

theorem step359130 : Forces 13 101 14 [1,5,0,4,13,10,8,7,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409149
  decide +kernel

theorem step359131 : Forces 13 101 14 [1,5,0,4,0,10,8,7,13,2,9,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step270584 : Forces 13 101 13 [1,5,0,4,0,10,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step359128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359129⟩, True.intro⟩, step359130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182844 : Forces 13 101 12 [1,5,0,4,0,10,8,7,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270584
  decide +kernel

theorem step114946 : Forces 13 101 11 [1,5,0,4,0,10,8,7,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182844
  decide +kernel

theorem step114947 : Forces 13 101 11 [1,5,0,4,0,0,8,7,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62128 : Forces 13 101 10 [1,5,0,4,0,0,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step114943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114944⟩, True.intro⟩, step114945⟩, step114946⟩, True.intro⟩, True.intro⟩, step114947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29194 : Forces 13 101 9 [1,5,0,4,0,0,8,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step62123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62124⟩, True.intro⟩, step62125⟩, step62126⟩, True.intro⟩, True.intro⟩, step62127⟩, True.intro⟩, step62128⟩, True.intro⟩
  decide +kernel

theorem step29195 : Forces 13 101 9 [1,5,0,4,0,0,0,7,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step62129 : Forces 13 101 10 [1,5,0,4,0,0,0,7,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step62130 : Forces 13 101 10 [1,5,9,4,0,0,0,7,0,2,8,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step62131 : Forces 13 101 10 [1,5,0,4,9,0,0,7,0,2,8,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step62132 : Forces 13 101 10 [1,5,0,4,0,9,0,7,0,2,8,3] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step270585 : Forces 13 101 13 [1,5,0,4,0,0,9,7,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step270586 : Forces 13 101 13 [1,5,12,4,0,0,9,7,0,2,8,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step270587 : Forces 13 101 13 [1,5,0,4,12,0,9,7,0,2,8,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step409150 : Forces 13 101 15 [1,5,0,4,0,12,9,7,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409151 : Forces 13 101 15 [1,5,14,4,0,12,9,7,0,2,8,3] [] Required := by
  refine priced 4 [(1,p 0x1529281a2948)] ?_
  decide +kernel

theorem step434358 : Forces 13 101 16 [1,5,0,4,14,12,9,7,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434359 : Forces 13 101 16 [1,5,15,4,14,12,9,7,0,2,8,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step434360 : Forces 13 101 16 [1,5,0,4,14,12,9,7,15,2,8,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step409152 : Forces 13 101 15 [1,5,0,4,14,12,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step434358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409153 : Forces 13 101 15 [1,5,0,4,0,12,9,7,14,2,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step359132 : Forces 13 101 14 [1,5,0,4,0,12,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step409150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409151⟩, True.intro⟩, step409152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270588 : Forces 13 101 13 [1,5,0,4,0,12,9,7,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359132
  decide +kernel

theorem step270589 : Forces 13 101 13 [1,5,0,4,0,0,9,7,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step182845 : Forces 13 101 12 [1,5,0,4,0,0,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step270585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270586⟩, True.intro⟩, step270587⟩, step270588⟩, True.intro⟩, True.intro⟩, step270589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114948 : Forces 13 101 11 [1,5,0,4,0,0,9,7,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182845
  decide +kernel

theorem step62133 : Forces 13 101 10 [1,5,0,4,0,0,9,7,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114948
  decide +kernel

theorem step62134 : Forces 13 101 10 [1,5,0,4,0,0,0,7,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29196 : Forces 13 101 9 [1,5,0,4,0,0,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step62129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62130⟩, True.intro⟩, step62131⟩, step62132⟩, step62133⟩, True.intro⟩, step62134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13382 : Forces 13 101 8 [1,5,0,4,0,0,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step29190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29191⟩, True.intro⟩, step29192⟩, step29193⟩, step29194⟩, True.intro⟩, step29195⟩, True.intro⟩, step29196⟩, True.intro⟩
  decide +kernel

theorem step13383 : Forces 13 101 8 [1,5,0,4,0,0,0,0,7,2,0,3] [] Required := by
  refine priced 40 [(1,p 0xc98b50c5a4caa9a239482c518828c2),(1,p 0xc98b50c5a4ca699e39482c418820c2),(4,p 0xc98b50c5a4aa679e314824418820c2)] ?_
  decide +kernel

theorem step13384 : Forces 13 101 8 [1,5,0,4,0,0,0,0,0,2,7,3] [] Required := by
  refine priced 10002 [(833,p 0x32aa279e314824418820c2),(834,p 0x32aa279a294824418820c2),(3333,p 0x2279a294a)] ?_
  decide +kernel

theorem step6270 : Forces 13 101 7 [1,5,0,4,0,0,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step13377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13378⟩, True.intro⟩, step13379⟩, step13380⟩, step13381⟩, step13382⟩, step13383⟩, True.intro⟩, step13384⟩, True.intro⟩
  decide +kernel

theorem step2441 : Forces 13 101 6 [1,5,0,4,0,0,0,0,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step6270
  decide +kernel

theorem step2442 : Forces 13 101 6 [1,0,5,4,0,0,0,0,0,2,0,3] [] Required := by
  refine priced 10002 [(168,p 0x19316a32caeaa2414820a31a3082),(207,p 0x19316a32baa89e314818a3162882),(142,p 0x19316a32aa689e314818a3122082),(265,p 0x19316a32aa289e314818a3122082),(142,p 0x19316a32aa289e314814a3122082),(206,p 0x19316a32aa289a294814a3122082),(214,p 0x19316a2aaa2896294814a3122082),(142,p 0xc98b5154d144b14a4122082),(271,p 0x64c5a889e318c)] ?_
  decide +kernel

theorem step2443 : Forces 13 101 6 [1,0,0,4,5,0,0,0,0,2,0,3] [] Required := by
  refine priced 10001 [(638,p 0x19316a32cae89062883106962882),(159,p 0x19316a32aa289062883106962882),(192,p 0x19316a32aa278e62873105962882),(16,p 0x19316a3289e78c628631048a1082),(271,p 0xc98b51744f3c631438a1082),(175,p 0xc98b5111ce70a1082)] ?_
  decide +kernel

end Pure13L101
