import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6271 : Forces 13 101 7 [1,0,0,4,0,5,0,0,0,2,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc4472905962882),(1,p 0x19316a329a641cc3c62904922082),(1,p 0x19316a269a239cc34529038e1882)] ?_
  decide +kernel

theorem step29197 : Forces 13 101 9 [1,6,0,4,0,5,0,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step29198 : Forces 13 101 9 [1,6,8,4,0,5,0,0,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step29199 : Forces 13 101 9 [1,6,0,4,8,5,0,0,0,2,0,3] [] Required := by
  refine priced 10003 [(283,p 0x64c5a8cb2a94730839441c834618830c2),(472,p 0x64c5a8cb2a90730839441c834618830c2),(943,p 0x3262d45513c739818c6),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step29200 : Forces 13 101 9 [1,6,0,4,0,5,8,0,0,2,0,3] [] Required := by
  refine priced 6 [(1,p 0x64c5a8caa420e21061e394824418820c2)] ?_
  decide +kernel

theorem step62135 : Forces 13 101 10 [1,6,0,4,0,5,0,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62136 : Forces 13 101 10 [1,6,9,4,0,5,0,8,0,2,0,3] [] Required := by
  refine priced 9998 [(45,p 0x3262d464c4a0b96731320a40e51862883142),(128,p 0x3262d464c4a0b96731120a40c51862883142),(45,p 0x3262d464c4a0a9473111ca40c51862883142),(21,p 0xc98b51931282241cc4472903146),(12,p 0x64c5a8c98941120e6223148),(145,p 0x64c5a8c98941120e61e3148),(160,p 0x64c5a8c94941120e61e3148),(780,p 0x64c5a8b94941120e61e3148),(20,p 0x64c5a8b92941120e61e3148),(140,p 0x19316a16949120e61e3148),(66,p 0x64c5a84a52448398314a),(140,p 0x64c5a84a523c7398314a)] ?_
  decide +kernel

theorem step62137 : Forces 13 101 10 [1,6,0,4,9,5,0,8,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62138 : Forces 13 101 10 [1,6,0,4,0,5,9,8,0,2,0,3] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a0524e292622414834518828c2),(909,p 0xc98b51729281e314824418820c2)] ?_
  decide +kernel

theorem step62139 : Forces 13 101 10 [1,6,0,4,0,5,0,8,9,2,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step114949 : Forces 13 101 11 [1,6,0,4,0,5,0,8,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114950 : Forces 13 101 11 [1,6,10,4,0,5,0,8,0,2,9,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step114951 : Forces 13 101 11 [1,6,0,4,10,5,0,8,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step359133 : Forces 13 101 14 [1,6,0,4,0,5,10,8,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359134 : Forces 13 101 14 [1,6,13,4,0,5,10,8,0,2,9,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step359135 : Forces 13 101 14 [1,6,0,4,13,5,10,8,0,2,9,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step359136 : Forces 13 101 14 [1,6,0,4,0,5,10,8,13,2,9,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step270590 : Forces 13 101 13 [1,6,0,4,0,5,10,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step359133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359134⟩, True.intro⟩, step359135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182846 : Forces 13 101 12 [1,6,0,4,0,5,10,8,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270590
  decide +kernel

theorem step114952 : Forces 13 101 11 [1,6,0,4,0,5,10,8,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182846
  decide +kernel

theorem step114953 : Forces 13 101 11 [1,6,0,4,0,5,0,8,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62140 : Forces 13 101 10 [1,6,0,4,0,5,0,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step114949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114950⟩, True.intro⟩, step114951⟩, True.intro⟩, step114952⟩, True.intro⟩, step114953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29201 : Forces 13 101 9 [1,6,0,4,0,5,0,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step62135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62136⟩, True.intro⟩, step62137⟩, True.intro⟩, step62138⟩, True.intro⟩, step62139⟩, True.intro⟩, step62140⟩, True.intro⟩
  decide +kernel

theorem step29202 : Forces 13 101 9 [1,6,0,4,0,5,0,0,8,2,0,3] [] Required := by
  refine priced 10002 [(253,p 0x64c5a862d265528e622394834618830c2),(443,p 0x64c5a862d25d524e61e394824418820c2),(718,p 0x64c5a862d25511ce61e314824418820c2),(105,p 0x3262d444f1ce61a2948),(148,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step29203 : Forces 13 101 9 [1,6,0,4,0,5,0,0,0,2,8,3] [] Required := by
  refine priced 10002 [(833,p 0x1955120e61e394824418820c2),(834,p 0x1955120e61a314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step13385 : Forces 13 101 8 [1,6,0,4,0,5,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29198⟩, True.intro⟩, step29199⟩, True.intro⟩, step29200⟩, step29201⟩, step29202⟩, True.intro⟩, step29203⟩, True.intro⟩
  decide +kernel

theorem step6272 : Forces 13 101 7 [1,6,0,4,0,5,0,0,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step13385
  decide +kernel

theorem step6273 : Forces 13 101 7 [1,0,6,4,0,5,0,0,0,2,0,3] [] Required := by
  refine priced 10002 [(500,p 0xc98b51965528e61e394818a3122082),(167,p 0xc98b51965320e61e314818a3122082),(166,p 0xc98b5194d120e61a314814a3122082),(667,p 0xc98b51545120e61a314814a3122082),(167,p 0x64c5a8aa2890730d18a4122082)] ?_
  decide +kernel

theorem step6274 : Forces 13 101 7 [1,0,0,4,6,5,0,0,0,2,0,3] [] Required := by
  refine priced 125 [(9,p 0xc98b51965524e610728839079a3082),(1,p 0xc98b5194511ce60e728739048a1082),(5,p 0x3262d46513c739838a1082),(1,p 0x3262d45513c739838a1082)] ?_
  decide +kernel

theorem step6275 : Forces 13 101 7 [1,0,0,4,0,5,6,0,0,2,0,3] [] Required := by
  refine priced 10004 [(94,p 0xc98b51964c41c620c44829079a3082),(156,p 0xc98b51954a41c420c3c72905922082),(281,p 0xc98b51954a41c420c3c72904922082),(157,p 0xc98b51954841c420c3c72904922082),(812,p 0xc98b51754841c420c3c72904922082),(187,p 0x3262d444841c38a1082),(126,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step13386 : Forces 13 101 8 [1,0,0,4,0,5,0,6,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step13387 : Forces 13 101 8 [1,7,0,4,0,5,0,6,0,2,0,3] [] Required := by
  refine priced 9997 [(294,p 0x64c5a8c98941728e622414834618830c2),(294,p 0x64c5a8c98941728e622414834518828c2),(588,p 0x64c5a8a94941120e61a314824418820c2),(2353,p 0x5ad6)] ?_
  decide +kernel

theorem step13388 : Forces 13 101 8 [1,0,7,4,0,5,0,6,0,2,0,3] [] Required := by
  refine priced 10002 [(515,p 0x64c5a8c98941728e622414818a31a3082),(73,p 0x64c5a8c96941120e61a314814a3122082),(588,p 0x3262d454a4a0890730d14a4122082),(221,p 0x3262d44c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step13389 : Forces 13 101 8 [1,0,0,4,7,5,0,6,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c98941520e61072883906962882)] ?_
  decide +kernel

theorem step13390 : Forces 13 101 8 [1,0,0,4,0,5,7,6,0,2,0,3] [] Required := by
  refine priced 10002 [(323,p 0x64c5a8c98940c49c524c44829079a3082),(322,p 0x64c5a8c98940b49c524c4482906962882),(323,p 0x19316a2a52503462904922082),(645,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step13391 : Forces 13 101 8 [1,0,0,4,0,5,0,6,7,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step13392 : Forces 13 101 8 [1,0,0,4,0,5,0,6,0,2,7,3] [] Required := by
  refine priced 10002 [(417,p 0x1931282a51cc4482906962882),(833,p 0x1929282241cc3c62905922082),(833,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step6276 : Forces 13 101 7 [1,0,0,4,0,5,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step13386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13387⟩, step13388⟩, True.intro⟩, step13389⟩, True.intro⟩, step13390⟩, True.intro⟩, step13391⟩, True.intro⟩, step13392⟩, True.intro⟩
  decide +kernel

theorem step6277 : Forces 13 101 7 [1,0,0,4,0,5,0,0,6,2,0,3] [] Required := by
  refine priced 50 [(1,p 0xc98b50c5a4caa41cc3c72906962882),(3,p 0xc98b50c5a4caa41cc3c72905922082),(1,p 0xc98b50c5a4aa641cc3c72905922082),(1,p 0xc98b50c5a49a641cc3c62904922082),(1,p 0xc98b50c5a49a239cc3c62904922082),(2,p 0x14a50a1082)] ?_
  decide +kernel

theorem step6278 : Forces 13 101 7 [1,0,0,4,0,5,0,0,0,2,6,3] [] Required := by
  refine priced 10003 [(143,p 0x32cb261cc44829089a3082),(857,p 0x32ba241cc3c72905922082),(286,p 0x32aa241cc3c62905922082),(857,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step2444 : Forces 13 101 6 [1,0,0,4,0,5,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step6271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6272⟩, step6273⟩, True.intro⟩, step6274⟩, True.intro⟩, step6275⟩, step6276⟩, step6277⟩, True.intro⟩, step6278⟩, True.intro⟩
  decide +kernel

theorem step6279 : Forces 13 101 7 [1,0,0,4,0,0,5,0,0,2,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c9283934472905962882),(1,p 0x19316a3299283913c62904922082),(1,p 0x19316a26990838f34529038e1882)] ?_
  decide +kernel

theorem step29204 : Forces 13 101 9 [1,6,0,4,0,0,5,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step29205 : Forces 13 101 9 [1,6,8,4,0,0,5,0,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step29206 : Forces 13 101 9 [1,6,0,4,8,0,5,0,0,2,0,3] [] Required := by
  refine priced 10002 [(874,p 0x64c5a8cae520e44831439882c518828c2),(194,p 0x64c5a8caa4a0e44831439882c518828c2),(97,p 0x64c5a8aa2420e3c631418c6),(291,p 0x19316a2a42103c631418c6),(292,p 0xc98b508420318c)] ?_
  decide +kernel

theorem step62141 : Forces 13 101 10 [1,6,0,4,0,8,5,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step62142 : Forces 13 101 10 [1,6,9,4,0,8,5,0,0,2,0,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step62143 : Forces 13 101 10 [1,6,0,4,9,8,5,0,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step114954 : Forces 13 101 11 [1,6,0,4,0,8,5,9,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114955 : Forces 13 101 11 [1,6,10,4,0,8,5,9,0,2,0,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step114956 : Forces 13 101 11 [1,6,0,4,10,8,5,9,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step114957 : Forces 13 101 11 [1,6,0,4,0,8,5,9,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114958 : Forces 13 101 11 [1,6,0,4,0,8,5,9,0,2,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step62144 : Forces 13 101 10 [1,6,0,4,0,8,5,9,0,2,0,3] [] Required := by
  refine splitGap ?_ step114954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114955⟩, True.intro⟩, step114956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114957⟩, True.intro⟩, step114958⟩, True.intro⟩
  decide +kernel

theorem step62145 : Forces 13 101 10 [1,6,0,4,0,8,5,0,9,2,0,3] [] Required := by
  refine priced 7 [(1,p 0x3262d431692a520e21061e39482c418820c2)] ?_
  decide +kernel

theorem step114959 : Forces 13 101 11 [1,6,0,4,0,8,5,0,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step114960 : Forces 13 101 11 [1,6,10,4,0,8,5,0,0,2,9,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step114961 : Forces 13 101 11 [1,6,0,4,10,8,5,0,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step445292 : Forces 13 101 17 [1,6,0,4,0,8,5,10,0,2,9,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step445293 : Forces 13 101 17 [1,6,16,4,0,8,5,10,0,2,9,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step449451 : Forces 13 101 18 [1,6,0,4,16,8,5,10,0,2,9,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449452 : Forces 13 101 18 [1,6,17,4,16,8,5,10,0,2,9,3] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step449453 : Forces 13 101 18 [1,6,0,4,16,8,5,10,17,2,9,3] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step445294 : Forces 13 101 17 [1,6,0,4,16,8,5,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step449451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445295 : Forces 13 101 17 [1,6,0,4,0,8,5,10,16,2,9,3] [] Required := by
  refine priced 9 [(1,p 0x2241482c418820c2)] ?_
  decide +kernel

theorem step434361 : Forces 13 101 16 [1,6,0,4,0,8,5,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step445292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445293⟩, True.intro⟩, step445294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409154 : Forces 13 101 15 [1,6,0,4,0,8,5,10,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step434361
  decide +kernel

theorem step359137 : Forces 13 101 14 [1,6,0,4,0,8,5,10,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409154
  decide +kernel

theorem step270591 : Forces 13 101 13 [1,6,0,4,0,8,5,10,0,2,9,3] [] Required := by
  refine advance 5 7 ?_ step359137
  decide +kernel

theorem step182847 : Forces 13 101 12 [1,6,0,4,0,8,5,10,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270591
  decide +kernel

theorem step114962 : Forces 13 101 11 [1,6,0,4,0,8,5,10,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182847
  decide +kernel

theorem step114963 : Forces 13 101 11 [1,6,0,4,0,8,5,0,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62146 : Forces 13 101 10 [1,6,0,4,0,8,5,0,0,2,9,3] [] Required := by
  refine splitGap ?_ step114959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114960⟩, True.intro⟩, step114961⟩, True.intro⟩, True.intro⟩, step114962⟩, step114963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29207 : Forces 13 101 9 [1,6,0,4,0,8,5,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step62141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62142⟩, True.intro⟩, step62143⟩, True.intro⟩, True.intro⟩, step62144⟩, step62145⟩, True.intro⟩, step62146⟩, True.intro⟩
  decide +kernel

theorem step62147 : Forces 13 101 10 [1,6,0,4,0,0,5,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step62148 : Forces 13 101 10 [1,6,9,4,0,0,5,8,0,2,0,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step62149 : Forces 13 101 10 [1,6,0,4,9,0,5,8,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step114964 : Forces 13 101 11 [1,6,0,4,0,9,5,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114965 : Forces 13 101 11 [1,6,10,4,0,9,5,8,0,2,0,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step114966 : Forces 13 101 11 [1,6,0,4,10,9,5,8,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step114967 : Forces 13 101 11 [1,6,0,4,0,9,5,8,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114968 : Forces 13 101 11 [1,6,0,4,0,9,5,8,0,2,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step62150 : Forces 13 101 10 [1,6,0,4,0,9,5,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step114964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114965⟩, True.intro⟩, step114966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114967⟩, True.intro⟩, step114968⟩, True.intro⟩
  decide +kernel

theorem step62151 : Forces 13 101 10 [1,6,0,4,0,0,5,8,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step114969 : Forces 13 101 11 [1,6,0,4,0,0,5,8,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step114970 : Forces 13 101 11 [1,6,10,4,0,0,5,8,0,2,9,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step114971 : Forces 13 101 11 [1,6,0,4,10,0,5,8,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step114972 : Forces 13 101 11 [1,6,0,4,0,10,5,8,0,2,9,3] [] Required := by
  refine priced 9997 [(714,p 0x64c4a0624e292622414834518828c2),(1429,p 0x529418c6),(1428,p 0x18c6)] ?_
  decide +kernel

theorem step114973 : Forces 13 101 11 [1,6,0,4,0,0,5,8,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62152 : Forces 13 101 10 [1,6,0,4,0,0,5,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step114969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114970⟩, True.intro⟩, step114971⟩, step114972⟩, True.intro⟩, True.intro⟩, step114973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29208 : Forces 13 101 9 [1,6,0,4,0,0,5,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step62147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62148⟩, True.intro⟩, step62149⟩, step62150⟩, True.intro⟩, True.intro⟩, step62151⟩, True.intro⟩, step62152⟩, True.intro⟩
  decide +kernel

theorem step29209 : Forces 13 101 9 [1,6,0,4,0,0,5,0,8,2,0,3] [] Required := by
  refine priced 10000 [(244,p 0x64c5a862d264a41c89e39482c418820c2),(976,p 0x64c5a862d254a41c89e39482c418820c2),(243,p 0x64c5a862d254841c79e314824418820c2),(244,p 0x192d6a1a294a)] ?_
  decide +kernel

theorem step62153 : Forces 13 101 10 [1,6,0,4,0,0,5,0,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step62154 : Forces 13 101 10 [1,6,9,4,0,0,5,0,0,2,8,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step62155 : Forces 13 101 10 [1,6,0,4,9,0,5,0,0,2,8,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step270592 : Forces 13 101 13 [1,6,0,4,0,9,5,0,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step270593 : Forces 13 101 13 [1,6,12,4,0,9,5,0,0,2,8,3] [] Required := by
  refine priced 3 [(1,p 0x55121071a2948)] ?_
  decide +kernel

theorem step270594 : Forces 13 101 13 [1,6,0,4,12,9,5,0,0,2,8,3] [] Required := by
  refine priced 8 [(1,p 0x1954841c420c2c418820c2),(1,p 0x1544841c18c6),(1,p 0x4210)] ?_
  decide +kernel

theorem step434362 : Forces 13 101 16 [1,6,0,4,0,9,5,12,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step434363 : Forces 13 101 16 [1,6,15,4,0,9,5,12,0,2,8,3] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step445296 : Forces 13 101 17 [1,6,0,4,15,9,5,12,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445297 : Forces 13 101 17 [1,6,16,4,15,9,5,12,0,2,8,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step445298 : Forces 13 101 17 [1,6,0,4,15,9,5,12,16,2,8,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step434364 : Forces 13 101 16 [1,6,0,4,15,9,5,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step445296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434365 : Forces 13 101 16 [1,6,0,4,0,9,5,12,15,2,8,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step409155 : Forces 13 101 15 [1,6,0,4,0,9,5,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step434362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434363⟩, True.intro⟩, step434364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359138 : Forces 13 101 14 [1,6,0,4,0,9,5,12,0,2,8,3] [] Required := by
  refine advance 5 7 ?_ step409155
  decide +kernel

theorem step270595 : Forces 13 101 13 [1,6,0,4,0,9,5,12,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359138
  decide +kernel

theorem step270596 : Forces 13 101 13 [1,6,0,4,0,9,5,0,12,2,8,3] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step182848 : Forces 13 101 12 [1,6,0,4,0,9,5,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step270592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270593⟩, True.intro⟩, step270594⟩, True.intro⟩, True.intro⟩, step270595⟩, step270596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114974 : Forces 13 101 11 [1,6,0,4,0,9,5,0,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182848
  decide +kernel

theorem step62156 : Forces 13 101 10 [1,6,0,4,0,9,5,0,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114974
  decide +kernel

theorem step270597 : Forces 13 101 13 [1,6,0,4,0,0,5,9,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step270598 : Forces 13 101 13 [1,6,12,4,0,0,5,9,0,2,8,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step270599 : Forces 13 101 13 [1,6,0,4,12,0,5,9,0,2,8,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e44831439882c518828c2),(1,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step434366 : Forces 13 101 16 [1,6,0,4,0,12,5,9,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step434367 : Forces 13 101 16 [1,6,15,4,0,12,5,9,0,2,8,3] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step445299 : Forces 13 101 17 [1,6,0,4,15,12,5,9,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445300 : Forces 13 101 17 [1,6,16,4,15,12,5,9,0,2,8,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step445301 : Forces 13 101 17 [1,6,0,4,15,12,5,9,16,2,8,3] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step434368 : Forces 13 101 16 [1,6,0,4,15,12,5,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step445299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434369 : Forces 13 101 16 [1,6,0,4,0,12,5,9,15,2,8,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step409156 : Forces 13 101 15 [1,6,0,4,0,12,5,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step434366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434367⟩, True.intro⟩, step434368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359139 : Forces 13 101 14 [1,6,0,4,0,12,5,9,0,2,8,3] [] Required := by
  refine advance 6 8 ?_ step409156
  decide +kernel

theorem step270600 : Forces 13 101 13 [1,6,0,4,0,12,5,9,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359139
  decide +kernel

theorem step270601 : Forces 13 101 13 [1,6,0,4,0,0,5,9,12,2,8,3] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step182849 : Forces 13 101 12 [1,6,0,4,0,0,5,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step270597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270598⟩, True.intro⟩, step270599⟩, step270600⟩, True.intro⟩, True.intro⟩, step270601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114975 : Forces 13 101 11 [1,6,0,4,0,0,5,9,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182849
  decide +kernel

theorem step62157 : Forces 13 101 10 [1,6,0,4,0,0,5,9,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114975
  decide +kernel

theorem step62158 : Forces 13 101 10 [1,6,0,4,0,0,5,0,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29210 : Forces 13 101 9 [1,6,0,4,0,0,5,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step62153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62154⟩, True.intro⟩, step62155⟩, step62156⟩, True.intro⟩, step62157⟩, step62158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13393 : Forces 13 101 8 [1,6,0,4,0,0,5,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29205⟩, True.intro⟩, step29206⟩, step29207⟩, True.intro⟩, step29208⟩, step29209⟩, True.intro⟩, step29210⟩, True.intro⟩
  decide +kernel

theorem step6280 : Forces 13 101 7 [1,6,0,4,0,0,5,0,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step13393
  decide +kernel

theorem step6281 : Forces 13 101 7 [1,0,6,4,0,0,5,0,0,2,0,3] [] Required := by
  refine priced 10002 [(219,p 0xc98b51964c41caa241481ca3162882),(395,p 0xc98b51954a41c89e39481ca3162882),(175,p 0xc98b51954a41c89e314814a3122082),(88,p 0xc98b51954a41c89e294814a3122082),(176,p 0x64c5a8ca64a0e44f14a4122082),(614,p 0x19316a26890838f14a50e1882)] ?_
  decide +kernel

theorem step6282 : Forces 13 101 7 [1,0,0,4,6,0,5,0,0,2,0,3] [] Required := by
  refine priced 10002 [(256,p 0xc98b51964c41c99062883107962882),(770,p 0xc98b51954a41c89062873105962882),(128,p 0xc98b51944841c78e628731048a1082),(769,p 0x316b0a1082)] ?_
  decide +kernel

theorem step6283 : Forces 13 101 7 [1,0,0,4,0,6,5,0,0,2,0,3] [] Required := by
  refine priced 10004 [(94,p 0xc98b51964c41c620c44829079a3082),(156,p 0xc98b51954a41c420c3c72905922082),(281,p 0xc98b51954a41c420c3c72904922082),(157,p 0xc98b51954841c420c3c72904922082),(812,p 0xc98b51754841c420c3c72904922082),(187,p 0x3262d444841c38a1082),(126,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step6284 : Forces 13 101 7 [1,0,0,4,0,0,5,6,0,2,0,3] [] Required := by
  refine priced 10000 [(31,p 0xc98b519312818939544829089e3882),(251,p 0xc98b51931281893954482906962882),(422,p 0xc98b51931281693914482905962882),(470,p 0x64c5a8a9294113452904922082),(375,p 0x3262d43c529438a1082)] ?_
  decide +kernel

theorem step6285 : Forces 13 101 7 [1,0,0,4,0,0,5,0,6,2,0,3] [] Required := by
  refine priced 7 [(1,p 0xc98b50c5a4a9483913c72905922082)] ?_
  decide +kernel

theorem step6286 : Forces 13 101 7 [1,0,0,4,0,0,5,0,0,2,6,3] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step2445 : Forces 13 101 6 [1,0,0,4,0,0,5,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step6279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6280⟩, step6281⟩, True.intro⟩, step6282⟩, step6283⟩, True.intro⟩, step6284⟩, step6285⟩, True.intro⟩, step6286⟩, True.intro⟩
  decide +kernel

end Pure13L101
