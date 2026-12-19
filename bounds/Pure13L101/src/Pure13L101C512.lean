import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6313 : Forces 13 101 7 [1,0,0,5,0,4,0,0,0,2,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc4472905962882),(1,p 0x19316a329a641cc3c62904922082),(1,p 0x19316a269a239cc34529038e1882)] ?_
  decide +kernel

theorem step29281 : Forces 13 101 9 [1,6,0,5,0,4,0,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step29282 : Forces 13 101 9 [1,6,8,5,0,4,0,0,0,2,0,3] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb2b96731320a40e51862883142),(128,p 0x64c5a8cb2b96731120a40c51862883142),(45,p 0x64c5a8cb2a9473111ca40c51862883142),(21,p 0x19316a32ca241cc4472903146),(12,p 0xc98b51965120e6223148),(145,p 0xc98b51965120e61e3148),(160,p 0xc98b51955120e61e3148),(780,p 0xc98b51755120e61e3148),(20,p 0xc98b5174d120e61e3148),(140,p 0xc98b51745120e61e3148),(66,p 0x3262d44d1448398314a),(140,p 0x3262d44d13c7398314a)] ?_
  decide +kernel

theorem step29283 : Forces 13 101 9 [1,6,0,5,8,4,0,0,0,2,0,3] [] Required := by
  refine priced 10003 [(283,p 0x64c5a8cb2a94730839441c834618830c2),(472,p 0x64c5a8cb2a90730839441c834618830c2),(943,p 0x3262d45513c739818c6),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step29284 : Forces 13 101 9 [1,6,0,5,0,4,8,0,0,2,0,3] [] Required := by
  refine priced 6 [(1,p 0x64c5a8caa420e21061e394824418820c2)] ?_
  decide +kernel

theorem step62298 : Forces 13 101 10 [1,6,0,5,0,4,0,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62299 : Forces 13 101 10 [1,6,9,5,0,4,0,8,0,2,0,3] [] Required := by
  refine priced 9998 [(45,p 0x3262d464c4a0b96731320a40e51862883142),(128,p 0x3262d464c4a0b96731120a40c51862883142),(45,p 0x3262d464c4a0a9473111ca40c51862883142),(21,p 0xc98b51931282241cc4472903146),(12,p 0x64c5a8c98941120e6223148),(145,p 0x64c5a8c98941120e61e3148),(160,p 0x64c5a8c94941120e61e3148),(780,p 0x64c5a8b94941120e61e3148),(20,p 0x64c5a8b92941120e61e3148),(140,p 0x19316a16949120e61e3148),(66,p 0x64c5a84a52448398314a),(140,p 0x64c5a84a523c7398314a)] ?_
  decide +kernel

theorem step62300 : Forces 13 101 10 [1,6,0,5,9,4,0,8,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62301 : Forces 13 101 10 [1,6,0,5,0,4,9,8,0,2,0,3] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a0524e292622414834518828c2),(909,p 0xc98b51729281e314824418820c2)] ?_
  decide +kernel

theorem step62302 : Forces 13 101 10 [1,6,0,5,0,4,0,8,9,2,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step115076 : Forces 13 101 11 [1,6,0,5,0,4,0,8,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115077 : Forces 13 101 11 [1,6,10,5,0,4,0,8,0,2,9,3] [] Required := by
  refine priced 10001 [(833,p 0xc96941120e61e3148),(834,p 0xb94941120e61a3148),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step115078 : Forces 13 101 11 [1,6,0,5,10,4,0,8,0,2,9,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step115079 : Forces 13 101 11 [1,6,0,5,0,4,10,8,0,2,9,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step115080 : Forces 13 101 11 [1,6,0,5,0,4,0,8,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62303 : Forces 13 101 10 [1,6,0,5,0,4,0,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step115076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115077⟩, True.intro⟩, step115078⟩, True.intro⟩, step115079⟩, True.intro⟩, step115080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29285 : Forces 13 101 9 [1,6,0,5,0,4,0,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step62298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62299⟩, True.intro⟩, step62300⟩, True.intro⟩, step62301⟩, True.intro⟩, step62302⟩, True.intro⟩, step62303⟩, True.intro⟩
  decide +kernel

theorem step29286 : Forces 13 101 9 [1,6,0,5,0,4,0,0,8,2,0,3] [] Required := by
  refine priced 10002 [(253,p 0x64c5a862d265528e622394834618830c2),(443,p 0x64c5a862d25d524e61e394824418820c2),(718,p 0x64c5a862d25511ce61e314824418820c2),(105,p 0x3262d444f1ce61a2948),(148,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step29287 : Forces 13 101 9 [1,6,0,5,0,4,0,0,0,2,8,3] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(833,p 0x113c7398314a)] ?_
  decide +kernel

theorem step13420 : Forces 13 101 8 [1,6,0,5,0,4,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29282⟩, True.intro⟩, step29283⟩, True.intro⟩, step29284⟩, step29285⟩, step29286⟩, True.intro⟩, step29287⟩, True.intro⟩
  decide +kernel

theorem step6314 : Forces 13 101 7 [1,6,0,5,0,4,0,0,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step13420
  decide +kernel

theorem step6315 : Forces 13 101 7 [1,0,6,5,0,4,0,0,0,2,0,3] [] Required := by
  refine priced 10002 [(500,p 0xc98b51965528e61e394818a3122082),(167,p 0xc98b51965320e61e314818a3122082),(166,p 0xc98b5194d120e61a314814a3122082),(667,p 0xc98b51545120e61a314814a3122082),(167,p 0x64c5a8aa2890730d18a4122082)] ?_
  decide +kernel

theorem step6316 : Forces 13 101 7 [1,0,0,5,6,4,0,0,0,2,0,3] [] Required := by
  refine priced 125 [(9,p 0xc98b51965524e610728839079a3082),(1,p 0xc98b5194511ce60e728739048a1082),(5,p 0x3262d46513c739838a1082),(1,p 0x3262d45513c739838a1082)] ?_
  decide +kernel

theorem step6317 : Forces 13 101 7 [1,0,0,5,0,4,6,0,0,2,0,3] [] Required := by
  refine priced 10004 [(94,p 0xc98b51964c41c620c44829079a3082),(156,p 0xc98b51954a41c420c3c72905922082),(281,p 0xc98b51954a41c420c3c72904922082),(157,p 0xc98b51954841c420c3c72904922082),(812,p 0xc98b51754841c420c3c72904922082),(187,p 0x3262d444841c38a1082),(126,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step13421 : Forces 13 101 8 [1,0,0,5,0,4,0,6,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step13422 : Forces 13 101 8 [1,7,0,5,0,4,0,6,0,2,0,3] [] Required := by
  refine priced 10002 [(147,p 0x64c5a8c98941728e622414834618830c2),(147,p 0x64c5a8c98941728e622414834518828c2),(147,p 0x64c5a8c98941528e622414834518828c2),(883,p 0x64c5a8b94941120e61e314824418820c2),(1764,p 0x5ad6)] ?_
  decide +kernel

theorem step13423 : Forces 13 101 8 [1,0,7,5,0,4,0,6,0,2,0,3] [] Required := by
  refine priced 10002 [(515,p 0x64c5a8c98941728e622414818a31a3082),(73,p 0x64c5a8c96941120e61a314814a3122082),(588,p 0x3262d454a4a0890730d14a4122082),(221,p 0x3262d44c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step13424 : Forces 13 101 8 [1,0,0,5,7,4,0,6,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c98941520e61072883906962882)] ?_
  decide +kernel

theorem step13425 : Forces 13 101 8 [1,0,0,5,0,4,7,6,0,2,0,3] [] Required := by
  refine priced 10002 [(323,p 0x64c5a8c98940c49c524c44829079a3082),(322,p 0x64c5a8c98940b49c524c4482906962882),(323,p 0x19316a2a52503462904922082),(645,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step13426 : Forces 13 101 8 [1,0,0,5,0,4,0,6,7,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step29288 : Forces 13 101 9 [1,0,0,5,0,4,0,6,0,2,7,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step29289 : Forces 13 101 9 [1,8,0,5,0,4,0,6,0,2,7,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step29290 : Forces 13 101 9 [1,0,8,5,0,4,0,6,0,2,7,3] [] Required := by
  refine priced 10001 [(109,p 0xc98941930e622414820a31a3082),(383,p 0xc98941524e622314818a3122082),(1011,p 0xa94941120e61a314814a3122082),(136,p 0x2241cc14a50e1882)] ?_
  decide +kernel

theorem step29291 : Forces 13 101 9 [1,0,0,5,8,4,0,6,0,2,7,3] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step29292 : Forces 13 101 9 [1,0,0,5,0,4,8,6,0,2,7,3] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step29293 : Forces 13 101 9 [1,0,0,5,0,4,0,6,8,2,7,3] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step13427 : Forces 13 101 8 [1,0,0,5,0,4,0,6,0,2,7,3] [] Required := by
  refine splitGap ?_ step29288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29289⟩, step29290⟩, True.intro⟩, step29291⟩, True.intro⟩, step29292⟩, True.intro⟩, step29293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6318 : Forces 13 101 7 [1,0,0,5,0,4,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step13421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13422⟩, step13423⟩, True.intro⟩, step13424⟩, True.intro⟩, step13425⟩, True.intro⟩, step13426⟩, True.intro⟩, step13427⟩, True.intro⟩
  decide +kernel

theorem step6319 : Forces 13 101 7 [1,0,0,5,0,4,0,0,6,2,0,3] [] Required := by
  refine priced 50 [(1,p 0xc98b50c5a4caa41cc3c72906962882),(3,p 0xc98b50c5a4caa41cc3c72905922082),(1,p 0xc98b50c5a4aa641cc3c72905922082),(1,p 0xc98b50c5a49a641cc3c62904922082),(1,p 0xc98b50c5a49a239cc3c62904922082),(2,p 0x14a50a1082)] ?_
  decide +kernel

theorem step6320 : Forces 13 101 7 [1,0,0,5,0,4,0,0,0,2,6,3] [] Required := by
  refine priced 10003 [(143,p 0x32cb261cc44829089a3082),(857,p 0x32ba241cc3c72905922082),(286,p 0x32aa241cc3c62905922082),(857,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step2461 : Forces 13 101 6 [1,0,0,5,0,4,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step6313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6314⟩, step6315⟩, True.intro⟩, step6316⟩, True.intro⟩, step6317⟩, step6318⟩, step6319⟩, True.intro⟩, step6320⟩, True.intro⟩
  decide +kernel

theorem step2462 : Forces 13 101 6 [1,0,0,0,5,4,0,0,0,2,0,3] [] Required := by
  refine priced 50 [(1,p 0x19316a32caa49cc20e51e69a3082),(1,p 0x19316a32caa41cc20e51e69a3082),(5,p 0x19316a2eaa241cc1ce51a48e1882),(1,p 0x19316a2a8a239cc1ce51638e1882),(1,p 0xc98b51544f1ce61638e1882),(1,p 0x5ad621080a1082)] ?_
  decide +kernel

theorem step2463 : Forces 13 101 6 [1,0,0,0,0,4,5,0,0,2,0,3] [] Required := by
  refine priced 10000 [(278,p 0x19316a32a94838941889e5922082),(833,p 0x19316a32a92838841879e4922082),(556,p 0x19316a2a890838841879648e1882),(277,p 0x19316a2a890838841869238e1882)] ?_
  decide +kernel

theorem step6321 : Forces 13 101 7 [1,0,0,0,0,4,0,5,0,2,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939889e5962882),(1,p 0x19316a324a504c839879a4922082),(1,p 0x19316a264a5044739869638e1882)] ?_
  decide +kernel

theorem step29294 : Forces 13 101 9 [1,6,0,0,0,4,0,5,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62304 : Forces 13 101 10 [1,6,8,0,0,4,0,5,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step62305 : Forces 13 101 10 [1,6,8,9,0,4,0,5,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step115081 : Forces 13 101 11 [1,6,8,0,9,4,0,5,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step115082 : Forces 13 101 11 [1,6,8,10,9,4,0,5,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step115083 : Forces 13 101 11 [1,6,8,0,9,4,10,5,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step115084 : Forces 13 101 11 [1,6,8,0,9,4,0,5,10,2,0,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step115085 : Forces 13 101 11 [1,6,8,0,9,4,0,5,0,2,10,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step62306 : Forces 13 101 10 [1,6,8,0,9,4,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step115081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115082⟩, True.intro⟩, True.intro⟩, step115083⟩, True.intro⟩, step115084⟩, True.intro⟩, step115085⟩, True.intro⟩
  decide +kernel

theorem step62307 : Forces 13 101 10 [1,6,8,0,0,4,9,5,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step62308 : Forces 13 101 10 [1,6,8,0,0,4,0,5,9,2,0,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step62309 : Forces 13 101 10 [1,6,8,0,0,4,0,5,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step29295 : Forces 13 101 9 [1,6,8,0,0,4,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step62304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62305⟩, step62306⟩, True.intro⟩, step62307⟩, True.intro⟩, step62308⟩, True.intro⟩, step62309⟩, True.intro⟩
  decide +kernel

theorem step62310 : Forces 13 101 10 [1,6,0,8,0,4,0,5,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62311 : Forces 13 101 10 [1,6,9,8,0,4,0,5,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step62312 : Forces 13 101 10 [1,6,0,8,9,4,0,5,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62313 : Forces 13 101 10 [1,6,0,8,0,4,9,5,0,2,0,3] [] Required := by
  refine priced 5000 [(263,p 0x3262d464c4a05a4e292622414834518828c2),(329,p 0xc98b51529281e314824418820c2),(66,p 0xc98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step62314 : Forces 13 101 10 [1,6,0,8,0,4,0,5,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115086 : Forces 13 101 11 [1,6,0,8,0,4,0,5,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115087 : Forces 13 101 11 [1,6,10,8,0,4,0,5,0,2,9,3] [] Required := by
  refine priced 10001 [(769,p 0x1729282241cc3462902946),(769,p 0x1529282241cc3462902946),(770,p 0xa94941120e61a2948),(384,p 0x41ce)] ?_
  decide +kernel

theorem step115088 : Forces 13 101 11 [1,6,0,8,10,4,0,5,0,2,9,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step115089 : Forces 13 101 11 [1,6,0,8,0,4,10,5,0,2,9,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step115090 : Forces 13 101 11 [1,6,0,8,0,4,0,5,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62315 : Forces 13 101 10 [1,6,0,8,0,4,0,5,0,2,9,3] [] Required := by
  refine splitGap ?_ step115086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115087⟩, True.intro⟩, step115088⟩, True.intro⟩, step115089⟩, True.intro⟩, step115090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29296 : Forces 13 101 9 [1,6,0,8,0,4,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step62310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62311⟩, True.intro⟩, step62312⟩, True.intro⟩, step62313⟩, True.intro⟩, step62314⟩, True.intro⟩, step62315⟩, True.intro⟩
  decide +kernel

theorem step62316 : Forces 13 101 10 [1,6,0,0,8,4,0,5,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step115091 : Forces 13 101 11 [1,6,9,0,8,4,0,5,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step115092 : Forces 13 101 11 [1,6,9,10,8,4,0,5,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step115093 : Forces 13 101 11 [1,6,9,0,8,4,10,5,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step115094 : Forces 13 101 11 [1,6,9,0,8,4,0,5,10,2,0,3] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step115095 : Forces 13 101 11 [1,6,9,0,8,4,0,5,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step62317 : Forces 13 101 10 [1,6,9,0,8,4,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step115091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115092⟩, True.intro⟩, True.intro⟩, step115093⟩, True.intro⟩, step115094⟩, True.intro⟩, step115095⟩, True.intro⟩
  decide +kernel

theorem step62318 : Forces 13 101 10 [1,6,0,9,8,4,0,5,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62319 : Forces 13 101 10 [1,6,0,0,8,4,9,5,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62320 : Forces 13 101 10 [1,6,0,0,8,4,0,5,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step62321 : Forces 13 101 10 [1,6,0,0,8,4,0,5,0,2,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step29297 : Forces 13 101 9 [1,6,0,0,8,4,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step62316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62317⟩, step62318⟩, True.intro⟩, True.intro⟩, step62319⟩, True.intro⟩, step62320⟩, True.intro⟩, step62321⟩, True.intro⟩
  decide +kernel

theorem step29298 : Forces 13 101 9 [1,6,0,0,0,4,8,5,0,2,0,3] [] Required := by
  refine priced 9999 [(333,p 0x64c5a8c98940c49c624c5513c618830c2),(84,p 0x19316a2a4a503cd24418820c2),(1250,p 0x19316a2a4a5034b24318818c2),(166,p 0x64c5a859218c6)] ?_
  decide +kernel

theorem step29299 : Forces 13 101 9 [1,6,0,0,0,4,0,5,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62322 : Forces 13 101 10 [1,6,0,0,0,4,0,5,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62323 : Forces 13 101 10 [1,6,9,0,0,4,0,5,0,2,8,3] [] Required := by
  refine priced 16 [(2,p 0xc94941120e61a58841842082102),(1,p 0x2a52504483986922106),(4,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step270625 : Forces 13 101 13 [1,6,0,9,0,4,0,5,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step270626 : Forces 13 101 13 [1,6,12,9,0,4,0,5,0,2,8,3] [] Required := by
  refine priced 10001 [(1667,p 0xb94941120e61a3148),(833,p 0x992941120e61a3148)] ?_
  decide +kernel

theorem step409174 : Forces 13 101 15 [1,6,0,9,12,4,0,5,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step409175 : Forces 13 101 15 [1,6,14,9,12,4,0,5,0,2,8,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step434378 : Forces 13 101 16 [1,6,0,9,12,4,14,5,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434379 : Forces 13 101 16 [1,6,15,9,12,4,14,5,0,2,8,3] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step434380 : Forces 13 101 16 [1,6,0,9,12,4,14,5,15,2,8,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step409176 : Forces 13 101 15 [1,6,0,9,12,4,14,5,0,2,8,3] [] Required := by
  refine splitGap ?_ step434378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409177 : Forces 13 101 15 [1,6,0,9,12,4,0,5,14,2,8,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step359149 : Forces 13 101 14 [1,6,0,9,12,4,0,5,0,2,8,3] [] Required := by
  refine splitGap ?_ step409174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409176⟩, True.intro⟩, step409177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270627 : Forces 13 101 13 [1,6,0,9,12,4,0,5,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359149
  decide +kernel

theorem step409178 : Forces 13 101 15 [1,6,0,9,0,4,12,5,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409179 : Forces 13 101 15 [1,6,14,9,0,4,12,5,0,2,8,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step434381 : Forces 13 101 16 [1,6,0,9,14,4,12,5,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434382 : Forces 13 101 16 [1,6,15,9,14,4,12,5,0,2,8,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step434383 : Forces 13 101 16 [1,6,0,9,14,4,12,5,15,2,8,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step409180 : Forces 13 101 15 [1,6,0,9,14,4,12,5,0,2,8,3] [] Required := by
  refine splitGap ?_ step434381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409181 : Forces 13 101 15 [1,6,0,9,0,4,12,5,14,2,8,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step359150 : Forces 13 101 14 [1,6,0,9,0,4,12,5,0,2,8,3] [] Required := by
  refine splitGap ?_ step409178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409179⟩, True.intro⟩, step409180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270628 : Forces 13 101 13 [1,6,0,9,0,4,12,5,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359150
  decide +kernel

theorem step270629 : Forces 13 101 13 [1,6,0,9,0,4,0,5,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182862 : Forces 13 101 12 [1,6,0,9,0,4,0,5,0,2,8,3] [] Required := by
  refine splitGap ?_ step270625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270626⟩, True.intro⟩, step270627⟩, True.intro⟩, step270628⟩, True.intro⟩, step270629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115096 : Forces 13 101 11 [1,6,0,9,0,4,0,5,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182862
  decide +kernel

theorem step62324 : Forces 13 101 10 [1,6,0,9,0,4,0,5,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115096
  decide +kernel

theorem step62325 : Forces 13 101 10 [1,6,0,0,9,4,0,5,0,2,8,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step62326 : Forces 13 101 10 [1,6,0,0,0,4,9,5,0,2,8,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step62327 : Forces 13 101 10 [1,6,0,0,0,4,0,5,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29300 : Forces 13 101 9 [1,6,0,0,0,4,0,5,0,2,8,3] [] Required := by
  refine splitGap ?_ step62322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62323⟩, step62324⟩, step62325⟩, True.intro⟩, step62326⟩, True.intro⟩, step62327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13428 : Forces 13 101 8 [1,6,0,0,0,4,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step29294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29295⟩, step29296⟩, step29297⟩, True.intro⟩, step29298⟩, True.intro⟩, step29299⟩, True.intro⟩, step29300⟩, True.intro⟩
  decide +kernel

theorem step6322 : Forces 13 101 7 [1,6,0,0,0,4,0,5,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step13428
  decide +kernel

theorem step6323 : Forces 13 101 7 [1,0,6,0,0,4,0,5,0,2,0,3] [] Required := by
  refine priced 10000 [(116,p 0xc98b51931282a51cc45118831a3082),(233,p 0xc98b51931282641cc44d1883162882),(232,p 0xc98b5192d282241cc44d1883122082),(698,p 0xc98b51529282241cc34b10830e1882),(698,p 0xc98b51525282241cc34b10830e1882)] ?_
  decide +kernel

theorem step13429 : Forces 13 101 8 [1,0,0,6,0,4,0,5,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step13430 : Forces 13 101 8 [1,7,0,6,0,4,0,5,0,2,0,3] [] Required := by
  refine priced 10002 [(147,p 0x64c5a8c98941728e622414834618830c2),(147,p 0x64c5a8c98941728e622414834518828c2),(147,p 0x64c5a8c98941528e622414834518828c2),(883,p 0x64c5a8b94941120e61e314824418820c2),(1764,p 0x5ad6)] ?_
  decide +kernel

theorem step13431 : Forces 13 101 8 [1,0,7,6,0,4,0,5,0,2,0,3] [] Required := by
  refine priced 10002 [(515,p 0x64c5a8c98941728e622414818a31a3082),(73,p 0x64c5a8c96941120e61a314814a3122082),(588,p 0x3262d454a4a0890730d14a4122082),(221,p 0x3262d44c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step13432 : Forces 13 101 8 [1,0,0,6,7,4,0,5,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c98941520e61072883906962882)] ?_
  decide +kernel

theorem step13433 : Forces 13 101 8 [1,0,0,6,0,4,7,5,0,2,0,3] [] Required := by
  refine priced 10002 [(323,p 0x64c5a8c98940c49c524c44829079a3082),(322,p 0x64c5a8c98940b49c524c4482906962882),(323,p 0x19316a2a52503462904922082),(645,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step13434 : Forces 13 101 8 [1,0,0,6,0,4,0,5,7,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step29301 : Forces 13 101 9 [1,0,0,6,0,4,0,5,0,2,7,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step29302 : Forces 13 101 9 [1,8,0,6,0,4,0,5,0,2,7,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step29303 : Forces 13 101 9 [1,0,8,6,0,4,0,5,0,2,7,3] [] Required := by
  refine priced 10001 [(109,p 0xc98941930e622414820a31a3082),(383,p 0xc98941524e622314818a3122082),(1011,p 0xa94941120e61a314814a3122082),(136,p 0x2241cc14a50e1882)] ?_
  decide +kernel

theorem step29304 : Forces 13 101 9 [1,0,0,6,8,4,0,5,0,2,7,3] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step29305 : Forces 13 101 9 [1,0,0,6,0,4,8,5,0,2,7,3] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step29306 : Forces 13 101 9 [1,0,0,6,0,4,0,5,8,2,7,3] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step13435 : Forces 13 101 8 [1,0,0,6,0,4,0,5,0,2,7,3] [] Required := by
  refine splitGap ?_ step29301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29302⟩, step29303⟩, True.intro⟩, step29304⟩, True.intro⟩, step29305⟩, True.intro⟩, step29306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6324 : Forces 13 101 7 [1,0,0,6,0,4,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step13429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13430⟩, step13431⟩, True.intro⟩, step13432⟩, True.intro⟩, step13433⟩, True.intro⟩, step13434⟩, True.intro⟩, step13435⟩, True.intro⟩
  decide +kernel

theorem step6325 : Forces 13 101 7 [1,0,0,0,6,4,0,5,0,2,0,3] [] Required := by
  refine priced 10006 [(455,p 0xc98b51931282a51cc20e52269a3082),(909,p 0xc98b51729282241cc1ce51a48e1882),(303,p 0x64c5a838a1082),(606,p 0xb5ac38a1082)] ?_
  decide +kernel

theorem step6326 : Forces 13 101 7 [1,0,0,0,0,4,6,5,0,2,0,3] [] Required := by
  refine priced 10003 [(401,p 0xc98b519312818938c498aa289e3882),(29,p 0xc98b519312816938a4988a25922082),(172,p 0x3262d454a4a079a4922082),(430,p 0x3262d454a4a069248e1882),(630,p 0x19316a1238a1082)] ?_
  decide +kernel

theorem step6327 : Forces 13 101 7 [1,0,0,0,0,4,0,5,6,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c939889e5962882),(1,p 0x64c5a862d24c839879a4922082),(1,p 0x3262d444739869638e1882)] ?_
  decide +kernel

theorem step6328 : Forces 13 101 7 [1,0,0,0,0,4,0,5,0,2,6,3] [] Required := by
  refine priced 10000 [(333,p 0x32625054939889e6922082),(667,p 0x32625044839889a5922082),(333,p 0x2a4a5044839869648e1882),(1334,p 0x739c59238a1082)] ?_
  decide +kernel

theorem step2464 : Forces 13 101 6 [1,0,0,0,0,4,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step6321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6322⟩, step6323⟩, step6324⟩, step6325⟩, True.intro⟩, step6326⟩, True.intro⟩, step6327⟩, True.intro⟩, step6328⟩, True.intro⟩
  decide +kernel

theorem step2465 : Forces 13 101 6 [1,0,0,0,0,4,0,0,5,2,0,3] [] Required := by
  refine priced 9999 [(241,p 0x19316a18b49954a39899e69a3082),(60,p 0x19316a18b49954939879a4922082),(301,p 0x19316a18b49554939879a4922082),(61,p 0x19316a18b4954c939879a4922082),(361,p 0x19316a18b4954c839879a4922082),(181,p 0x19316a18b4953c739879a48e1882),(361,p 0x19316a18b4933c739879a48e1882)] ?_
  decide +kernel

theorem step2466 : Forces 13 101 6 [1,0,0,0,0,4,0,0,0,2,5,3] [] Required := by
  refine priced 10002 [(238,p 0x6594c839889a6922082),(714,p 0x65744839879a5922082),(477,p 0x65544839879a48e1882),(238,p 0x113c739869238a1082),(952,p 0x113c739859238a1082)] ?_
  decide +kernel

theorem step2467 : Forces 13 101 6 [1,0,0,0,0,0,4,0,0,2,0,3] [5] Required := by
  refine priced 18 [(1,p 0x3262d465925072689e5962882),(1,p 0x3262d465325072279a4922082),(1,p 0x3262d44d321071e69638e1882)] ?_
  decide +kernel

end Pure13L101
