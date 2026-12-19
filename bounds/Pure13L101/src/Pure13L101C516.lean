import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6347 : Forces 13 101 7 [1,0,0,0,5,0,0,4,0,2,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d320c51e5962882),(1,p 0x19316a324a504d11cc51a4922082),(1,p 0x19316a264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step29383 : Forces 13 101 9 [1,6,0,0,5,0,0,4,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step29384 : Forces 13 101 9 [1,6,8,0,5,0,0,4,0,2,0,3] [] Required := by
  refine priced 10003 [(97,p 0x64c5a8c98941544831478c41852082902),(583,p 0x64c5a8c98941544831468c41852082902),(97,p 0x64c5a8c96941544831468c41852082902),(582,p 0x19316a2a52504511cc5162106),(389,p 0xc98b5113463142108)] ?_
  decide +kernel

theorem step29385 : Forces 13 101 9 [1,6,0,8,5,0,0,4,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step62502 : Forces 13 101 10 [1,6,0,0,5,8,0,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step115194 : Forces 13 101 11 [1,6,9,0,5,8,0,4,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step115195 : Forces 13 101 11 [1,6,9,10,5,8,0,4,0,2,0,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step115196 : Forces 13 101 11 [1,6,9,0,5,8,10,4,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d454a4a068a41842082102),(3,p 0xc98b5152928162106)] ?_
  decide +kernel

theorem step115197 : Forces 13 101 11 [1,6,9,0,5,8,0,4,10,2,0,3] [] Required := by
  refine collision 0 3 7 10 16 ?_
  decide +kernel

theorem step115198 : Forces 13 101 11 [1,6,9,0,5,8,0,4,0,2,10,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step62503 : Forces 13 101 10 [1,6,9,0,5,8,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step115194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115195⟩, True.intro⟩, True.intro⟩, step115196⟩, True.intro⟩, step115197⟩, True.intro⟩, step115198⟩, True.intro⟩
  decide +kernel

theorem step62504 : Forces 13 101 10 [1,6,0,9,5,8,0,4,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62505 : Forces 13 101 10 [1,6,0,0,5,8,9,4,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step62506 : Forces 13 101 10 [1,6,0,0,5,8,0,4,9,2,0,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step115199 : Forces 13 101 11 [1,6,0,0,5,8,0,4,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step115200 : Forces 13 101 11 [1,6,10,0,5,8,0,4,0,2,9,3] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0a90730839468c41852082902),(1667,p 0x12948839c2108)] ?_
  decide +kernel

theorem step115201 : Forces 13 101 11 [1,6,0,10,5,8,0,4,0,2,9,3] [] Required := by
  refine priced 10004 [(198,p 0x64c4a0a92730839441c83c618830c2),(495,p 0x64c4a0a92730839441c834518828c2),(198,p 0x64c4a0a90730839441c834518828c2),(50,p 0x1931282241cc34518828c2)] ?_
  decide +kernel

theorem step115202 : Forces 13 101 11 [1,6,0,0,5,8,10,4,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step115203 : Forces 13 101 11 [1,6,0,0,5,8,0,4,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62507 : Forces 13 101 10 [1,6,0,0,5,8,0,4,0,2,9,3] [] Required := by
  refine splitGap ?_ step115199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115200⟩, step115201⟩, True.intro⟩, True.intro⟩, step115202⟩, True.intro⟩, step115203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29386 : Forces 13 101 9 [1,6,0,0,5,8,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62503⟩, step62504⟩, True.intro⟩, True.intro⟩, step62505⟩, True.intro⟩, step62506⟩, True.intro⟩, step62507⟩, True.intro⟩
  decide +kernel

theorem step62508 : Forces 13 101 10 [1,6,0,0,5,0,8,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step62509 : Forces 13 101 10 [1,6,9,0,5,0,8,4,0,2,0,3] [] Required := by
  refine priced 10001 [(811,p 0x3262d464b4a0524e44831468a41852082902),(540,p 0x64c5a8a9494111cc5162106),(541,p 0x64c5a84a523c63142908)] ?_
  decide +kernel

theorem step62510 : Forces 13 101 10 [1,6,0,9,5,0,8,4,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step62511 : Forces 13 101 10 [1,6,0,0,5,9,8,4,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62512 : Forces 13 101 10 [1,6,0,0,5,0,8,4,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step62513 : Forces 13 101 10 [1,6,0,0,5,0,8,4,0,2,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step29387 : Forces 13 101 9 [1,6,0,0,5,0,8,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62509⟩, step62510⟩, True.intro⟩, step62511⟩, True.intro⟩, True.intro⟩, step62512⟩, True.intro⟩, step62513⟩, True.intro⟩
  decide +kernel

theorem step29388 : Forces 13 101 9 [1,6,0,0,5,0,0,4,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step62514 : Forces 13 101 10 [1,6,0,0,5,0,0,4,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step62515 : Forces 13 101 10 [1,6,9,0,5,0,0,4,0,2,8,3] [] Required := by
  refine priced 9998 [(833,p 0xc98941544831468c41852082902),(556,p 0xa9294113463142108),(1111,p 0x113463142108)] ?_
  decide +kernel

theorem step62516 : Forces 13 101 10 [1,6,0,9,5,0,0,4,0,2,8,3] [] Required := by
  refine priced 10000 [(333,p 0xc989415448314418834518828c2),(334,p 0xc989415448314398834518828c2),(333,p 0xc98941544831439882c518828c2),(333,p 0x44631818c6),(667,p 0x318c)] ?_
  decide +kernel

theorem step270669 : Forces 13 101 13 [1,6,0,0,5,9,0,4,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step434406 : Forces 13 101 16 [1,6,12,0,5,9,0,4,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step434407 : Forces 13 101 16 [1,6,12,15,5,9,0,4,0,2,8,3] [] Required := by
  refine priced 10 [(1,p 0x32625054839841ca)] ?_
  decide +kernel

theorem step434408 : Forces 13 101 16 [1,6,12,0,5,9,15,4,0,2,8,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step434409 : Forces 13 101 16 [1,6,12,0,5,9,0,4,15,2,8,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step409223 : Forces 13 101 15 [1,6,12,0,5,9,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step434406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434407⟩, True.intro⟩, True.intro⟩, step434408⟩, True.intro⟩, step434409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359177 : Forces 13 101 14 [1,6,12,0,5,9,0,4,0,2,8,3] [] Required := by
  refine advance 4 6 ?_ step409223
  decide +kernel

theorem step270670 : Forces 13 101 13 [1,6,12,0,5,9,0,4,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359177
  decide +kernel

theorem step270671 : Forces 13 101 13 [1,6,0,12,5,9,0,4,0,2,8,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839439c834518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step270672 : Forces 13 101 13 [1,6,0,0,5,9,12,4,0,2,8,3] [] Required := by
  refine priced 10006 [(455,p 0x326250312714931134518828c2),(909,p 0xa94940b1c318818c2),(2727,p 0x1218c6)] ?_
  decide +kernel

theorem step270673 : Forces 13 101 13 [1,6,0,0,5,9,0,4,12,2,8,3] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step182874 : Forces 13 101 12 [1,6,0,0,5,9,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step270669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270670⟩, step270671⟩, True.intro⟩, True.intro⟩, step270672⟩, True.intro⟩, step270673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115204 : Forces 13 101 11 [1,6,0,0,5,9,0,4,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182874
  decide +kernel

theorem step62517 : Forces 13 101 10 [1,6,0,0,5,9,0,4,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115204
  decide +kernel

theorem step62518 : Forces 13 101 10 [1,6,0,0,5,0,9,4,0,2,8,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step62519 : Forces 13 101 10 [1,6,0,0,5,0,0,4,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29389 : Forces 13 101 9 [1,6,0,0,5,0,0,4,0,2,8,3] [] Required := by
  refine splitGap ?_ step62514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62515⟩, step62516⟩, True.intro⟩, step62517⟩, step62518⟩, True.intro⟩, step62519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13461 : Forces 13 101 8 [1,6,0,0,5,0,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step29383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29384⟩, step29385⟩, True.intro⟩, step29386⟩, step29387⟩, True.intro⟩, step29388⟩, True.intro⟩, step29389⟩, True.intro⟩
  decide +kernel

theorem step6348 : Forces 13 101 7 [1,6,0,0,5,0,0,4,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step13461
  decide +kernel

theorem step6349 : Forces 13 101 7 [1,0,6,0,5,0,0,4,0,2,0,3] [] Required := by
  refine priced 10000 [(781,p 0xc98b51931282a890628d1883162882),(313,p 0xc98b51529282288e628b10830e1882),(312,p 0xc98b51525282288e628b10830e1882),(313,p 0x64c5a889a318a10840e1882)] ?_
  decide +kernel

theorem step6350 : Forces 13 101 7 [1,0,0,6,5,0,0,4,0,2,0,3] [] Required := by
  refine priced 42 [(1,p 0xc98b51931282e990628831079a3082),(1,p 0xc98b51931282e89062883106962882),(1,p 0xc98b51931282a89062883106962882),(1,p 0xc98b51931282689062873105962882)] ?_
  decide +kernel

theorem step13462 : Forces 13 101 8 [1,0,0,0,5,6,0,4,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step62520 : Forces 13 101 10 [1,7,0,0,5,6,0,4,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step62521 : Forces 13 101 10 [1,7,9,0,5,6,0,4,0,2,0,3] [] Required := by
  refine priced 10004 [(556,p 0x3262d464c4a0a90730839468c41852082902),(1111,p 0xc98b51529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step62522 : Forces 13 101 10 [1,7,0,9,5,6,0,4,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62523 : Forces 13 101 10 [1,7,0,0,5,6,9,4,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62524 : Forces 13 101 10 [1,7,0,0,5,6,0,4,9,2,0,3] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step62525 : Forces 13 101 10 [1,7,0,0,5,6,0,4,0,2,9,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step29390 : Forces 13 101 9 [1,7,0,0,5,6,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step62520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62521⟩, step62522⟩, True.intro⟩, True.intro⟩, step62523⟩, True.intro⟩, step62524⟩, True.intro⟩, step62525⟩, True.intro⟩
  decide +kernel

theorem step13463 : Forces 13 101 8 [1,7,0,0,5,6,0,4,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step29390
  decide +kernel

theorem step13464 : Forces 13 101 8 [1,0,7,0,5,6,0,4,0,2,0,3] [] Required := by
  refine priced 10001 [(862,p 0x64c5a8c98941520e610728d1883162882),(345,p 0x64c5a8a94941120e610728b10830e1882),(345,p 0x19316a2239cc10840e1882),(86,p 0x192d6a0a1082),(86,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step13465 : Forces 13 101 8 [1,0,0,7,5,6,0,4,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c98941520e61072883906962882)] ?_
  decide +kernel

theorem step13466 : Forces 13 101 8 [1,0,0,0,5,6,7,4,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step13467 : Forces 13 101 8 [1,0,0,0,5,6,0,4,7,2,0,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step13468 : Forces 13 101 8 [1,0,0,0,5,6,0,4,0,2,7,3] [] Required := by
  refine priced 10002 [(667,p 0x1931282a49cc20e5226962882),(222,p 0x1931282241cc20e51a58e1882),(222,p 0x1529282241cc20e51a48e1882),(1333,p 0x38a1082),(112,p 0xa1082)] ?_
  decide +kernel

theorem step6351 : Forces 13 101 7 [1,0,0,0,5,6,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step13462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13463⟩, step13464⟩, step13465⟩, True.intro⟩, True.intro⟩, step13466⟩, True.intro⟩, step13467⟩, True.intro⟩, step13468⟩, True.intro⟩
  decide +kernel

theorem step6352 : Forces 13 101 7 [1,0,0,0,5,0,6,4,0,2,0,3] [] Required := by
  refine priced 10000 [(833,p 0xc98b519312814939120c51e5962882),(417,p 0x64c5a8a9294111cc51638e1882),(417,p 0x19316a12948f18c51638e1882)] ?_
  decide +kernel

theorem step6353 : Forces 13 101 7 [1,0,0,0,5,0,0,4,6,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d320c51e5962882),(1,p 0x64c5a862d24d11cc51a4922082),(1,p 0x3262d444f18c51638e1882)] ?_
  decide +kernel

theorem step6354 : Forces 13 101 7 [1,0,0,0,5,0,0,4,0,2,6,3] [] Required := by
  refine priced 10003 [(417,p 0x32625055120c51a6962882),(208,p 0x32625055120c51a5962882),(417,p 0x3262504d120c51a5922082),(1041,p 0x44d18c51238a1082),(209,p 0x18c60a1082)] ?_
  decide +kernel

theorem step2480 : Forces 13 101 6 [1,0,0,0,5,0,0,4,0,2,0,3] [] Required := by
  refine splitGap ?_ step6347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6348⟩, step6349⟩, step6350⟩, True.intro⟩, step6351⟩, step6352⟩, True.intro⟩, step6353⟩, True.intro⟩, step6354⟩, True.intro⟩
  decide +kernel

end Pure13L101
