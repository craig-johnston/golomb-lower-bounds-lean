import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5049 : Forces 13 101 7 [1,0,0,0,2,0,0,5,0,4,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d320c51e5962882),(1,p 0x19316a324a504d11cc51a4922082),(1,p 0x19316a264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step26119 : Forces 13 101 9 [1,6,0,0,2,0,0,5,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step57316 : Forces 13 101 10 [1,6,8,0,2,0,0,5,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step57317 : Forces 13 101 10 [1,6,8,9,2,0,0,5,0,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step109448 : Forces 13 101 11 [1,6,8,0,2,9,0,5,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step109449 : Forces 13 101 11 [1,6,8,10,2,9,0,5,0,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step109450 : Forces 13 101 11 [1,6,8,0,2,9,10,5,0,4,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step109451 : Forces 13 101 11 [1,6,8,0,2,9,0,5,10,4,0,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step109452 : Forces 13 101 11 [1,6,8,0,2,9,0,5,0,4,10,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step57318 : Forces 13 101 10 [1,6,8,0,2,9,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step109448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109449⟩, True.intro⟩, True.intro⟩, step109450⟩, True.intro⟩, step109451⟩, True.intro⟩, step109452⟩, True.intro⟩
  decide +kernel

theorem step57319 : Forces 13 101 10 [1,6,8,0,2,0,9,5,0,4,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step57320 : Forces 13 101 10 [1,6,8,0,2,0,0,5,9,4,0,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step57321 : Forces 13 101 10 [1,6,8,0,2,0,0,5,0,4,9,3] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step26120 : Forces 13 101 9 [1,6,8,0,2,0,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step57316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57317⟩, True.intro⟩, step57318⟩, step57319⟩, True.intro⟩, step57320⟩, True.intro⟩, step57321⟩, True.intro⟩
  decide +kernel

theorem step26121 : Forces 13 101 9 [1,6,0,8,2,0,0,5,0,4,0,3] [] Required := by
  refine priced 10002 [(256,p 0x64c5a8c9894154c8314418834618830c2),(513,p 0x64c5a8c98941544831441882c518828c2),(257,p 0x64c5a8c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step57322 : Forces 13 101 10 [1,6,0,0,2,8,0,5,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step57323 : Forces 13 101 10 [1,6,9,0,2,8,0,5,0,4,0,3] [] Required := by
  refine priced 10003 [(455,p 0x3262d464c4a0a92730839478c41862083102),(227,p 0x3262d464c4a0a90730839468c41852082902),(909,p 0x3262d45494a088e73073942908),(909,p 0x5ad6)] ?_
  decide +kernel

theorem step57324 : Forces 13 101 10 [1,6,0,9,2,8,0,5,0,4,0,3] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a92730939439c834518828c2),(294,p 0x3262d464b4a0990730839439c82c518828c2),(294,p 0x19316a325a504c839841ca2c518828c2),(589,p 0x19316a2a4a5044739839ca1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step57325 : Forces 13 101 10 [1,6,0,0,2,8,9,5,0,4,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step57326 : Forces 13 101 10 [1,6,0,0,2,8,0,5,9,4,0,3] [] Required := by
  refine priced 10002 [(513,p 0x3262d4316918b41524e612728f34618830c2),(769,p 0x19316a16b4911ce60e728d1c318818c2),(256,p 0xc98b50f1ce60e728b1c318818c2),(257,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step176127 : Forces 13 101 12 [1,6,0,0,2,8,0,5,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step406430 : Forces 13 101 15 [1,6,11,0,2,8,0,5,0,4,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step406431 : Forces 13 101 15 [1,6,11,14,2,8,0,5,0,4,9,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step433185 : Forces 13 101 16 [1,6,11,0,2,8,14,5,0,4,9,3] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step433186 : Forces 13 101 16 [1,6,11,15,2,8,14,5,0,4,9,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step433187 : Forces 13 101 16 [1,6,11,0,2,8,14,5,15,4,9,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step406432 : Forces 13 101 15 [1,6,11,0,2,8,14,5,0,4,9,3] [] Required := by
  refine splitGap ?_ step433185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406433 : Forces 13 101 15 [1,6,11,0,2,8,0,5,14,4,9,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step354098 : Forces 13 101 14 [1,6,11,0,2,8,0,5,0,4,9,3] [] Required := by
  refine splitGap ?_ step406430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406431⟩, True.intro⟩, True.intro⟩, step406432⟩, True.intro⟩, step406433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264005 : Forces 13 101 13 [1,6,11,0,2,8,0,5,0,4,9,3] [] Required := by
  refine advance 9 11 ?_ step354098
  decide +kernel

theorem step176128 : Forces 13 101 12 [1,6,11,0,2,8,0,5,0,4,9,3] [] Required := by
  refine advance 10 12 ?_ step264005
  decide +kernel

theorem step176129 : Forces 13 101 12 [1,6,0,11,2,8,0,5,0,4,9,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step176130 : Forces 13 101 12 [1,6,0,0,2,8,11,5,0,4,9,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step176131 : Forces 13 101 12 [1,6,0,0,2,8,0,5,11,4,9,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step109453 : Forces 13 101 11 [1,6,0,0,2,8,0,5,0,4,9,3] [] Required := by
  refine splitGap ?_ step176127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176128⟩, step176129⟩, True.intro⟩, True.intro⟩, step176130⟩, True.intro⟩, step176131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57327 : Forces 13 101 10 [1,6,0,0,2,8,0,5,0,4,9,3] [] Required := by
  refine advance 4 6 ?_ step109453
  decide +kernel

theorem step26122 : Forces 13 101 9 [1,6,0,0,2,8,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step57322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57323⟩, step57324⟩, True.intro⟩, True.intro⟩, step57325⟩, True.intro⟩, step57326⟩, True.intro⟩, step57327⟩, True.intro⟩
  decide +kernel

theorem step57328 : Forces 13 101 10 [1,6,0,0,2,0,8,5,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109454 : Forces 13 101 11 [1,6,9,0,2,0,8,5,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step109455 : Forces 13 101 11 [1,6,9,10,2,0,8,5,0,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step109456 : Forces 13 101 11 [1,6,9,0,2,10,8,5,0,4,0,3] [] Required := by
  refine priced 10001 [(185,p 0x19316a326250312714930a49489041872083902),(93,p 0x19316a326250312714930a49488c41862083102),(185,p 0x19316a3262502d2714930a49488c41862083102),(1389,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step109457 : Forces 13 101 11 [1,6,9,0,2,0,8,5,10,4,0,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step109458 : Forces 13 101 11 [1,6,9,0,2,0,8,5,0,4,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step57329 : Forces 13 101 10 [1,6,9,0,2,0,8,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step109454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109455⟩, True.intro⟩, step109456⟩, True.intro⟩, True.intro⟩, step109457⟩, True.intro⟩, step109458⟩, True.intro⟩
  decide +kernel

theorem step57330 : Forces 13 101 10 [1,6,0,9,2,0,8,5,0,4,0,3] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step57331 : Forces 13 101 10 [1,6,0,0,2,9,8,5,0,4,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step57332 : Forces 13 101 10 [1,6,0,0,2,0,8,5,9,4,0,3] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step57333 : Forces 13 101 10 [1,6,0,0,2,0,8,5,0,4,9,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step26123 : Forces 13 101 9 [1,6,0,0,2,0,8,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step57328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57329⟩, step57330⟩, True.intro⟩, step57331⟩, True.intro⟩, True.intro⟩, step57332⟩, True.intro⟩, step57333⟩, True.intro⟩
  decide +kernel

theorem step26124 : Forces 13 101 9 [1,6,0,0,2,0,0,5,8,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step57334 : Forces 13 101 10 [1,6,0,0,2,0,0,5,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step57335 : Forces 13 101 10 [1,6,9,0,2,0,0,5,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step57336 : Forces 13 101 10 [1,6,0,9,2,0,0,5,0,4,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step57337 : Forces 13 101 10 [1,6,0,0,2,9,0,5,0,4,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step109459 : Forces 13 101 11 [1,6,0,0,2,0,9,5,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109460 : Forces 13 101 11 [1,6,10,0,2,0,9,5,0,4,8,3] [] Required := by
  refine priced 4 [(1,p 0x2a4a503463142908),(1,p 0x4a523463142908)] ?_
  decide +kernel

theorem step109461 : Forces 13 101 11 [1,6,0,10,2,0,9,5,0,4,8,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step109462 : Forces 13 101 11 [1,6,0,0,2,10,9,5,0,4,8,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step109463 : Forces 13 101 11 [1,6,0,0,2,0,9,5,10,4,8,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step57338 : Forces 13 101 10 [1,6,0,0,2,0,9,5,0,4,8,3] [] Required := by
  refine splitGap ?_ step109459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109460⟩, step109461⟩, True.intro⟩, step109462⟩, True.intro⟩, True.intro⟩, step109463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57339 : Forces 13 101 10 [1,6,0,0,2,0,0,5,9,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step26125 : Forces 13 101 9 [1,6,0,0,2,0,0,5,0,4,8,3] [] Required := by
  refine splitGap ?_ step57334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57335⟩, step57336⟩, True.intro⟩, step57337⟩, step57338⟩, True.intro⟩, step57339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11900 : Forces 13 101 8 [1,6,0,0,2,0,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step26119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26120⟩, step26121⟩, True.intro⟩, step26122⟩, step26123⟩, True.intro⟩, step26124⟩, True.intro⟩, step26125⟩, True.intro⟩
  decide +kernel

theorem step5050 : Forces 13 101 7 [1,6,0,0,2,0,0,5,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step11900
  decide +kernel

theorem step5051 : Forces 13 101 7 [1,0,6,0,2,0,0,5,0,4,0,3] [] Required := by
  refine priced 10001 [(96,p 0xc98b51931282a992628d1883162882),(769,p 0xc98b51931282a890628d1883162882),(193,p 0xc98b515252822890628b14830e1882),(577,p 0xc98b5094a489e318a10840e1882)] ?_
  decide +kernel

theorem step5052 : Forces 13 101 7 [1,0,0,6,2,0,0,5,0,4,0,3] [] Required := by
  refine priced 10003 [(526,p 0xc98b51931282a99062883106962882),(527,p 0xc98b5192d282689062873105962882)] ?_
  decide +kernel

theorem step5053 : Forces 13 101 7 [1,0,0,0,2,6,0,5,0,4,0,3] [] Required := by
  refine priced 9998 [(372,p 0xc98b51931283251cc28e52269a3082),(390,p 0xc98b51931282641cc20e51a6962882),(178,p 0xc98b51525282241cc20e51a58e1882),(248,p 0xc98b50739c38a1082),(479,p 0xc5ac38a1082),(17,p 0xb5ac38a1082),(479,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5054 : Forces 13 101 7 [1,0,0,0,2,0,6,5,0,4,0,3] [] Required := by
  refine priced 10003 [(854,p 0xc98b519312814939120c51e5962882),(122,p 0x64c5a8a94941120c51648e1882),(122,p 0x64c5a8a92941120c51648e1882),(122,p 0x64c5a8a92941120c51638e1882),(243,p 0x19316a12948f1cc51638e1882),(244,p 0x64b5a838a1082)] ?_
  decide +kernel

theorem step5055 : Forces 13 101 7 [1,0,0,0,2,0,0,5,6,4,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d320c51e5962882),(1,p 0x64c5a862d24d11cc51a4922082),(1,p 0x3262d444f18c51638e1882)] ?_
  decide +kernel

theorem step11901 : Forces 13 101 8 [1,0,0,0,2,0,0,5,0,4,6,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step176132 : Forces 13 101 12 [1,7,0,0,2,0,0,5,0,4,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step176133 : Forces 13 101 12 [1,7,11,0,2,0,0,5,0,4,6,3] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step176134 : Forces 13 101 12 [1,7,0,11,2,0,0,5,0,4,6,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step176135 : Forces 13 101 12 [1,7,0,0,2,11,0,5,0,4,6,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step264006 : Forces 13 101 13 [1,7,0,0,2,0,11,5,0,4,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step264007 : Forces 13 101 13 [1,7,12,0,2,0,11,5,0,4,6,3] [] Required := by
  refine priced 2 [(1,p 0x52523463142908)] ?_
  decide +kernel

theorem step264008 : Forces 13 101 13 [1,7,0,12,2,0,11,5,0,4,6,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step264009 : Forces 13 101 13 [1,7,0,0,2,12,11,5,0,4,6,3] [] Required := by
  refine priced 4 [(1,p 0xa92940b1c318818c2),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step264010 : Forces 13 101 13 [1,7,0,0,2,0,11,5,12,4,6,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step176136 : Forces 13 101 12 [1,7,0,0,2,0,11,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step264006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264007⟩, step264008⟩, True.intro⟩, step264009⟩, True.intro⟩, True.intro⟩, step264010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176137 : Forces 13 101 12 [1,7,0,0,2,0,0,5,11,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step109464 : Forces 13 101 11 [1,7,0,0,2,0,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step176132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176133⟩, step176134⟩, True.intro⟩, step176135⟩, step176136⟩, True.intro⟩, step176137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57340 : Forces 13 101 10 [1,7,0,0,2,0,0,5,0,4,6,3] [] Required := by
  refine advance 9 11 ?_ step109464
  decide +kernel

theorem step26126 : Forces 13 101 9 [1,7,0,0,2,0,0,5,0,4,6,3] [] Required := by
  refine advance 10 12 ?_ step57340
  decide +kernel

theorem step11902 : Forces 13 101 8 [1,7,0,0,2,0,0,5,0,4,6,3] [] Required := by
  refine advance 0 2 ?_ step26126
  decide +kernel

theorem step11903 : Forces 13 101 8 [1,0,7,0,2,0,0,5,0,4,6,3] [] Required := by
  refine priced 10 [(1,p 0x1931282a890628d1883162882),(1,p 0x44d18c50a1082)] ?_
  decide +kernel

theorem step11904 : Forces 13 101 8 [1,0,0,7,2,0,0,5,0,4,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11905 : Forces 13 101 8 [1,0,0,0,2,7,0,5,0,4,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step11906 : Forces 13 101 8 [1,0,0,0,2,0,7,5,0,4,6,3] [] Required := by
  refine priced 9998 [(714,p 0x19312818939324c5227962882),(238,p 0xf18c51638a1082),(1905,p 0x38a1082)] ?_
  decide +kernel

theorem step11907 : Forces 13 101 8 [1,0,0,0,2,0,0,5,7,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step5056 : Forces 13 101 7 [1,0,0,0,2,0,0,5,0,4,6,3] [] Required := by
  refine splitGap ?_ step11901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11902⟩, step11903⟩, step11904⟩, True.intro⟩, step11905⟩, step11906⟩, True.intro⟩, step11907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1856 : Forces 13 101 6 [1,0,0,0,2,0,0,5,0,4,0,3] [] Required := by
  refine splitGap ?_ step5049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5050⟩, step5051⟩, step5052⟩, True.intro⟩, step5053⟩, step5054⟩, True.intro⟩, step5055⟩, True.intro⟩, step5056⟩, True.intro⟩
  decide +kernel

theorem step1857 : Forces 13 101 6 [1,0,0,0,2,0,0,0,5,4,0,3] [] Required := by
  refine priced 5000 [(55,p 0x19316a18b4995d528c51e79e3882),(110,p 0x19316a18b4994d320c51e5962882),(604,p 0x19316a18b4954cf1cc51a58e1882)] ?_
  decide +kernel

theorem step5057 : Forces 13 101 7 [1,0,0,0,2,0,0,0,0,4,5,3] [6] Required := by
  refine priced 18 [(1,p 0x6594d320c51e5962882),(1,p 0x6534d11cc51a4922082),(1,p 0x4d344f18c51638e1882)] ?_
  decide +kernel

theorem step5058 : Forces 13 101 7 [1,6,0,0,2,0,0,0,0,4,5,3] [] Required := by
  refine priced 4 [(1,p 0x2a8a268c628b1c318818c2),(1,p 0x5513cd18c51618c6),(1,p 0x39ce)] ?_
  decide +kernel

theorem step5059 : Forces 13 101 7 [1,0,6,0,2,0,0,0,0,4,5,3] [] Required := by
  refine priced 10000 [(536,p 0x32caa890628d1883162882),(89,p 0x32aa288e628b14830e1882),(446,p 0x2e9a288e628b14830e1882),(179,p 0x2e9a278e628b14830e1882),(446,p 0x2a9a278e628b14830e1882),(268,p 0x4d144d18c50e1882)] ?_
  decide +kernel

theorem step5060 : Forces 13 101 7 [1,0,0,6,2,0,0,0,0,4,5,3] [] Required := by
  refine collision 3 5 10 12 8 ?_
  decide +kernel

theorem step5061 : Forces 13 101 7 [1,0,0,0,2,6,0,0,0,4,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step5062 : Forces 13 101 7 [1,0,0,0,2,0,6,0,0,4,5,3] [] Required := by
  refine priced 10000 [(833,p 0x32c94839120c51e5962882),(834,p 0x2a890838f1cc51638e1882)] ?_
  decide +kernel

theorem step5063 : Forces 13 101 7 [1,0,0,0,2,0,0,6,0,4,5,3] [] Required := by
  refine priced 10001 [(455,p 0x3262505d120c51e6962882),(454,p 0x32625055120c51a5962882),(455,p 0x4a5244d18c51638a1082),(909,p 0xf34631438a1082)] ?_
  decide +kernel

theorem step5064 : Forces 13 101 7 [1,0,0,0,2,0,0,0,6,4,5,3] [] Required := by
  refine priced 10002 [(75,p 0x1955320c51e6962882),(298,p 0x1955320c51e5962882),(75,p 0x194d320c51e5962882),(74,p 0x194d120c51e5962882),(299,p 0x194d120c51a5962882),(75,p 0x1545120c51a5961882),(149,p 0x1344f1cc51a38e1882),(373,p 0x1144f1cc51638e1882),(149,p 0x113cf18c51638e1882),(75,p 0x1ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step1858 : Forces 13 101 6 [1,0,0,0,2,0,0,0,0,4,5,3] [] Required := by
  refine splitGap ?_ step5057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5058⟩, step5059⟩, step5060⟩, True.intro⟩, step5061⟩, step5062⟩, step5063⟩, step5064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1859 : Forces 13 101 6 [1,0,0,0,2,0,0,0,0,0,4,3] [5] Required := by
  refine priced 18 [(1,p 0x196594d320c51e5962882),(1,p 0x196534d11cc51a4922082),(1,p 0x194d344f18c51638e1882)] ?_
  decide +kernel

theorem step26127 : Forces 13 101 9 [1,5,0,0,2,0,0,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step57341 : Forces 13 101 10 [1,5,8,0,2,0,0,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step57342 : Forces 13 101 10 [1,5,8,9,2,0,0,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step57343 : Forces 13 101 10 [1,5,8,0,2,9,0,0,0,0,4,3] [] Required := by
  refine priced 9998 [(769,p 0x32cae990730839478c41862083102),(3846,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step109465 : Forces 13 101 11 [1,5,8,0,2,0,9,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step109466 : Forces 13 101 11 [1,5,8,10,2,0,9,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step109467 : Forces 13 101 11 [1,5,8,0,2,10,9,0,0,0,4,3] [] Required := by
  refine priced 10000 [(909,p 0x19653250710830841478c41852082902),(4546,p 0xaa64210)] ?_
  decide +kernel

theorem step176138 : Forces 13 101 12 [1,5,8,0,2,0,9,10,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176139 : Forces 13 101 12 [1,5,8,11,2,0,9,10,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step176140 : Forces 13 101 12 [1,5,8,0,2,11,9,10,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step264011 : Forces 13 101 13 [1,5,8,0,2,0,9,10,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264012 : Forces 13 101 13 [1,5,8,12,2,0,9,10,11,0,4,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step264013 : Forces 13 101 13 [1,5,8,0,2,12,9,10,11,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step264014 : Forces 13 101 13 [1,5,8,0,2,0,9,10,11,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176141 : Forces 13 101 12 [1,5,8,0,2,0,9,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step264011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264012⟩, True.intro⟩, step264013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264015 : Forces 13 101 13 [1,5,8,0,2,0,9,10,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step264016 : Forces 13 101 13 [1,5,8,12,2,0,9,10,0,11,4,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step264017 : Forces 13 101 13 [1,5,8,0,2,12,9,10,0,11,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step444878 : Forces 13 101 17 [1,5,8,0,2,0,9,10,12,11,4,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444879 : Forces 13 101 17 [1,5,8,16,2,0,9,10,12,11,4,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step444880 : Forces 13 101 17 [1,5,8,0,2,16,9,10,12,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step433188 : Forces 13 101 16 [1,5,8,0,2,0,9,10,12,11,4,3] [] Required := by
  refine splitGap ?_ step444878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444879⟩, True.intro⟩, step444880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406434 : Forces 13 101 15 [1,5,8,0,2,0,9,10,12,11,4,3] [] Required := by
  refine advance 9 11 ?_ step433188
  decide +kernel

theorem step354099 : Forces 13 101 14 [1,5,8,0,2,0,9,10,12,11,4,3] [] Required := by
  refine advance 0 3 ?_ step406434
  decide +kernel

theorem step264018 : Forces 13 101 13 [1,5,8,0,2,0,9,10,12,11,4,3] [] Required := by
  refine advance 1 3 ?_ step354099
  decide +kernel

theorem step176142 : Forces 13 101 12 [1,5,8,0,2,0,9,10,0,11,4,3] [] Required := by
  refine splitGap ?_ step264015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264016⟩, True.intro⟩, step264017⟩, True.intro⟩, True.intro⟩, step264018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109468 : Forces 13 101 11 [1,5,8,0,2,0,9,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step176138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176139⟩, True.intro⟩, step176140⟩, True.intro⟩, True.intro⟩, step176141⟩, step176142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176143 : Forces 13 101 12 [1,5,8,0,2,0,9,0,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176144 : Forces 13 101 12 [1,5,8,11,2,0,9,0,10,0,4,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step176145 : Forces 13 101 12 [1,5,8,0,2,11,9,0,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step264019 : Forces 13 101 13 [1,5,8,0,2,0,9,11,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264020 : Forces 13 101 13 [1,5,8,12,2,0,9,11,10,0,4,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step264021 : Forces 13 101 13 [1,5,8,0,2,12,9,11,10,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step433189 : Forces 13 101 16 [1,5,8,0,2,0,9,11,10,12,4,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433190 : Forces 13 101 16 [1,5,8,15,2,0,9,11,10,12,4,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step433191 : Forces 13 101 16 [1,5,8,0,2,15,9,11,10,12,4,3] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step406435 : Forces 13 101 15 [1,5,8,0,2,0,9,11,10,12,4,3] [] Required := by
  refine splitGap ?_ step433189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433190⟩, True.intro⟩, step433191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354100 : Forces 13 101 14 [1,5,8,0,2,0,9,11,10,12,4,3] [] Required := by
  refine advance 0 3 ?_ step406435
  decide +kernel

theorem step264022 : Forces 13 101 13 [1,5,8,0,2,0,9,11,10,12,4,3] [] Required := by
  refine advance 1 3 ?_ step354100
  decide +kernel

theorem step176146 : Forces 13 101 12 [1,5,8,0,2,0,9,11,10,0,4,3] [] Required := by
  refine splitGap ?_ step264019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264020⟩, True.intro⟩, step264021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264023 : Forces 13 101 13 [1,5,8,0,2,0,9,0,10,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step264024 : Forces 13 101 13 [1,5,8,12,2,0,9,0,10,11,4,3] [] Required := by
  refine collision 0 5 8 12 28 ?_
  decide +kernel

theorem step264025 : Forces 13 101 13 [1,5,8,0,2,12,9,0,10,11,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step264026 : Forces 13 101 13 [1,5,8,0,2,0,9,12,10,11,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step176147 : Forces 13 101 12 [1,5,8,0,2,0,9,0,10,11,4,3] [] Required := by
  refine splitGap ?_ step264023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264024⟩, True.intro⟩, step264025⟩, True.intro⟩, step264026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109469 : Forces 13 101 11 [1,5,8,0,2,0,9,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step176143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176144⟩, True.intro⟩, step176145⟩, True.intro⟩, step176146⟩, True.intro⟩, step176147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109470 : Forces 13 101 11 [1,5,8,0,2,0,9,0,0,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step57344 : Forces 13 101 10 [1,5,8,0,2,0,9,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step109465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109466⟩, True.intro⟩, step109467⟩, True.intro⟩, step109468⟩, step109469⟩, step109470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109471 : Forces 13 101 11 [1,5,8,0,2,0,0,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step109472 : Forces 13 101 11 [1,5,8,10,2,0,0,9,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step109473 : Forces 13 101 11 [1,5,8,0,2,10,0,9,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1964a4a0990730839468c41852082902),(3,p 0x5494a439ce)] ?_
  decide +kernel

theorem step176148 : Forces 13 101 12 [1,5,8,0,2,0,10,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176149 : Forces 13 101 12 [1,5,8,11,2,0,10,9,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step176150 : Forces 13 101 12 [1,5,8,0,2,11,10,9,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step264027 : Forces 13 101 13 [1,5,8,0,2,0,10,9,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264028 : Forces 13 101 13 [1,5,8,12,2,0,10,9,11,0,4,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step264029 : Forces 13 101 13 [1,5,8,0,2,12,10,9,11,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step264030 : Forces 13 101 13 [1,5,8,0,2,0,10,9,11,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176151 : Forces 13 101 12 [1,5,8,0,2,0,10,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step264027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264028⟩, True.intro⟩, step264029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176152 : Forces 13 101 12 [1,5,8,0,2,0,10,9,0,11,4,3] [] Required := by
  refine priced 2 [(1,p 0x264a503463142908)] ?_
  decide +kernel

theorem step109474 : Forces 13 101 11 [1,5,8,0,2,0,10,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step176148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176149⟩, True.intro⟩, step176150⟩, True.intro⟩, True.intro⟩, step176151⟩, step176152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176153 : Forces 13 101 12 [1,5,8,0,2,0,0,9,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step176154 : Forces 13 101 12 [1,5,8,11,2,0,0,9,10,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step176155 : Forces 13 101 12 [1,5,8,0,2,11,0,9,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step264031 : Forces 13 101 13 [1,5,8,0,2,0,11,9,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264032 : Forces 13 101 13 [1,5,8,12,2,0,11,9,10,0,4,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step264033 : Forces 13 101 13 [1,5,8,0,2,12,11,9,10,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step264034 : Forces 13 101 13 [1,5,8,0,2,0,11,9,10,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step176156 : Forces 13 101 12 [1,5,8,0,2,0,11,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step264031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264032⟩, True.intro⟩, step264033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176157 : Forces 13 101 12 [1,5,8,0,2,0,0,9,10,11,4,3] [] Required := by
  refine priced 2 [(1,p 0xf3463142908)] ?_
  decide +kernel

theorem step109475 : Forces 13 101 11 [1,5,8,0,2,0,0,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step176153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176154⟩, True.intro⟩, step176155⟩, step176156⟩, True.intro⟩, True.intro⟩, step176157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109476 : Forces 13 101 11 [1,5,8,0,2,0,0,9,0,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step57345 : Forces 13 101 10 [1,5,8,0,2,0,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step109471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109472⟩, True.intro⟩, step109473⟩, step109474⟩, True.intro⟩, step109475⟩, step109476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109477 : Forces 13 101 11 [1,5,8,0,2,0,0,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step109478 : Forces 13 101 11 [1,5,8,10,2,0,0,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step109479 : Forces 13 101 11 [1,5,8,0,2,10,0,0,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1931492a990730839468c41852082902),(3,p 0x294a2239ce)] ?_
  decide +kernel

theorem step176158 : Forces 13 101 12 [1,5,8,0,2,0,10,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176159 : Forces 13 101 12 [1,5,8,11,2,0,10,0,9,0,4,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step176160 : Forces 13 101 12 [1,5,8,0,2,11,10,0,9,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step264035 : Forces 13 101 13 [1,5,8,0,2,0,10,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264036 : Forces 13 101 13 [1,5,8,12,2,0,10,11,9,0,4,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step264037 : Forces 13 101 13 [1,5,8,0,2,12,10,11,9,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step264038 : Forces 13 101 13 [1,5,8,0,2,0,10,11,9,12,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step176161 : Forces 13 101 12 [1,5,8,0,2,0,10,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step264035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264036⟩, True.intro⟩, step264037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264039 : Forces 13 101 13 [1,5,8,0,2,0,10,0,9,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step264040 : Forces 13 101 13 [1,5,8,12,2,0,10,0,9,11,4,3] [] Required := by
  refine collision 1 5 8 12 27 ?_
  decide +kernel

theorem step264041 : Forces 13 101 13 [1,5,8,0,2,12,10,0,9,11,4,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step264042 : Forces 13 101 13 [1,5,8,0,2,0,10,12,9,11,4,3] [] Required := by
  refine priced 2 [(1,p 0x3463142908)] ?_
  decide +kernel

theorem step176162 : Forces 13 101 12 [1,5,8,0,2,0,10,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step264039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264040⟩, True.intro⟩, step264041⟩, True.intro⟩, step264042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109480 : Forces 13 101 11 [1,5,8,0,2,0,10,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step176158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176159⟩, True.intro⟩, step176160⟩, True.intro⟩, step176161⟩, True.intro⟩, step176162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176163 : Forces 13 101 12 [1,5,8,0,2,0,0,10,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step176164 : Forces 13 101 12 [1,5,8,11,2,0,0,10,9,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step176165 : Forces 13 101 12 [1,5,8,0,2,11,0,10,9,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step264043 : Forces 13 101 13 [1,5,8,0,2,0,11,10,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264044 : Forces 13 101 13 [1,5,8,12,2,0,11,10,9,0,4,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step264045 : Forces 13 101 13 [1,5,8,0,2,12,11,10,9,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step264046 : Forces 13 101 13 [1,5,8,0,2,0,11,10,9,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step176166 : Forces 13 101 12 [1,5,8,0,2,0,11,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step264043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264044⟩, True.intro⟩, step264045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176167 : Forces 13 101 12 [1,5,8,0,2,0,0,10,9,11,4,3] [] Required := by
  refine priced 2 [(1,p 0xf3463142908)] ?_
  decide +kernel

theorem step109481 : Forces 13 101 11 [1,5,8,0,2,0,0,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step176163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176164⟩, True.intro⟩, step176165⟩, step176166⟩, True.intro⟩, True.intro⟩, step176167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109482 : Forces 13 101 11 [1,5,8,0,2,0,0,0,9,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step57346 : Forces 13 101 10 [1,5,8,0,2,0,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step109477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109478⟩, True.intro⟩, step109479⟩, step109480⟩, step109481⟩, True.intro⟩, step109482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57347 : Forces 13 101 10 [1,5,8,0,2,0,0,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step26128 : Forces 13 101 9 [1,5,8,0,2,0,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step57341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57342⟩, True.intro⟩, step57343⟩, step57344⟩, step57345⟩, step57346⟩, step57347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26129 : Forces 13 101 9 [1,5,0,8,2,0,0,0,0,0,4,3] [] Required := by
  refine priced 10000 [(1111,p 0x6595d344831439882c518828c2),(556,p 0x2a9a279a318a),(555,p 0x2a9a239ce)] ?_
  decide +kernel

end Pure13L101
