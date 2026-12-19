import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11892 : Forces 13 101 8 [1,5,0,0,2,0,0,0,0,4,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11893 : Forces 13 101 8 [1,5,7,0,2,0,0,0,0,4,0,3] [] Required := by
  refine priced 10002 [(811,p 0xc98b5195d544831468c41852082902),(540,p 0xc98b5154d13c73142908),(271,p 0xc98b5154513c63142908),(270,p 0xc98b5154513463142108)] ?_
  decide +kernel

theorem step11894 : Forces 13 101 8 [1,5,0,7,2,0,0,0,0,4,0,3] [] Required := by
  refine priced 9998 [(833,p 0xc98b519655448314418834518828c2),(139,p 0xc98b5194d13c731439882c518828c2),(417,p 0xc98b51344f34631418c6),(555,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step26091 : Forces 13 101 9 [1,5,0,0,2,7,0,0,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step26092 : Forces 13 101 9 [1,5,8,0,2,7,0,0,0,4,0,3] [] Required := by
  refine priced 10000 [(476,p 0x64c5a8cb2a92730939478c41862083102),(286,p 0x64c5a8caa990730839468c41852082902),(476,p 0x64c5a8aa688e73073942908),(857,p 0x64b5a89a239ce)] ?_
  decide +kernel

theorem step26093 : Forces 13 101 9 [1,5,0,8,2,7,0,0,0,4,0,3] [] Required := by
  refine priced 10000 [(294,p 0x64c5a8cb2a92730939439c834518828c2),(294,p 0x64c5a8cae990730839439c82c518828c2),(294,p 0x3262d46574c839841ca2c518828c2),(589,p 0x3262d455344739839ca1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step26094 : Forces 13 101 9 [1,5,0,0,2,7,8,0,0,4,0,3] [] Required := by
  refine priced 9998 [(376,p 0x64c5a8cb2620e29061482913c718838c2),(215,p 0x64c5a8caa4a0e210610828d1c318818c2),(189,p 0x19316a2a990838d1c318818c2),(295,p 0x19316a2a890838d1c318818c2),(188,p 0x19316a2a890838b1c318818c2),(377,p 0x64c5a8a90840b1c318818c2),(188,p 0x64c5a8990840b1c318818c2)] ?_
  decide +kernel

theorem step109419 : Forces 13 101 11 [1,5,0,0,2,7,0,8,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step109420 : Forces 13 101 11 [1,5,10,0,2,7,0,8,0,4,0,3] [] Required := by
  refine priced 10003 [(667,p 0x3262d464c4a0a92730939478c41862083102),(666,p 0x3262d45494a088e73073942908)] ?_
  decide +kernel

theorem step109421 : Forces 13 101 11 [1,5,0,10,2,7,0,8,0,4,0,3] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a92730939439c834518828c2),(294,p 0x3262d464b4a0990730839439c82c518828c2),(294,p 0x19316a325a504c839841ca2c518828c2),(589,p 0x19316a2a4a5044739839ca1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step109422 : Forces 13 101 11 [1,5,0,0,2,7,10,8,0,4,0,3] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e292614929134618830c2),(769,p 0x64c5a8a92940d24318818c2),(769,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step109423 : Forces 13 101 11 [1,5,0,0,2,7,0,8,10,4,0,3] [] Required := by
  refine priced 9999 [(128,p 0x3262d4316918b41928e614729134618830c2),(513,p 0x3262d4316918b41524e612728f34618830c2),(769,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step176115 : Forces 13 101 12 [1,5,0,0,2,7,0,8,0,4,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step176116 : Forces 13 101 12 [1,5,11,0,2,7,0,8,0,4,10,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step176117 : Forces 13 101 12 [1,5,0,11,2,7,0,8,0,4,10,3] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step176118 : Forces 13 101 12 [1,5,0,0,2,7,11,8,0,4,10,3] [] Required := by
  refine priced 10001 [(667,p 0x19292812938d1c318818c2),(2666,p 0x14948d1c318818c2)] ?_
  decide +kernel

theorem step176119 : Forces 13 101 12 [1,5,0,0,2,7,0,8,11,4,10,3] [] Required := by
  refine priced 3 [(1,p 0xf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step109424 : Forces 13 101 11 [1,5,0,0,2,7,0,8,0,4,10,3] [] Required := by
  refine splitGap ?_ step176115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176116⟩, step176117⟩, True.intro⟩, True.intro⟩, step176118⟩, True.intro⟩, step176119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57267 : Forces 13 101 10 [1,5,0,0,2,7,0,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step109419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109420⟩, step109421⟩, True.intro⟩, True.intro⟩, step109422⟩, True.intro⟩, step109423⟩, True.intro⟩, step109424⟩, True.intro⟩
  decide +kernel

theorem step26095 : Forces 13 101 9 [1,5,0,0,2,7,0,8,0,4,0,3] [] Required := by
  refine advance 4 6 ?_ step57267
  decide +kernel

theorem step26096 : Forces 13 101 9 [1,5,0,0,2,7,0,0,8,4,0,3] [] Required := by
  refine priced 9997 [(65,p 0x64c5a862d265528e614728f3c618830c2),(519,p 0x64c5a862d265524e612728f34618830c2),(390,p 0x64c5a862d25511ce60e728d1c318818c2),(65,p 0x64c5a862d25511ce60e728b1c318818c2),(519,p 0x64c5a85ad24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step26097 : Forces 13 101 9 [1,5,0,0,2,7,0,0,0,4,8,3] [] Required := by
  refine priced 20 [(3,p 0x174d11ce60e728d1c318818c2),(1,p 0x154511ce60e728d1c318818c2),(2,p 0x2a88e738b1c318818c2),(2,p 0x4d11ce71618c6),(5,p 0x4210)] ?_
  decide +kernel

theorem step11895 : Forces 13 101 8 [1,5,0,0,2,7,0,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step26091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26092⟩, step26093⟩, True.intro⟩, True.intro⟩, step26094⟩, step26095⟩, step26096⟩, True.intro⟩, step26097⟩, True.intro⟩
  decide +kernel

theorem step26098 : Forces 13 101 9 [1,5,0,0,2,0,7,0,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step26099 : Forces 13 101 9 [1,5,8,0,2,0,7,0,0,4,0,3] [] Required := by
  refine priced 11 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa6420e3c73142908)] ?_
  decide +kernel

theorem step26100 : Forces 13 101 9 [1,5,0,8,2,0,7,0,0,4,0,3] [] Required := by
  refine priced 10001 [(182,p 0x64c5a8cae520e448314398834518828c2),(727,p 0x64c5a8cae520e44831439882c518828c2),(182,p 0x64c5a8caa4a0e44831439882c518828c2),(545,p 0x18b59321081a318a)] ?_
  decide +kernel

theorem step26101 : Forces 13 101 9 [1,5,0,0,2,8,7,0,0,4,0,3] [] Required := by
  refine priced 9998 [(376,p 0x64c5a8cb2620e29061482913c718838c2),(215,p 0x64c5a8caa4a0e210610828d1c318818c2),(189,p 0x19316a2a990838d1c318818c2),(295,p 0x19316a2a890838d1c318818c2),(188,p 0x19316a2a890838b1c318818c2),(377,p 0x64c5a8a90840b1c318818c2),(188,p 0x64c5a8990840b1c318818c2)] ?_
  decide +kernel

theorem step57268 : Forces 13 101 10 [1,5,0,0,2,0,7,8,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step57269 : Forces 13 101 10 [1,5,9,0,2,0,7,8,0,4,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step57270 : Forces 13 101 10 [1,5,0,9,2,0,7,8,0,4,0,3] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step57271 : Forces 13 101 10 [1,5,0,0,2,9,7,8,0,4,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step57272 : Forces 13 101 10 [1,5,0,0,2,0,7,8,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step109425 : Forces 13 101 11 [1,5,0,0,2,0,7,8,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109426 : Forces 13 101 11 [1,5,10,0,2,0,7,8,0,4,9,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step109427 : Forces 13 101 11 [1,5,0,10,2,0,7,8,0,4,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step109428 : Forces 13 101 11 [1,5,0,0,2,10,7,8,0,4,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step109429 : Forces 13 101 11 [1,5,0,0,2,0,7,8,10,4,9,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step57273 : Forces 13 101 10 [1,5,0,0,2,0,7,8,0,4,9,3] [] Required := by
  refine splitGap ?_ step109425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109426⟩, step109427⟩, True.intro⟩, step109428⟩, True.intro⟩, True.intro⟩, step109429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26102 : Forces 13 101 9 [1,5,0,0,2,0,7,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step57268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57269⟩, step57270⟩, True.intro⟩, step57271⟩, True.intro⟩, True.intro⟩, step57272⟩, True.intro⟩, step57273⟩, True.intro⟩
  decide +kernel

theorem step26103 : Forces 13 101 9 [1,5,0,0,2,0,7,0,8,4,0,3] [] Required := by
  refine priced 13 [(1,p 0x64c5a862d25ca41c890628f34518828c2),(1,p 0x64c5a862d254841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step57274 : Forces 13 101 10 [1,5,0,0,2,0,7,0,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step57275 : Forces 13 101 10 [1,5,9,0,2,0,7,0,0,4,8,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step57276 : Forces 13 101 10 [1,5,0,9,2,0,7,0,0,4,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step57277 : Forces 13 101 10 [1,5,0,0,2,9,7,0,0,4,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step109430 : Forces 13 101 11 [1,5,0,0,2,0,7,9,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109431 : Forces 13 101 11 [1,5,10,0,2,0,7,9,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step109432 : Forces 13 101 11 [1,5,0,10,2,0,7,9,0,4,8,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step109433 : Forces 13 101 11 [1,5,0,0,2,10,7,9,0,4,8,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step109434 : Forces 13 101 11 [1,5,0,0,2,0,7,9,10,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step57278 : Forces 13 101 10 [1,5,0,0,2,0,7,9,0,4,8,3] [] Required := by
  refine splitGap ?_ step109430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109431⟩, step109432⟩, True.intro⟩, step109433⟩, True.intro⟩, True.intro⟩, step109434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57279 : Forces 13 101 10 [1,5,0,0,2,0,7,0,9,4,8,3] [] Required := by
  refine priced 10002 [(635,p 0x64a41c890628f2c518828c2),(159,p 0x54941c78e628d2c518828c2),(317,p 0x4c841c78e628d1c318818c2),(635,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step26104 : Forces 13 101 9 [1,5,0,0,2,0,7,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step57274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57275⟩, step57276⟩, True.intro⟩, step57277⟩, True.intro⟩, step57278⟩, step57279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11896 : Forces 13 101 8 [1,5,0,0,2,0,7,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step26098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26099⟩, step26100⟩, True.intro⟩, step26101⟩, True.intro⟩, step26102⟩, step26103⟩, True.intro⟩, step26104⟩, True.intro⟩
  decide +kernel

theorem step26105 : Forces 13 101 9 [1,5,0,0,2,0,0,7,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step57280 : Forces 13 101 10 [1,5,8,0,2,0,0,7,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step57281 : Forces 13 101 10 [1,5,8,9,2,0,0,7,0,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step57282 : Forces 13 101 10 [1,5,8,0,2,9,0,7,0,4,0,3] [] Required := by
  refine priced 9998 [(263,p 0x3262d464c4a0a90730839468c41852082902),(526,p 0x3262d464b4a0990730839468c41852082902),(1053,p 0x3262d45494a088e73073942908)] ?_
  decide +kernel

theorem step57283 : Forces 13 101 10 [1,5,8,0,2,0,9,7,0,4,0,3] [] Required := by
  refine priced 10000 [(286,p 0x3262d464b4a0524e44831468a41852082902),(571,p 0x3262d464a4a0524e44831468a41852082902),(572,p 0x19316a2a4a503c73142908),(571,p 0x64c5a852523c63142908)] ?_
  decide +kernel

theorem step57284 : Forces 13 101 10 [1,5,8,0,2,0,0,7,9,4,0,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step57285 : Forces 13 101 10 [1,5,8,0,2,0,0,7,0,4,9,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step26106 : Forces 13 101 9 [1,5,8,0,2,0,0,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step57280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57281⟩, True.intro⟩, step57282⟩, step57283⟩, True.intro⟩, step57284⟩, True.intro⟩, step57285⟩, True.intro⟩
  decide +kernel

theorem step26107 : Forces 13 101 9 [1,5,0,8,2,0,0,7,0,4,0,3] [] Required := by
  refine priced 10002 [(256,p 0x64c5a8c9894154c8314418834618830c2),(513,p 0x64c5a8c98941544831441882c518828c2),(257,p 0x64c5a8c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step57286 : Forces 13 101 10 [1,5,0,0,2,8,0,7,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step57287 : Forces 13 101 10 [1,5,9,0,2,8,0,7,0,4,0,3] [] Required := by
  refine priced 10003 [(455,p 0x3262d464c4a0a92730839478c41862083102),(227,p 0x3262d464c4a0a90730839468c41852082902),(909,p 0x3262d45494a088e73073942908),(909,p 0x5ad6)] ?_
  decide +kernel

theorem step57288 : Forces 13 101 10 [1,5,0,9,2,8,0,7,0,4,0,3] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a92730939439c834518828c2),(294,p 0x3262d464b4a0990730839439c82c518828c2),(294,p 0x19316a325a504c839841ca2c518828c2),(589,p 0x19316a2a4a5044739839ca1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step57289 : Forces 13 101 10 [1,5,0,0,2,8,9,7,0,4,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step57290 : Forces 13 101 10 [1,5,0,0,2,8,0,7,9,4,0,3] [] Required := by
  refine priced 10002 [(513,p 0x3262d4316918b41524e612728f34618830c2),(769,p 0x19316a16b4911ce60e728d1c318818c2),(256,p 0xc98b50f1ce60e728b1c318818c2),(257,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step176120 : Forces 13 101 12 [1,5,0,0,2,8,0,7,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step176121 : Forces 13 101 12 [1,5,11,0,2,8,0,7,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step176122 : Forces 13 101 12 [1,5,0,11,2,8,0,7,0,4,9,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step176123 : Forces 13 101 12 [1,5,0,0,2,8,11,7,0,4,9,3] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step176124 : Forces 13 101 12 [1,5,0,0,2,8,0,7,11,4,9,3] [] Required := by
  refine priced 10003 [(571,p 0x1320e610728d34518828c2),(858,p 0x1320e610728d2c318818c2)] ?_
  decide +kernel

theorem step109435 : Forces 13 101 11 [1,5,0,0,2,8,0,7,0,4,9,3] [] Required := by
  refine splitGap ?_ step176120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176121⟩, step176122⟩, True.intro⟩, True.intro⟩, step176123⟩, True.intro⟩, step176124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57291 : Forces 13 101 10 [1,5,0,0,2,8,0,7,0,4,9,3] [] Required := by
  refine advance 4 6 ?_ step109435
  decide +kernel

theorem step26108 : Forces 13 101 9 [1,5,0,0,2,8,0,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step57286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57287⟩, step57288⟩, True.intro⟩, True.intro⟩, step57289⟩, True.intro⟩, step57290⟩, True.intro⟩, step57291⟩, True.intro⟩
  decide +kernel

theorem step57292 : Forces 13 101 10 [1,5,0,0,2,0,8,7,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step57293 : Forces 13 101 10 [1,5,9,0,2,0,8,7,0,4,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step57294 : Forces 13 101 10 [1,5,0,9,2,0,8,7,0,4,0,3] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step57295 : Forces 13 101 10 [1,5,0,0,2,9,8,7,0,4,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step57296 : Forces 13 101 10 [1,5,0,0,2,0,8,7,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step109436 : Forces 13 101 11 [1,5,0,0,2,0,8,7,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109437 : Forces 13 101 11 [1,5,10,0,2,0,8,7,0,4,9,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step109438 : Forces 13 101 11 [1,5,0,10,2,0,8,7,0,4,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step109439 : Forces 13 101 11 [1,5,0,0,2,10,8,7,0,4,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step109440 : Forces 13 101 11 [1,5,0,0,2,0,8,7,10,4,9,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step57297 : Forces 13 101 10 [1,5,0,0,2,0,8,7,0,4,9,3] [] Required := by
  refine splitGap ?_ step109436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109437⟩, step109438⟩, True.intro⟩, step109439⟩, True.intro⟩, True.intro⟩, step109440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26109 : Forces 13 101 9 [1,5,0,0,2,0,8,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step57292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57293⟩, step57294⟩, True.intro⟩, step57295⟩, True.intro⟩, True.intro⟩, step57296⟩, True.intro⟩, step57297⟩, True.intro⟩
  decide +kernel

theorem step26110 : Forces 13 101 9 [1,5,0,0,2,0,0,7,8,4,0,3] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step57298 : Forces 13 101 10 [1,5,0,0,2,0,0,7,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step57299 : Forces 13 101 10 [1,5,9,0,2,0,0,7,0,4,8,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step57300 : Forces 13 101 10 [1,5,0,9,2,0,0,7,0,4,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step57301 : Forces 13 101 10 [1,5,0,0,2,9,0,7,0,4,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step109441 : Forces 13 101 11 [1,5,0,0,2,0,9,7,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109442 : Forces 13 101 11 [1,5,10,0,2,0,9,7,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step109443 : Forces 13 101 11 [1,5,0,10,2,0,9,7,0,4,8,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step109444 : Forces 13 101 11 [1,5,0,0,2,10,9,7,0,4,8,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step109445 : Forces 13 101 11 [1,5,0,0,2,0,9,7,10,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step57302 : Forces 13 101 10 [1,5,0,0,2,0,9,7,0,4,8,3] [] Required := by
  refine splitGap ?_ step109441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109442⟩, step109443⟩, True.intro⟩, step109444⟩, True.intro⟩, True.intro⟩, step109445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57303 : Forces 13 101 10 [1,5,0,0,2,0,0,7,9,4,8,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step26111 : Forces 13 101 9 [1,5,0,0,2,0,0,7,0,4,8,3] [] Required := by
  refine splitGap ?_ step57298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57299⟩, step57300⟩, True.intro⟩, step57301⟩, step57302⟩, True.intro⟩, step57303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11897 : Forces 13 101 8 [1,5,0,0,2,0,0,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step26105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26106⟩, step26107⟩, True.intro⟩, step26108⟩, step26109⟩, True.intro⟩, step26110⟩, True.intro⟩, step26111⟩, True.intro⟩
  decide +kernel

theorem step11898 : Forces 13 101 8 [1,5,0,0,2,0,0,0,7,4,0,3] [] Required := by
  refine priced 3334 [(52,p 0xc98b50c5a4caa992628f34618830c2),(52,p 0xc98b50c5a4caa992628f34518828c2),(417,p 0xc98b50c5a4aa678e628d2c318818c2)] ?_
  decide +kernel

theorem step26112 : Forces 13 101 9 [1,5,0,0,2,0,0,0,0,4,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step26113 : Forces 13 101 9 [1,5,8,0,2,0,0,0,0,4,7,3] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step26114 : Forces 13 101 9 [1,5,0,8,2,0,0,0,0,4,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step26115 : Forces 13 101 9 [1,5,0,0,2,8,0,0,0,4,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step57304 : Forces 13 101 10 [1,5,0,0,2,0,8,0,0,4,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step57305 : Forces 13 101 10 [1,5,9,0,2,0,8,0,0,4,7,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step57306 : Forces 13 101 10 [1,5,0,9,2,0,8,0,0,4,7,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step57307 : Forces 13 101 10 [1,5,0,0,2,9,8,0,0,4,7,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step263995 : Forces 13 101 13 [1,5,0,0,2,0,8,9,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step263996 : Forces 13 101 13 [1,5,12,0,2,0,8,9,0,4,7,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step263997 : Forces 13 101 13 [1,5,0,12,2,0,8,9,0,4,7,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step263998 : Forces 13 101 13 [1,5,0,0,2,12,8,9,0,4,7,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step263999 : Forces 13 101 13 [1,5,0,0,2,0,8,9,12,4,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step176125 : Forces 13 101 12 [1,5,0,0,2,0,8,9,0,4,7,3] [] Required := by
  refine splitGap ?_ step263995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263996⟩, step263997⟩, True.intro⟩, step263998⟩, True.intro⟩, True.intro⟩, step263999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109446 : Forces 13 101 11 [1,5,0,0,2,0,8,9,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step176125
  decide +kernel

theorem step57308 : Forces 13 101 10 [1,5,0,0,2,0,8,9,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step109446
  decide +kernel

theorem step57309 : Forces 13 101 10 [1,5,0,0,2,0,8,0,9,4,7,3] [] Required := by
  refine priced 10002 [(635,p 0x64a41c890628f2c518828c2),(159,p 0x54941c78e628d2c518828c2),(317,p 0x4c841c78e628d1c318818c2),(635,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step26116 : Forces 13 101 9 [1,5,0,0,2,0,8,0,0,4,7,3] [] Required := by
  refine splitGap ?_ step57304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57305⟩, step57306⟩, True.intro⟩, step57307⟩, True.intro⟩, step57308⟩, step57309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57310 : Forces 13 101 10 [1,5,0,0,2,0,0,8,0,4,7,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step57311 : Forces 13 101 10 [1,5,9,0,2,0,0,8,0,4,7,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step57312 : Forces 13 101 10 [1,5,0,9,2,0,0,8,0,4,7,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step57313 : Forces 13 101 10 [1,5,0,0,2,9,0,8,0,4,7,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step264000 : Forces 13 101 13 [1,5,0,0,2,0,9,8,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step264001 : Forces 13 101 13 [1,5,12,0,2,0,9,8,0,4,7,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step264002 : Forces 13 101 13 [1,5,0,12,2,0,9,8,0,4,7,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step264003 : Forces 13 101 13 [1,5,0,0,2,12,9,8,0,4,7,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step264004 : Forces 13 101 13 [1,5,0,0,2,0,9,8,12,4,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step176126 : Forces 13 101 12 [1,5,0,0,2,0,9,8,0,4,7,3] [] Required := by
  refine splitGap ?_ step264000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264001⟩, step264002⟩, True.intro⟩, step264003⟩, True.intro⟩, True.intro⟩, step264004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109447 : Forces 13 101 11 [1,5,0,0,2,0,9,8,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step176126
  decide +kernel

theorem step57314 : Forces 13 101 10 [1,5,0,0,2,0,9,8,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step109447
  decide +kernel

theorem step57315 : Forces 13 101 10 [1,5,0,0,2,0,0,8,9,4,7,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step26117 : Forces 13 101 9 [1,5,0,0,2,0,0,8,0,4,7,3] [] Required := by
  refine splitGap ?_ step57310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57311⟩, step57312⟩, True.intro⟩, step57313⟩, step57314⟩, True.intro⟩, step57315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26118 : Forces 13 101 9 [1,5,0,0,2,0,0,0,8,4,7,3] [] Required := by
  refine priced 10003 [(541,p 0xcaa890628f2c518828c2),(540,p 0xaa278e628d2c318818c2),(270,p 0x9a278e628d1c318818c2),(541,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11899 : Forces 13 101 8 [1,5,0,0,2,0,0,0,0,4,7,3] [] Required := by
  refine splitGap ?_ step26112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26113⟩, step26114⟩, True.intro⟩, step26115⟩, step26116⟩, step26117⟩, step26118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5048 : Forces 13 101 7 [1,5,0,0,2,0,0,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step11892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11893⟩, step11894⟩, True.intro⟩, step11895⟩, step11896⟩, step11897⟩, step11898⟩, True.intro⟩, step11899⟩, True.intro⟩
  decide +kernel

theorem step1851 : Forces 13 101 6 [1,5,0,0,2,0,0,0,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step5048
  decide +kernel

theorem step1852 : Forces 13 101 6 [1,0,5,0,2,0,0,0,0,4,0,3] [] Required := by
  refine priced 40 [(3,p 0x19316a32caa890628d1883162882),(2,p 0x19316a2a9a278e628b14830e1882),(2,p 0x64c5a8aa289e398a10840e1882)] ?_
  decide +kernel

theorem step1853 : Forces 13 101 6 [1,0,0,5,2,0,0,0,0,4,0,3] [] Required := by
  refine priced 9999 [(329,p 0x19316a32caa89062883106962882),(66,p 0x19316a32ca689062883105962882),(263,p 0x19316a32ca689062873105962882),(66,p 0x19316a32aa689062873105962882),(197,p 0x19316a32aa688e62873105962882),(197,p 0x19316a329a688e62873105922082),(724,p 0x18b59344f18c60a1082)] ?_
  decide +kernel

theorem step1854 : Forces 13 101 6 [1,0,0,0,2,5,0,0,0,4,0,3] [] Required := by
  refine priced 10000 [(119,p 0x19316a32caa49cc24e51e69a3082),(198,p 0x19316a32ca241cc20e51e69a3082),(1112,p 0x19316a32aa241cc20e51a58e1882),(158,p 0x19316a2a8a239cc1ce51638e1882),(159,p 0xb5ac38a1082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step1855 : Forces 13 101 6 [1,0,0,0,2,0,5,0,0,4,0,3] [] Required := by
  refine priced 10001 [(278,p 0x19316a32c98839120c51e5962882),(555,p 0x19316a32b94839120c51e5962882),(834,p 0x19316a2a890838f1cc51638e1882)] ?_
  decide +kernel

end Pure13L101
