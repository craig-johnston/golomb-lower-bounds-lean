import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7491 : Forces 13 101 7 [1,0,0,0,3,5,0,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc20e51e5962882),(1,p 0x19316a329a641cc1ce51a4922082),(1,p 0xc98b5134d11ce61638e1882)] ?_
  decide +kernel

theorem step76924 : Forces 13 101 10 [1,6,0,0,3,5,0,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step136994 : Forces 13 101 11 [1,6,9,0,3,5,0,0,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step136995 : Forces 13 101 11 [1,6,9,10,3,5,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step136996 : Forces 13 101 11 [1,6,9,0,3,5,10,0,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step213646 : Forces 13 101 12 [1,6,9,0,3,5,0,10,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step213647 : Forces 13 101 12 [1,6,9,11,3,5,0,10,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step213648 : Forces 13 101 12 [1,6,9,0,3,5,11,10,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step213649 : Forces 13 101 12 [1,6,9,0,3,5,0,10,11,4,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step213650 : Forces 13 101 12 [1,6,9,0,3,5,0,10,0,4,11,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step136997 : Forces 13 101 11 [1,6,9,0,3,5,0,10,0,4,0,2] [] Required := by
  refine splitGap ?_ step213646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213647⟩, True.intro⟩, True.intro⟩, step213648⟩, True.intro⟩, step213649⟩, True.intro⟩, step213650⟩, True.intro⟩
  decide +kernel

theorem step136998 : Forces 13 101 11 [1,6,9,0,3,5,0,0,10,4,0,2] [] Required := by
  refine priced 10002 [(385,p 0x3262d4316932a94730a39478e41862083102),(1153,p 0xc98b50c5a4aa239cc1ce51a2106)] ?_
  decide +kernel

theorem step136999 : Forces 13 101 11 [1,6,9,0,3,5,0,0,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step76925 : Forces 13 101 10 [1,6,9,0,3,5,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step136994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136995⟩, True.intro⟩, True.intro⟩, step136996⟩, step136997⟩, step136998⟩, True.intro⟩, step136999⟩, True.intro⟩
  decide +kernel

theorem step76926 : Forces 13 101 10 [1,6,0,9,3,5,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8cb2a94730a39441c83c618830c2),(444,p 0x64c5a8cb2990730839439c834618830c2),(759,p 0x64c5a8aa278e730739418c6),(297,p 0x3262d454842018c6)] ?_
  decide +kernel

theorem step76927 : Forces 13 101 10 [1,6,0,0,3,5,9,0,0,4,0,2] [] Required := by
  refine priced 9999 [(147,p 0x64c5a8cb25a0e29061482913c718838c2),(147,p 0x64c5a8cb25a0e29061482913c618830c2),(147,p 0x64c5a8cb2520e29061482913c618830c2),(441,p 0x19316a2a990838d1c318818c2),(442,p 0x19316a2a990838b1c318818c2),(441,p 0x64c5a8a90840b1c318818c2)] ?_
  decide +kernel

theorem step137000 : Forces 13 101 11 [1,6,0,0,3,5,0,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step213651 : Forces 13 101 12 [1,6,10,0,3,5,0,9,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step213652 : Forces 13 101 12 [1,6,10,11,3,5,0,9,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step213653 : Forces 13 101 12 [1,6,10,0,3,5,11,9,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step213654 : Forces 13 101 12 [1,6,10,0,3,5,0,9,11,4,0,2] [] Required := by
  refine priced 28 [(2,p 0x19316a18b48c5a0a94730939478c41862083102),(1,p 0x64c5a888e73073942908)] ?_
  decide +kernel

theorem step213655 : Forces 13 101 12 [1,6,10,0,3,5,0,9,0,4,11,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137001 : Forces 13 101 11 [1,6,10,0,3,5,0,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step213651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213652⟩, True.intro⟩, True.intro⟩, step213653⟩, True.intro⟩, step213654⟩, True.intro⟩, step213655⟩, True.intro⟩
  decide +kernel

theorem step137002 : Forces 13 101 11 [1,6,0,10,3,5,0,9,0,4,0,2] [] Required := by
  refine priced 21 [(1,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step137003 : Forces 13 101 11 [1,6,0,0,3,5,10,9,0,4,0,2] [] Required := by
  refine priced 10008 [(75,p 0x3262d464c4a0624e29261492913c718838c2),(149,p 0x3262d464c4a0624e29261492913c618830c2),(75,p 0x3262d464c4a0524e29261492913c618830c2),(1791,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step137004 : Forces 13 101 11 [1,6,0,0,3,5,0,9,10,4,0,2] [] Required := by
  refine priced 9997 [(714,p 0x3262d4316918b41528e612728f34618830c2),(357,p 0x19316a16b4911ce60e728b1c318818c2),(358,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step213656 : Forces 13 101 12 [1,6,0,0,3,5,0,9,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step379013 : Forces 13 101 14 [1,6,11,0,3,5,0,9,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379014 : Forces 13 101 14 [1,6,11,13,3,5,0,9,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step379015 : Forces 13 101 14 [1,6,11,0,3,5,13,9,0,4,10,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step379016 : Forces 13 101 14 [1,6,11,0,3,5,0,9,13,4,10,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step306281 : Forces 13 101 13 [1,6,11,0,3,5,0,9,0,4,10,2] [] Required := by
  refine splitGap ?_ step379013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379014⟩, True.intro⟩, True.intro⟩, step379015⟩, True.intro⟩, step379016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213657 : Forces 13 101 12 [1,6,11,0,3,5,0,9,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step306281
  decide +kernel

theorem step213658 : Forces 13 101 12 [1,6,0,11,3,5,0,9,0,4,10,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step213659 : Forces 13 101 12 [1,6,0,0,3,5,11,9,0,4,10,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step213660 : Forces 13 101 12 [1,6,0,0,3,5,0,9,11,4,10,2] [] Required := by
  refine priced 10000 [(556,p 0x1120e610728d2c318818c2),(1111,p 0x111ce60e728d2c318818c2),(555,p 0x111ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step137005 : Forces 13 101 11 [1,6,0,0,3,5,0,9,0,4,10,2] [] Required := by
  refine splitGap ?_ step213656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213657⟩, step213658⟩, True.intro⟩, True.intro⟩, step213659⟩, True.intro⟩, step213660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76928 : Forces 13 101 10 [1,6,0,0,3,5,0,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step137000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137001⟩, step137002⟩, True.intro⟩, True.intro⟩, step137003⟩, True.intro⟩, step137004⟩, True.intro⟩, step137005⟩, True.intro⟩
  decide +kernel

theorem step76929 : Forces 13 101 10 [1,6,0,0,3,5,0,0,9,4,0,2] [] Required := by
  refine priced 9996 [(312,p 0x64c5a862d265528e614728f3c618830c2),(625,p 0x64c5a862d255120e60e728d2c318818c2),(1,p 0x64c5a862d255120e60e728d24318818c2),(624,p 0x64c5a862d25511ce60e728d24318818c2)] ?_
  decide +kernel

theorem step137006 : Forces 13 101 11 [1,6,0,0,3,5,0,0,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step137007 : Forces 13 101 11 [1,6,10,0,3,5,0,0,0,4,9,2] [] Required := by
  refine priced 10003 [(435,p 0xcae990730839478c41862083102),(2174,p 0xaa278e73073942908),(2174,p 0x264210),(2174,p 0x4210)] ?_
  decide +kernel

theorem step137008 : Forces 13 101 11 [1,6,0,10,3,5,0,0,0,4,9,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step137009 : Forces 13 101 11 [1,6,0,0,3,5,10,0,0,4,9,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step306282 : Forces 13 101 13 [1,6,0,0,3,5,0,10,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step306283 : Forces 13 101 13 [1,6,12,0,3,5,0,10,0,4,9,2] [] Required := by
  refine priced 9 [(1,p 0x5494a088e73073943108),(1,p 0xa4a478e73073942908),(2,p 0x14948739c2908)] ?_
  decide +kernel

theorem step306284 : Forces 13 101 13 [1,6,0,12,3,5,0,10,0,4,9,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step306285 : Forces 13 101 13 [1,6,0,0,3,5,12,10,0,4,9,2] [] Required := by
  refine priced 9999 [(833,p 0xc94940d1c318818c2),(2500,p 0x14948d1c318818c2)] ?_
  decide +kernel

theorem step306286 : Forces 13 101 13 [1,6,0,0,3,5,0,10,12,4,9,2] [] Required := by
  refine priced 4 [(1,p 0x111ce60e728d24318818c2)] ?_
  decide +kernel

theorem step213661 : Forces 13 101 12 [1,6,0,0,3,5,0,10,0,4,9,2] [] Required := by
  refine splitGap ?_ step306282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306283⟩, step306284⟩, True.intro⟩, True.intro⟩, step306285⟩, True.intro⟩, step306286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137010 : Forces 13 101 11 [1,6,0,0,3,5,0,10,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step213661
  decide +kernel

theorem step137011 : Forces 13 101 11 [1,6,0,0,3,5,0,0,10,4,9,2] [] Required := by
  refine priced 10000 [(2000,p 0x4d11ce60e728d1c318818c2),(1333,p 0x98e738b1c318818c2),(667,p 0x4c739c2908)] ?_
  decide +kernel

theorem step76930 : Forces 13 101 10 [1,6,0,0,3,5,0,0,0,4,9,2] [] Required := by
  refine splitGap ?_ step137006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137007⟩, step137008⟩, True.intro⟩, True.intro⟩, step137009⟩, step137010⟩, step137011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36368 : Forces 13 101 9 [1,6,0,0,3,5,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step76924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76925⟩, step76926⟩, True.intro⟩, True.intro⟩, step76927⟩, step76928⟩, step76929⟩, True.intro⟩, step76930⟩, True.intro⟩
  decide +kernel

theorem step16295 : Forces 13 101 8 [1,6,0,0,3,5,0,0,0,4,0,2] [] Required := by
  refine advance 4 6 ?_ step36368
  decide +kernel

theorem step7492 : Forces 13 101 7 [1,6,0,0,3,5,0,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step16295
  decide +kernel

theorem step16296 : Forces 13 101 8 [1,0,6,0,3,5,0,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step16297 : Forces 13 101 8 [1,7,6,0,3,5,0,0,0,4,0,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step16298 : Forces 13 101 8 [1,0,6,7,3,5,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step16299 : Forces 13 101 8 [1,0,6,0,3,5,7,0,0,4,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step16300 : Forces 13 101 8 [1,0,6,0,3,5,0,7,0,4,0,2] [] Required := by
  refine priced 10004 [(488,p 0x64c5a8c98941524e612728f18831a3082),(244,p 0x64c5a8c94941120e610728d14830e1882),(488,p 0x64c5a8b94941120e610728d14830e1882),(243,p 0x64c5a84a521ce70e1882),(610,p 0x316b0a1082)] ?_
  decide +kernel

theorem step16301 : Forces 13 101 8 [1,0,6,0,3,5,0,0,7,4,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step16302 : Forces 13 101 8 [1,0,6,0,3,5,0,0,0,4,7,2] [] Required := by
  refine priced 10002 [(299,p 0x1965320e610728d1883122082),(671,p 0x1955120e610728d1883122082),(448,p 0x1955120e610728d14830e1882),(597,p 0x1344f1ce60e1882)] ?_
  decide +kernel

theorem step7493 : Forces 13 101 7 [1,0,6,0,3,5,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step16296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16297⟩, True.intro⟩, step16298⟩, True.intro⟩, True.intro⟩, step16299⟩, step16300⟩, step16301⟩, True.intro⟩, step16302⟩, True.intro⟩
  decide +kernel

theorem step7494 : Forces 13 101 7 [1,0,0,6,3,5,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(433,p 0xc98b51965324e610728839069a3082),(34,p 0xc98b51965324e61072873905962882),(433,p 0xc98b51965320e61072873905962882),(300,p 0xc98b5154511ce60e728739048a1082),(400,p 0x3262d44d11ce70a1082)] ?_
  decide +kernel

theorem step7495 : Forces 13 101 7 [1,0,0,0,3,5,6,0,0,4,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step16303 : Forces 13 101 8 [1,0,0,0,3,5,0,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step16304 : Forces 13 101 8 [1,7,0,0,3,5,0,6,0,4,0,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step16305 : Forces 13 101 8 [1,0,7,0,3,5,0,6,0,4,0,2] [] Required := by
  refine priced 10004 [(488,p 0x64c5a8c98941524e612728f18831a3082),(244,p 0x64c5a8c94941120e610728d14830e1882),(488,p 0x64c5a8b94941120e610728d14830e1882),(243,p 0x64c5a84a521ce70e1882),(610,p 0x316b0a1082)] ?_
  decide +kernel

theorem step16306 : Forces 13 101 8 [1,0,0,7,3,5,0,6,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step16307 : Forces 13 101 8 [1,0,0,0,3,5,7,6,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a04a4e25261e5962882),(834,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step16308 : Forces 13 101 8 [1,0,0,0,3,5,0,6,7,4,0,2] [] Required := by
  refine priced 10002 [(75,p 0x64c5a862d231682a49cc20e51e6962882),(298,p 0x64c5a862d231682a49cc20e51e5962882),(75,p 0x64c5a862d231682649cc20e51e5962882),(74,p 0x64c5a862d231682641cc20e51e5962882),(299,p 0x64c5a862d231682641cc20e51a5962882),(75,p 0x3262d431692241cc20e51a5961882),(149,p 0x19316a2239cc1ce51a38e1882),(373,p 0x19316a2239cc1ce51638e1882),(149,p 0xc98b50f1ce61638e1882),(75,p 0x3262d41ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step16309 : Forces 13 101 8 [1,0,0,0,3,5,0,6,0,4,7,2] [] Required := by
  refine priced 9998 [(333,p 0x1931282641cc20e51a6962882),(1000,p 0x192d282241cc20e51a58e1882),(1667,p 0x1ce71238a1082)] ?_
  decide +kernel

theorem step7496 : Forces 13 101 7 [1,0,0,0,3,5,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step16303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16304⟩, step16305⟩, step16306⟩, True.intro⟩, True.intro⟩, step16307⟩, True.intro⟩, step16308⟩, True.intro⟩, step16309⟩, True.intro⟩
  decide +kernel

theorem step7497 : Forces 13 101 7 [1,0,0,0,3,5,0,0,6,4,0,2] [] Required := by
  refine priced 9999 [(63,p 0xc98b50c5a4cb259cc28e51e69a3082),(536,p 0xc98b50c5a4caa49cc24e51e69a3082),(63,p 0xc98b50c5a4caa49cc24e51e6962882),(221,p 0xc98b50c5a49a239cc1ce51a38e1882),(284,p 0xc98b50c5a499e39cc1ce51a38e1882),(221,p 0x19316a2678e730739438e1882),(300,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7498 : Forces 13 101 7 [1,0,0,0,3,5,0,0,0,4,6,2] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step2965 : Forces 13 101 6 [1,0,0,0,3,5,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step7491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7492⟩, step7493⟩, step7494⟩, True.intro⟩, True.intro⟩, step7495⟩, step7496⟩, step7497⟩, True.intro⟩, step7498⟩, True.intro⟩
  decide +kernel

end Pure13L101
