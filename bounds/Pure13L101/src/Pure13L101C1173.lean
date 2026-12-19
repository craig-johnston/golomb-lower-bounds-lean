import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36279 : Forces 13 101 9 [1,5,7,0,3,0,0,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step36280 : Forces 13 101 9 [1,5,7,8,3,0,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step76783 : Forces 13 101 10 [1,5,7,0,3,8,0,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step76784 : Forces 13 101 10 [1,5,7,9,3,8,0,0,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76785 : Forces 13 101 10 [1,5,7,0,3,8,9,0,0,4,0,2] [] Required := by
  refine priced 10006 [(556,p 0x3262d4659290714830941478e41862083102),(1111,p 0xc98b51544841c2908),(555,p 0x316b264210)] ?_
  decide +kernel

theorem step136894 : Forces 13 101 11 [1,5,7,0,3,8,0,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step136895 : Forces 13 101 11 [1,5,7,10,3,8,0,9,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step136896 : Forces 13 101 11 [1,5,7,0,3,8,10,9,0,4,0,2] [] Required := by
  refine priced 2001 [(91,p 0x19316a326250292714930949488e41862083102),(250,p 0x3262d45494a02908),(68,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step136897 : Forces 13 101 11 [1,5,7,0,3,8,0,9,10,4,0,2] [] Required := by
  refine priced 10000 [(455,p 0x19316a18b48c5a0a92730939468c41862083102),(454,p 0x19316a18b48c5a0a92730839468c41852082902),(1364,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step136898 : Forces 13 101 11 [1,5,7,0,3,8,0,9,0,4,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step76786 : Forces 13 101 10 [1,5,7,0,3,8,0,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step136894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136895⟩, True.intro⟩, True.intro⟩, step136896⟩, True.intro⟩, step136897⟩, True.intro⟩, step136898⟩, True.intro⟩
  decide +kernel

theorem step76787 : Forces 13 101 10 [1,5,7,0,3,8,0,0,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step76788 : Forces 13 101 10 [1,5,7,0,3,8,0,0,0,4,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36281 : Forces 13 101 9 [1,5,7,0,3,8,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step76783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76784⟩, True.intro⟩, True.intro⟩, step76785⟩, step76786⟩, step76787⟩, True.intro⟩, step76788⟩, True.intro⟩
  decide +kernel

theorem step76789 : Forces 13 101 10 [1,5,7,0,3,0,8,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76790 : Forces 13 101 10 [1,5,7,9,3,0,8,0,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76791 : Forces 13 101 10 [1,5,7,0,3,9,8,0,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step136899 : Forces 13 101 11 [1,5,7,0,3,0,8,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136900 : Forces 13 101 11 [1,5,7,10,3,0,8,9,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step136901 : Forces 13 101 11 [1,5,7,0,3,10,8,9,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step136902 : Forces 13 101 11 [1,5,7,0,3,0,8,9,10,4,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step136903 : Forces 13 101 11 [1,5,7,0,3,0,8,9,0,4,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step76792 : Forces 13 101 10 [1,5,7,0,3,0,8,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step136899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136900⟩, True.intro⟩, step136901⟩, True.intro⟩, True.intro⟩, step136902⟩, True.intro⟩, step136903⟩, True.intro⟩
  decide +kernel

theorem step76793 : Forces 13 101 10 [1,5,7,0,3,0,8,0,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step76794 : Forces 13 101 10 [1,5,7,0,3,0,8,0,0,4,9,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step36282 : Forces 13 101 9 [1,5,7,0,3,0,8,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step76789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76790⟩, True.intro⟩, step76791⟩, True.intro⟩, step76792⟩, step76793⟩, True.intro⟩, step76794⟩, True.intro⟩
  decide +kernel

theorem step76795 : Forces 13 101 10 [1,5,7,0,3,0,0,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step76796 : Forces 13 101 10 [1,5,7,9,3,0,0,8,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76797 : Forces 13 101 10 [1,5,7,0,3,9,0,8,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step136904 : Forces 13 101 11 [1,5,7,0,3,0,9,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136905 : Forces 13 101 11 [1,5,7,10,3,0,9,8,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step136906 : Forces 13 101 11 [1,5,7,0,3,10,9,8,0,4,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step136907 : Forces 13 101 11 [1,5,7,0,3,0,9,8,10,4,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step136908 : Forces 13 101 11 [1,5,7,0,3,0,9,8,0,4,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step76798 : Forces 13 101 10 [1,5,7,0,3,0,9,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step136904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136905⟩, True.intro⟩, step136906⟩, True.intro⟩, True.intro⟩, step136907⟩, True.intro⟩, step136908⟩, True.intro⟩
  decide +kernel

theorem step76799 : Forces 13 101 10 [1,5,7,0,3,0,0,8,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step76800 : Forces 13 101 10 [1,5,7,0,3,0,0,8,0,4,9,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step36283 : Forces 13 101 9 [1,5,7,0,3,0,0,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step76795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76796⟩, True.intro⟩, step76797⟩, step76798⟩, True.intro⟩, step76799⟩, True.intro⟩, step76800⟩, True.intro⟩
  decide +kernel

theorem step36284 : Forces 13 101 9 [1,5,7,0,3,0,0,0,8,4,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step36285 : Forces 13 101 9 [1,5,7,0,3,0,0,0,0,4,8,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step16259 : Forces 13 101 8 [1,5,7,0,3,0,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step36279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36280⟩, True.intro⟩, step36281⟩, step36282⟩, step36283⟩, step36284⟩, True.intro⟩, step36285⟩, True.intro⟩
  decide +kernel

theorem step16260 : Forces 13 101 8 [1,5,0,7,3,0,0,0,0,4,0,2] [] Required := by
  refine priced 10003 [(400,p 0xc98b519655448314418834518828c2),(267,p 0xc98b51965544831439882c518828c2),(400,p 0xc98b51955344731439882c518828c2),(533,p 0x64c5a89a279a318a),(67,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step36286 : Forces 13 101 9 [1,5,0,0,3,7,0,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step76801 : Forces 13 101 10 [1,5,8,0,3,7,0,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step76802 : Forces 13 101 10 [1,5,8,9,3,7,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step76803 : Forces 13 101 10 [1,5,8,0,3,7,9,0,0,4,0,2] [] Required := by
  refine priced 10006 [(556,p 0x3262d4659290714830941478e41862083102),(1111,p 0xc98b51544841c2908),(555,p 0x316b264210)] ?_
  decide +kernel

theorem step213603 : Forces 13 101 12 [1,5,8,0,3,7,0,9,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step213604 : Forces 13 101 12 [1,5,8,11,3,7,0,9,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step213605 : Forces 13 101 12 [1,5,8,0,3,7,11,9,0,4,0,2] [] Required := by
  refine priced 10005 [(455,p 0x19316a326250292712930949488e41862083102),(1477,p 0x3262d45494a02908),(113,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step213606 : Forces 13 101 12 [1,5,8,0,3,7,0,9,11,4,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a0a92730939478c41862083102),(1539,p 0xc5ac39ce),(384,p 0x62d6)] ?_
  decide +kernel

theorem step213607 : Forces 13 101 12 [1,5,8,0,3,7,0,9,0,4,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step136909 : Forces 13 101 11 [1,5,8,0,3,7,0,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step213603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213604⟩, True.intro⟩, True.intro⟩, step213605⟩, True.intro⟩, step213606⟩, True.intro⟩, step213607⟩, True.intro⟩
  decide +kernel

theorem step76804 : Forces 13 101 10 [1,5,8,0,3,7,0,9,0,4,0,2] [] Required := by
  refine advance 4 6 ?_ step136909
  decide +kernel

theorem step76805 : Forces 13 101 10 [1,5,8,0,3,7,0,0,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step76806 : Forces 13 101 10 [1,5,8,0,3,7,0,0,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step36287 : Forces 13 101 9 [1,5,8,0,3,7,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step76801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76802⟩, True.intro⟩, True.intro⟩, step76803⟩, step76804⟩, step76805⟩, True.intro⟩, step76806⟩, True.intro⟩
  decide +kernel

theorem step36288 : Forces 13 101 9 [1,5,0,8,3,7,0,0,0,4,0,2] [] Required := by
  refine priced 13 [(1,p 0x64c5a8cb2a92730839441c834618830c2),(1,p 0x3262d45513c739818c6)] ?_
  decide +kernel

theorem step36289 : Forces 13 101 9 [1,5,0,0,3,7,8,0,0,4,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step76807 : Forces 13 101 10 [1,5,0,0,3,7,0,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step213608 : Forces 13 101 12 [1,5,9,0,3,7,0,8,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step213609 : Forces 13 101 12 [1,5,9,11,3,7,0,8,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213610 : Forces 13 101 12 [1,5,9,0,3,7,11,8,0,4,0,2] [] Required := by
  refine priced 10005 [(455,p 0x19316a326250292712930949488e41862083102),(1477,p 0x3262d45494a02908),(113,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step213611 : Forces 13 101 12 [1,5,9,0,3,7,0,8,11,4,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step213612 : Forces 13 101 12 [1,5,9,0,3,7,0,8,0,4,11,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step136910 : Forces 13 101 11 [1,5,9,0,3,7,0,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step213608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213609⟩, True.intro⟩, True.intro⟩, step213610⟩, True.intro⟩, step213611⟩, True.intro⟩, step213612⟩, True.intro⟩
  decide +kernel

theorem step76808 : Forces 13 101 10 [1,5,9,0,3,7,0,8,0,4,0,2] [] Required := by
  refine advance 4 6 ?_ step136910
  decide +kernel

theorem step76809 : Forces 13 101 10 [1,5,0,9,3,7,0,8,0,4,0,2] [] Required := by
  refine priced 84 [(2,p 0x3262d464c4a0c94730a39449c834618830c2),(5,p 0x3262d464c4a0a90730839441c834618830c2)] ?_
  decide +kernel

theorem step76810 : Forces 13 101 10 [1,5,0,0,3,7,9,8,0,4,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76811 : Forces 13 101 10 [1,5,0,0,3,7,0,8,9,4,0,2] [] Required := by
  refine priced 10001 [(588,p 0x3262d4316918b41528e612728f34618830c2),(654,p 0x19316a18b4911ce60e728d1c318818c2),(65,p 0x3262d42d690e738b1c318818c2),(262,p 0x19316a0e73891c318818c2)] ?_
  decide +kernel

theorem step306262 : Forces 13 101 13 [1,5,0,0,3,7,0,8,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step419421 : Forces 13 101 15 [1,5,12,0,3,7,0,8,0,4,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step419422 : Forces 13 101 15 [1,5,12,14,3,7,0,8,0,4,9,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step419423 : Forces 13 101 15 [1,5,12,0,3,7,14,8,0,4,9,2] [] Required := by
  refine priced 2 [(1,p 0xa4a42908)] ?_
  decide +kernel

theorem step419424 : Forces 13 101 15 [1,5,12,0,3,7,0,8,14,4,9,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step379009 : Forces 13 101 14 [1,5,12,0,3,7,0,8,0,4,9,2] [] Required := by
  refine splitGap ?_ step419421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419422⟩, True.intro⟩, True.intro⟩, step419423⟩, True.intro⟩, step419424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306263 : Forces 13 101 13 [1,5,12,0,3,7,0,8,0,4,9,2] [] Required := by
  refine advance 9 11 ?_ step379009
  decide +kernel

theorem step306264 : Forces 13 101 13 [1,5,0,12,3,7,0,8,0,4,9,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step306265 : Forces 13 101 13 [1,5,0,0,3,7,12,8,0,4,9,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step306266 : Forces 13 101 13 [1,5,0,0,3,7,0,8,12,4,9,2] [] Required := by
  refine priced 10 [(2,p 0x111ce60e728d1c318818c2),(1,p 0xe738b1c318818c2),(1,p 0x1ce71618c6)] ?_
  decide +kernel

theorem step213613 : Forces 13 101 12 [1,5,0,0,3,7,0,8,0,4,9,2] [] Required := by
  refine splitGap ?_ step306262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306263⟩, step306264⟩, True.intro⟩, True.intro⟩, step306265⟩, True.intro⟩, step306266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136911 : Forces 13 101 11 [1,5,0,0,3,7,0,8,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step213613
  decide +kernel

theorem step76812 : Forces 13 101 10 [1,5,0,0,3,7,0,8,0,4,9,2] [] Required := by
  refine advance 4 6 ?_ step136911
  decide +kernel

theorem step36290 : Forces 13 101 9 [1,5,0,0,3,7,0,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step76807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76808⟩, step76809⟩, True.intro⟩, True.intro⟩, step76810⟩, True.intro⟩, step76811⟩, True.intro⟩, step76812⟩, True.intro⟩
  decide +kernel

theorem step36291 : Forces 13 101 9 [1,5,0,0,3,7,0,0,8,4,0,2] [] Required := by
  refine priced 10002 [(588,p 0x64c5a862d265528e612728f34618830c2),(294,p 0x64c5a862d25511ce60e728d24318818c2),(589,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step36292 : Forces 13 101 9 [1,5,0,0,3,7,0,0,0,4,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16261 : Forces 13 101 8 [1,5,0,0,3,7,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step36286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36287⟩, step36288⟩, True.intro⟩, True.intro⟩, step36289⟩, step36290⟩, step36291⟩, True.intro⟩, step36292⟩, True.intro⟩
  decide +kernel

theorem step36293 : Forces 13 101 9 [1,5,0,0,3,0,7,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76813 : Forces 13 101 10 [1,5,8,0,3,0,7,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76814 : Forces 13 101 10 [1,5,8,9,3,0,7,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step76815 : Forces 13 101 10 [1,5,8,0,3,9,7,0,0,4,0,2] [] Required := by
  refine priced 10006 [(556,p 0x3262d4659290714830941478e41862083102),(1111,p 0xc98b51544841c2908),(555,p 0x316b264210)] ?_
  decide +kernel

theorem step136912 : Forces 13 101 11 [1,5,8,0,3,0,7,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136913 : Forces 13 101 11 [1,5,8,10,3,0,7,9,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136914 : Forces 13 101 11 [1,5,8,0,3,10,7,9,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step136915 : Forces 13 101 11 [1,5,8,0,3,0,7,9,10,4,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step136916 : Forces 13 101 11 [1,5,8,0,3,0,7,9,0,4,10,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step76816 : Forces 13 101 10 [1,5,8,0,3,0,7,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step136912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136913⟩, True.intro⟩, step136914⟩, True.intro⟩, True.intro⟩, step136915⟩, True.intro⟩, step136916⟩, True.intro⟩
  decide +kernel

theorem step76817 : Forces 13 101 10 [1,5,8,0,3,0,7,0,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step76818 : Forces 13 101 10 [1,5,8,0,3,0,7,0,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step36294 : Forces 13 101 9 [1,5,8,0,3,0,7,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step76813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76814⟩, True.intro⟩, step76815⟩, True.intro⟩, step76816⟩, step76817⟩, True.intro⟩, step76818⟩, True.intro⟩
  decide +kernel

theorem step36295 : Forces 13 101 9 [1,5,0,8,3,0,7,0,0,4,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8cb2520e44831439882c518828c2),(833,p 0x64c5a8caa520e44831439882c518828c2),(556,p 0xc98b51321081a318a)] ?_
  decide +kernel

theorem step36296 : Forces 13 101 9 [1,5,0,0,3,8,7,0,0,4,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step76819 : Forces 13 101 10 [1,5,0,0,3,0,7,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step76820 : Forces 13 101 10 [1,5,9,0,3,0,7,8,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step76821 : Forces 13 101 10 [1,5,0,9,3,0,7,8,0,4,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2),(1,p 0x62d6)] ?_
  decide +kernel

theorem step76822 : Forces 13 101 10 [1,5,0,0,3,9,7,8,0,4,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76823 : Forces 13 101 10 [1,5,0,0,3,0,7,8,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step76824 : Forces 13 101 10 [1,5,0,0,3,0,7,8,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step36297 : Forces 13 101 9 [1,5,0,0,3,0,7,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step76819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76820⟩, step76821⟩, True.intro⟩, step76822⟩, True.intro⟩, True.intro⟩, step76823⟩, True.intro⟩, step76824⟩, True.intro⟩
  decide +kernel

theorem step76825 : Forces 13 101 10 [1,5,0,0,3,0,7,0,8,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step136917 : Forces 13 101 11 [1,5,9,0,3,0,7,0,8,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136918 : Forces 13 101 11 [1,5,9,10,3,0,7,0,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step136919 : Forces 13 101 11 [1,5,9,0,3,10,7,0,8,4,0,2] [] Required := by
  refine priced 10000 [(119,p 0x19316a18b499290714830941478e41862083102),(476,p 0x19316a18b495290710830841478c41852082902),(1548,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step136920 : Forces 13 101 11 [1,5,9,0,3,0,7,10,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step136921 : Forces 13 101 11 [1,5,9,0,3,0,7,0,8,4,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step76826 : Forces 13 101 10 [1,5,9,0,3,0,7,0,8,4,0,2] [] Required := by
  refine splitGap ?_ step136917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136918⟩, True.intro⟩, step136919⟩, True.intro⟩, step136920⟩, True.intro⟩, True.intro⟩, step136921⟩, True.intro⟩
  decide +kernel

theorem step76827 : Forces 13 101 10 [1,5,0,9,3,0,7,0,8,4,0,2] [] Required := by
  refine collision 3 5 8 10 12 ?_
  decide +kernel

theorem step76828 : Forces 13 101 10 [1,5,0,0,3,9,7,0,8,4,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step76829 : Forces 13 101 10 [1,5,0,0,3,0,7,9,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step76830 : Forces 13 101 10 [1,5,0,0,3,0,7,0,8,4,9,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d2c318818c2)] ?_
  decide +kernel

theorem step36298 : Forces 13 101 9 [1,5,0,0,3,0,7,0,8,4,0,2] [] Required := by
  refine splitGap ?_ step76825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76826⟩, step76827⟩, True.intro⟩, step76828⟩, True.intro⟩, step76829⟩, True.intro⟩, True.intro⟩, step76830⟩, True.intro⟩
  decide +kernel

theorem step76831 : Forces 13 101 10 [1,5,0,0,3,0,7,0,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76832 : Forces 13 101 10 [1,5,9,0,3,0,7,0,0,4,8,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step76833 : Forces 13 101 10 [1,5,0,9,3,0,7,0,0,4,8,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step76834 : Forces 13 101 10 [1,5,0,0,3,9,7,0,0,4,8,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step213614 : Forces 13 101 12 [1,5,0,0,3,0,7,9,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213615 : Forces 13 101 12 [1,5,11,0,3,0,7,9,0,4,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step213616 : Forces 13 101 12 [1,5,0,11,3,0,7,9,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step213617 : Forces 13 101 12 [1,5,0,0,3,11,7,9,0,4,8,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step213618 : Forces 13 101 12 [1,5,0,0,3,0,7,9,11,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step136922 : Forces 13 101 11 [1,5,0,0,3,0,7,9,0,4,8,2] [] Required := by
  refine splitGap ?_ step213614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213615⟩, step213616⟩, True.intro⟩, step213617⟩, True.intro⟩, True.intro⟩, step213618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76835 : Forces 13 101 10 [1,5,0,0,3,0,7,9,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step136922
  decide +kernel

theorem step76836 : Forces 13 101 10 [1,5,0,0,3,0,7,0,9,4,8,2] [] Required := by
  refine priced 16 [(1,p 0x64a41c890628f2c518828c2),(1,p 0x4c841c78e628b24318818c2),(1,p 0x4c841c78e628b1c318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step36299 : Forces 13 101 9 [1,5,0,0,3,0,7,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step76831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76832⟩, step76833⟩, True.intro⟩, step76834⟩, True.intro⟩, step76835⟩, step76836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16262 : Forces 13 101 8 [1,5,0,0,3,0,7,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step36293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36294⟩, step36295⟩, True.intro⟩, step36296⟩, True.intro⟩, step36297⟩, step36298⟩, True.intro⟩, step36299⟩, True.intro⟩
  decide +kernel

theorem step36300 : Forces 13 101 9 [1,5,0,0,3,0,0,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step76837 : Forces 13 101 10 [1,5,8,0,3,0,0,7,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step76838 : Forces 13 101 10 [1,5,8,9,3,0,0,7,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step136923 : Forces 13 101 11 [1,5,8,0,3,9,0,7,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step136924 : Forces 13 101 11 [1,5,8,10,3,9,0,7,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step213619 : Forces 13 101 12 [1,5,8,0,3,9,10,7,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step213620 : Forces 13 101 12 [1,5,8,11,3,9,10,7,0,4,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step213621 : Forces 13 101 12 [1,5,8,0,3,9,10,7,11,4,0,2] [] Required := by
  refine collision 4 7 7 10 22 ?_
  decide +kernel

theorem step213622 : Forces 13 101 12 [1,5,8,0,3,9,10,7,0,4,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step136925 : Forces 13 101 11 [1,5,8,0,3,9,10,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step213619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213621⟩, True.intro⟩, step213622⟩, True.intro⟩
  decide +kernel

theorem step136926 : Forces 13 101 11 [1,5,8,0,3,9,0,7,10,4,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step136927 : Forces 13 101 11 [1,5,8,0,3,9,0,7,0,4,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step76839 : Forces 13 101 10 [1,5,8,0,3,9,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step136923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136924⟩, True.intro⟩, True.intro⟩, step136925⟩, True.intro⟩, step136926⟩, True.intro⟩, step136927⟩, True.intro⟩
  decide +kernel

theorem step136928 : Forces 13 101 11 [1,5,8,0,3,0,9,7,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136929 : Forces 13 101 11 [1,5,8,10,3,0,9,7,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136930 : Forces 13 101 11 [1,5,8,0,3,10,9,7,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step136931 : Forces 13 101 11 [1,5,8,0,3,0,9,7,10,4,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step136932 : Forces 13 101 11 [1,5,8,0,3,0,9,7,0,4,10,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step76840 : Forces 13 101 10 [1,5,8,0,3,0,9,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step136928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136929⟩, True.intro⟩, step136930⟩, True.intro⟩, True.intro⟩, step136931⟩, True.intro⟩, step136932⟩, True.intro⟩
  decide +kernel

theorem step76841 : Forces 13 101 10 [1,5,8,0,3,0,0,7,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step76842 : Forces 13 101 10 [1,5,8,0,3,0,0,7,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step36301 : Forces 13 101 9 [1,5,8,0,3,0,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step76837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76838⟩, True.intro⟩, step76839⟩, step76840⟩, True.intro⟩, step76841⟩, True.intro⟩, step76842⟩, True.intro⟩
  decide +kernel

theorem step36302 : Forces 13 101 9 [1,5,0,8,3,0,0,7,0,4,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c989415448314418834518828c2),(527,p 0x64c5a8c98941344831439882c518828c2),(526,p 0x316b1e318c)] ?_
  decide +kernel

theorem step76843 : Forces 13 101 10 [1,5,0,0,3,8,0,7,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step136933 : Forces 13 101 11 [1,5,9,0,3,8,0,7,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step136934 : Forces 13 101 11 [1,5,9,10,3,8,0,7,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step136935 : Forces 13 101 11 [1,5,9,0,3,8,10,7,0,4,0,2] [] Required := by
  refine priced 2001 [(91,p 0x19316a326250292714930949488e41862083102),(250,p 0x3262d45494a02908),(68,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step136936 : Forces 13 101 11 [1,5,9,0,3,8,0,7,10,4,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step136937 : Forces 13 101 11 [1,5,9,0,3,8,0,7,0,4,10,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step76844 : Forces 13 101 10 [1,5,9,0,3,8,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step136933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136934⟩, True.intro⟩, True.intro⟩, step136935⟩, True.intro⟩, step136936⟩, True.intro⟩, step136937⟩, True.intro⟩
  decide +kernel

theorem step76845 : Forces 13 101 10 [1,5,0,9,3,8,0,7,0,4,0,2] [] Required := by
  refine priced 84 [(2,p 0x3262d464c4a0c94730a39449c834618830c2),(5,p 0x3262d464c4a0a90730839441c834618830c2)] ?_
  decide +kernel

theorem step76846 : Forces 13 101 10 [1,5,0,0,3,8,9,7,0,4,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76847 : Forces 13 101 10 [1,5,0,0,3,8,0,7,9,4,0,2] [] Required := by
  refine priced 10001 [(588,p 0x3262d4316918b41528e612728f34618830c2),(654,p 0x19316a18b4911ce60e728d1c318818c2),(65,p 0x3262d42d690e738b1c318818c2),(262,p 0x19316a0e73891c318818c2)] ?_
  decide +kernel

theorem step76848 : Forces 13 101 10 [1,5,0,0,3,8,0,7,0,4,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36303 : Forces 13 101 9 [1,5,0,0,3,8,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step76843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76844⟩, step76845⟩, True.intro⟩, True.intro⟩, step76846⟩, True.intro⟩, step76847⟩, True.intro⟩, step76848⟩, True.intro⟩
  decide +kernel

theorem step76849 : Forces 13 101 10 [1,5,0,0,3,0,8,7,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step76850 : Forces 13 101 10 [1,5,9,0,3,0,8,7,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step76851 : Forces 13 101 10 [1,5,0,9,3,0,8,7,0,4,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2),(1,p 0x62d6)] ?_
  decide +kernel

theorem step76852 : Forces 13 101 10 [1,5,0,0,3,9,8,7,0,4,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76853 : Forces 13 101 10 [1,5,0,0,3,0,8,7,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step76854 : Forces 13 101 10 [1,5,0,0,3,0,8,7,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step36304 : Forces 13 101 9 [1,5,0,0,3,0,8,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step76849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76850⟩, step76851⟩, True.intro⟩, step76852⟩, True.intro⟩, True.intro⟩, step76853⟩, True.intro⟩, step76854⟩, True.intro⟩
  decide +kernel

theorem step36305 : Forces 13 101 9 [1,5,0,0,3,0,0,7,8,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d231682a992628f2c518828c2),(834,p 0x19316a1e68c628b1c318818c2)] ?_
  decide +kernel

theorem step76855 : Forces 13 101 10 [1,5,0,0,3,0,0,7,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step76856 : Forces 13 101 10 [1,5,9,0,3,0,0,7,0,4,8,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step76857 : Forces 13 101 10 [1,5,0,9,3,0,0,7,0,4,8,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step76858 : Forces 13 101 10 [1,5,0,0,3,9,0,7,0,4,8,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step213623 : Forces 13 101 12 [1,5,0,0,3,0,9,7,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213624 : Forces 13 101 12 [1,5,11,0,3,0,9,7,0,4,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step213625 : Forces 13 101 12 [1,5,0,11,3,0,9,7,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step213626 : Forces 13 101 12 [1,5,0,0,3,11,9,7,0,4,8,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step213627 : Forces 13 101 12 [1,5,0,0,3,0,9,7,11,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step136938 : Forces 13 101 11 [1,5,0,0,3,0,9,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step213623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213624⟩, step213625⟩, True.intro⟩, step213626⟩, True.intro⟩, True.intro⟩, step213627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76859 : Forces 13 101 10 [1,5,0,0,3,0,9,7,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step136938
  decide +kernel

theorem step76860 : Forces 13 101 10 [1,5,0,0,3,0,0,7,9,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step36306 : Forces 13 101 9 [1,5,0,0,3,0,0,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step76855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76856⟩, step76857⟩, True.intro⟩, step76858⟩, step76859⟩, True.intro⟩, step76860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16263 : Forces 13 101 8 [1,5,0,0,3,0,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step36300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36301⟩, step36302⟩, True.intro⟩, step36303⟩, step36304⟩, True.intro⟩, step36305⟩, True.intro⟩, step36306⟩, True.intro⟩
  decide +kernel

end Pure13L101
