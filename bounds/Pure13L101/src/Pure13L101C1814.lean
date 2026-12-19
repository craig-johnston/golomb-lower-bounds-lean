import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19992 : Forces 13 101 8 [2,1,0,0,6,0,0,0,0,5,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19993 : Forces 13 101 8 [2,1,7,0,6,0,0,0,0,5,0,4] [] Required := by
  refine priced 10000 [(556,p 0xc98b5195d344831468a41852082902),(555,p 0xc98b51955344731468a41852082902),(556,p 0xc5ac9a279a318a),(1666,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step19994 : Forces 13 101 8 [2,1,0,7,6,0,0,0,0,5,0,4] [] Required := by
  refine priced 10000 [(270,p 0xc98b519655448314398834518828c2),(541,p 0xc98b5195d544831439882c518828c2),(203,p 0xc98b51955344831439882c518828c2),(67,p 0xc98b51955344731439882c518828c2),(541,p 0x64c5a89a279a318a),(67,p 0x64c5a889e318c)] ?_
  decide +kernel

theorem step45200 : Forces 13 101 9 [2,1,0,0,6,7,0,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step45201 : Forces 13 101 9 [2,1,8,0,6,7,0,0,0,5,0,4] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8cb2a92730839478c41862083102),(715,p 0x3262d45513c73982108),(357,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step45202 : Forces 13 101 9 [2,1,0,8,6,7,0,0,0,5,0,4] [] Required := by
  refine priced 10002 [(533,p 0x64c5a8cb2a94730839441c834618830c2),(134,p 0x64c5a8caa990730739439c82c518828c2),(266,p 0x64c5a8caa990730739439c824418820c2),(134,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step45203 : Forces 13 101 9 [2,1,0,0,6,7,8,0,0,5,0,4] [] Required := by
  refine priced 10000 [(154,p 0x64c5a8cb2620e2d061482913c718838c2),(102,p 0x64c5a8cb2620e29061482913c718838c2),(154,p 0x64c5a8cb2620e29061482913c718830c2),(205,p 0x19316a32990838d1c318818c2),(308,p 0x19316a2a890838d1c318818c2),(821,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step93227 : Forces 13 101 10 [2,1,0,0,6,7,0,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step93228 : Forces 13 101 10 [2,1,9,0,6,7,0,8,0,5,0,4] [] Required := by
  refine priced 10000 [(714,p 0x3262d464c4a0a92730839478c41862083102),(715,p 0x19316a2a4a504473982108),(714,p 0xb5ac39ce),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step93229 : Forces 13 101 10 [2,1,0,9,6,7,0,8,0,5,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step93230 : Forces 13 101 10 [2,1,0,0,6,7,9,8,0,5,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step93231 : Forces 13 101 10 [2,1,0,0,6,7,0,8,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step93232 : Forces 13 101 10 [2,1,0,0,6,7,0,8,0,5,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step45204 : Forces 13 101 9 [2,1,0,0,6,7,0,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step93227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93228⟩, step93229⟩, True.intro⟩, True.intro⟩, step93230⟩, True.intro⟩, step93231⟩, True.intro⟩, step93232⟩, True.intro⟩
  decide +kernel

theorem step45205 : Forces 13 101 9 [2,1,0,0,6,7,0,0,8,5,0,4] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step45206 : Forces 13 101 9 [2,1,0,0,6,7,0,0,0,5,8,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step19995 : Forces 13 101 8 [2,1,0,0,6,7,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step45200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45201⟩, step45202⟩, True.intro⟩, True.intro⟩, step45203⟩, step45204⟩, step45205⟩, True.intro⟩, step45206⟩, True.intro⟩
  decide +kernel

theorem step45207 : Forces 13 101 9 [2,1,0,0,6,0,7,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step45208 : Forces 13 101 9 [2,1,8,0,6,0,7,0,0,5,0,4] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c73142908),(2,p 0x62d64c8420318c)] ?_
  decide +kernel

theorem step45209 : Forces 13 101 9 [2,1,0,8,6,0,7,0,0,5,0,4] [] Required := by
  refine priced 51 [(3,p 0x64c5a8cae520e4c831441882c518828c2),(2,p 0x64c5a8caa4a0e44731439882c518828c2),(1,p 0x64c5a8caa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step45210 : Forces 13 101 9 [2,1,0,0,6,8,7,0,0,5,0,4] [] Required := by
  refine priced 10000 [(154,p 0x64c5a8cb2620e2d061482913c718838c2),(102,p 0x64c5a8cb2620e29061482913c718838c2),(154,p 0x64c5a8cb2620e29061482913c718830c2),(205,p 0x19316a32990838d1c318818c2),(308,p 0x19316a2a890838d1c318818c2),(821,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step93233 : Forces 13 101 10 [2,1,0,0,6,0,7,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step93234 : Forces 13 101 10 [2,1,9,0,6,0,7,8,0,5,0,4] [] Required := by
  refine priced 10 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x64c5a852523c63142108)] ?_
  decide +kernel

theorem step93235 : Forces 13 101 10 [2,1,0,9,6,0,7,8,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step93236 : Forces 13 101 10 [2,1,0,0,6,9,7,8,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step93237 : Forces 13 101 10 [2,1,0,0,6,0,7,8,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step156183 : Forces 13 101 11 [2,1,0,0,6,0,7,8,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156184 : Forces 13 101 11 [2,1,10,0,6,0,7,8,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156185 : Forces 13 101 11 [2,1,0,10,6,0,7,8,0,5,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step238059 : Forces 13 101 12 [2,1,0,0,6,10,7,8,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step238060 : Forces 13 101 12 [2,1,11,0,6,10,7,8,0,5,9,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step238061 : Forces 13 101 12 [2,1,0,11,6,10,7,8,0,5,9,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step238062 : Forces 13 101 12 [2,1,0,0,6,10,7,8,11,5,9,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step156186 : Forces 13 101 11 [2,1,0,0,6,10,7,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step238059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238060⟩, step238061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156187 : Forces 13 101 11 [2,1,0,0,6,0,7,8,10,5,9,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step93238 : Forces 13 101 10 [2,1,0,0,6,0,7,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step156183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156184⟩, step156185⟩, True.intro⟩, step156186⟩, True.intro⟩, True.intro⟩, step156187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45211 : Forces 13 101 9 [2,1,0,0,6,0,7,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step93233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93234⟩, step93235⟩, True.intro⟩, step93236⟩, True.intro⟩, True.intro⟩, step93237⟩, True.intro⟩, step93238⟩, True.intro⟩
  decide +kernel

theorem step45212 : Forces 13 101 9 [2,1,0,0,6,0,7,0,8,5,0,4] [] Required := by
  refine priced 10003 [(575,p 0x64c5a862d25ca41c990628f2c518828c2),(230,p 0x64c5a862d254a41c88e628f2c518828c2),(115,p 0x64c5a862d254941c78e628b24418820c2),(689,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step93239 : Forces 13 101 10 [2,1,0,0,6,0,7,0,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93240 : Forces 13 101 10 [2,1,9,0,6,0,7,0,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step93241 : Forces 13 101 10 [2,1,0,9,6,0,7,0,0,5,8,4] [] Required := by
  refine priced 9 [(1,p 0xcae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step93242 : Forces 13 101 10 [2,1,0,0,6,9,7,0,0,5,8,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step156188 : Forces 13 101 11 [2,1,0,0,6,0,7,9,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156189 : Forces 13 101 11 [2,1,10,0,6,0,7,9,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step156190 : Forces 13 101 11 [2,1,0,10,6,0,7,9,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step156191 : Forces 13 101 11 [2,1,0,0,6,10,7,9,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step156192 : Forces 13 101 11 [2,1,0,0,6,0,7,9,10,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step93243 : Forces 13 101 10 [2,1,0,0,6,0,7,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step156188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156189⟩, step156190⟩, True.intro⟩, step156191⟩, True.intro⟩, True.intro⟩, step156192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93244 : Forces 13 101 10 [2,1,0,0,6,0,7,0,9,5,8,4] [] Required := by
  refine priced 10003 [(556,p 0x5ca41c990628f2c518828c2),(555,p 0x54941c78e628d24418820c2),(556,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step45213 : Forces 13 101 9 [2,1,0,0,6,0,7,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step93239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93240⟩, step93241⟩, True.intro⟩, step93242⟩, True.intro⟩, step93243⟩, step93244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19996 : Forces 13 101 8 [2,1,0,0,6,0,7,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step45207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45208⟩, step45209⟩, True.intro⟩, step45210⟩, True.intro⟩, step45211⟩, step45212⟩, True.intro⟩, step45213⟩, True.intro⟩
  decide +kernel

theorem step45214 : Forces 13 101 9 [2,1,0,0,6,0,0,7,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step45215 : Forces 13 101 9 [2,1,8,0,6,0,0,7,0,5,0,4] [] Required := by
  refine priced 10003 [(625,p 0x64c5a8c9894154c831468a41852082902),(417,p 0x64c5a8b94941344831468a41852082902),(625,p 0x192d6a12948f3463142108),(833,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step45216 : Forces 13 101 9 [2,1,0,8,6,0,0,7,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c9894154c8314418834618830c2),(476,p 0x64c5a8c98941544831439882c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step93245 : Forces 13 101 10 [2,1,0,0,6,8,0,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step93246 : Forces 13 101 10 [2,1,9,0,6,8,0,7,0,5,0,4] [] Required := by
  refine priced 10000 [(714,p 0x3262d464c4a0a92730839478c41862083102),(715,p 0x19316a2a4a504473982108),(714,p 0xb5ac39ce),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step93247 : Forces 13 101 10 [2,1,0,9,6,8,0,7,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step93248 : Forces 13 101 10 [2,1,0,0,6,8,9,7,0,5,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step93249 : Forces 13 101 10 [2,1,0,0,6,8,0,7,9,5,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step93250 : Forces 13 101 10 [2,1,0,0,6,8,0,7,0,5,9,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step45217 : Forces 13 101 9 [2,1,0,0,6,8,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step93245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93246⟩, step93247⟩, True.intro⟩, True.intro⟩, step93248⟩, True.intro⟩, step93249⟩, True.intro⟩, step93250⟩, True.intro⟩
  decide +kernel

theorem step93251 : Forces 13 101 10 [2,1,0,0,6,0,8,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step93252 : Forces 13 101 10 [2,1,9,0,6,0,8,7,0,5,0,4] [] Required := by
  refine priced 10003 [(1053,p 0x3262d464a4a0524e44831468a41852082902),(526,p 0x19316a2a4a503c63142108),(1053,p 0xb5ac318c),(526,p 0x5ad6)] ?_
  decide +kernel

theorem step93253 : Forces 13 101 10 [2,1,0,9,6,0,8,7,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step93254 : Forces 13 101 10 [2,1,0,0,6,9,8,7,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step93255 : Forces 13 101 10 [2,1,0,0,6,0,8,7,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step156193 : Forces 13 101 11 [2,1,0,0,6,0,8,7,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156194 : Forces 13 101 11 [2,1,10,0,6,0,8,7,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156195 : Forces 13 101 11 [2,1,0,10,6,0,8,7,0,5,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step156196 : Forces 13 101 11 [2,1,0,0,6,10,8,7,0,5,9,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step156197 : Forces 13 101 11 [2,1,0,0,6,0,8,7,10,5,9,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step93256 : Forces 13 101 10 [2,1,0,0,6,0,8,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step156193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156194⟩, step156195⟩, True.intro⟩, step156196⟩, True.intro⟩, True.intro⟩, step156197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45218 : Forces 13 101 9 [2,1,0,0,6,0,8,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step93251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93252⟩, step93253⟩, True.intro⟩, step93254⟩, True.intro⟩, True.intro⟩, step93255⟩, True.intro⟩, step93256⟩, True.intro⟩
  decide +kernel

theorem step45219 : Forces 13 101 9 [2,1,0,0,6,0,0,7,8,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step93257 : Forces 13 101 10 [2,1,0,0,6,0,0,7,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step93258 : Forces 13 101 10 [2,1,9,0,6,0,0,7,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step93259 : Forces 13 101 10 [2,1,0,9,6,0,0,7,0,5,8,4] [] Required := by
  refine priced 10000 [(333,p 0xc989415448314418834618830c2),(667,p 0xc98941544831439882c518828c2),(667,p 0x1e318c)] ?_
  decide +kernel

theorem step156198 : Forces 13 101 11 [2,1,0,0,6,9,0,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156199 : Forces 13 101 11 [2,1,10,0,6,9,0,7,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step238063 : Forces 13 101 12 [2,1,0,10,6,9,0,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238064 : Forces 13 101 12 [2,1,11,10,6,9,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step429096 : Forces 13 101 15 [2,1,0,10,6,9,11,7,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429097 : Forces 13 101 15 [2,1,14,10,6,9,11,7,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429098 : Forces 13 101 15 [2,1,0,10,6,9,11,7,14,5,8,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step396015 : Forces 13 101 14 [2,1,0,10,6,9,11,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step429096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333383 : Forces 13 101 13 [2,1,0,10,6,9,11,7,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step396015
  decide +kernel

theorem step238065 : Forces 13 101 12 [2,1,0,10,6,9,11,7,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step333383
  decide +kernel

theorem step238066 : Forces 13 101 12 [2,1,0,10,6,9,0,7,11,5,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step156200 : Forces 13 101 11 [2,1,0,10,6,9,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step238063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238065⟩, True.intro⟩, step238066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156201 : Forces 13 101 11 [2,1,0,0,6,9,10,7,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step156202 : Forces 13 101 11 [2,1,0,0,6,9,0,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93260 : Forces 13 101 10 [2,1,0,0,6,9,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step156198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156199⟩, step156200⟩, True.intro⟩, True.intro⟩, step156201⟩, True.intro⟩, step156202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156203 : Forces 13 101 11 [2,1,0,0,6,0,9,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156204 : Forces 13 101 11 [2,1,10,0,6,0,9,7,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step156205 : Forces 13 101 11 [2,1,0,10,6,0,9,7,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step156206 : Forces 13 101 11 [2,1,0,0,6,10,9,7,0,5,8,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step156207 : Forces 13 101 11 [2,1,0,0,6,0,9,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93261 : Forces 13 101 10 [2,1,0,0,6,0,9,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step156203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156204⟩, step156205⟩, True.intro⟩, step156206⟩, True.intro⟩, True.intro⟩, step156207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93262 : Forces 13 101 10 [2,1,0,0,6,0,0,7,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step45220 : Forces 13 101 9 [2,1,0,0,6,0,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step93257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93258⟩, step93259⟩, True.intro⟩, step93260⟩, step93261⟩, True.intro⟩, step93262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19997 : Forces 13 101 8 [2,1,0,0,6,0,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step45214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45215⟩, step45216⟩, True.intro⟩, step45217⟩, step45218⟩, True.intro⟩, step45219⟩, True.intro⟩, step45220⟩, True.intro⟩
  decide +kernel

theorem step19998 : Forces 13 101 8 [2,1,0,0,6,0,0,0,7,5,0,4] [] Required := by
  refine priced 10000 [(263,p 0xc98b50c5a4caa990628f34618828c2),(263,p 0xc98b50c5a4caa990628f2c518828c2),(527,p 0xc98b50c5a4aa678e628d24418820c2),(526,p 0xc98b50b5a49a278e628b1c318818c2)] ?_
  decide +kernel

theorem step45221 : Forces 13 101 9 [2,1,0,0,6,0,0,0,0,5,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step45222 : Forces 13 101 9 [2,1,8,0,6,0,0,0,0,5,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step45223 : Forces 13 101 9 [2,1,0,8,6,0,0,0,0,5,7,4] [] Required := by
  refine priced 9 [(1,p 0x195d344831439882c518828c2),(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step93263 : Forces 13 101 10 [2,1,0,0,6,8,0,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step93264 : Forces 13 101 10 [2,1,9,0,6,8,0,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step93265 : Forces 13 101 10 [2,1,0,9,6,8,0,0,0,5,7,4] [] Required := by
  refine priced 9 [(1,p 0xcae990730839439c82c518828c2),(1,p 0x9a239ce)] ?_
  decide +kernel

theorem step93266 : Forces 13 101 10 [2,1,0,0,6,8,9,0,0,5,7,4] [] Required := by
  refine priced 10000 [(1667,p 0x5d3210710830d1c318818c2),(1666,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step156208 : Forces 13 101 11 [2,1,0,0,6,8,0,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156209 : Forces 13 101 11 [2,1,10,0,6,8,0,9,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156210 : Forces 13 101 11 [2,1,0,10,6,8,0,9,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step156211 : Forces 13 101 11 [2,1,0,0,6,8,10,9,0,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step156212 : Forces 13 101 11 [2,1,0,0,6,8,0,9,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step93267 : Forces 13 101 10 [2,1,0,0,6,8,0,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step156208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156209⟩, step156210⟩, True.intro⟩, True.intro⟩, step156211⟩, True.intro⟩, step156212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93268 : Forces 13 101 10 [2,1,0,0,6,8,0,0,9,5,7,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step45224 : Forces 13 101 9 [2,1,0,0,6,8,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step93263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93264⟩, step93265⟩, True.intro⟩, True.intro⟩, step93266⟩, step93267⟩, step93268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93269 : Forces 13 101 10 [2,1,0,0,6,0,8,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93270 : Forces 13 101 10 [2,1,9,0,6,0,8,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step156213 : Forces 13 101 11 [2,1,0,9,6,0,8,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step156214 : Forces 13 101 11 [2,1,10,9,6,0,8,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156215 : Forces 13 101 11 [2,1,0,9,6,10,8,0,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step156216 : Forces 13 101 11 [2,1,0,9,6,0,8,10,0,5,7,4] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831439882c518828c2),(370,p 0x64a4a04a4e44831439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step156217 : Forces 13 101 11 [2,1,0,9,6,0,8,0,10,5,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step93271 : Forces 13 101 10 [2,1,0,9,6,0,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step156213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156214⟩, True.intro⟩, True.intro⟩, step156215⟩, True.intro⟩, step156216⟩, step156217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93272 : Forces 13 101 10 [2,1,0,0,6,9,8,0,0,5,7,4] [] Required := by
  refine priced 10001 [(667,p 0x5d3210710830d1c318818c2),(2666,p 0x2a890838b1c318818c2),(667,p 0x1544841c2908),(667,p 0x4c84202908)] ?_
  decide +kernel

theorem step156218 : Forces 13 101 11 [2,1,0,0,6,0,8,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156219 : Forces 13 101 11 [2,1,10,0,6,0,8,9,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156220 : Forces 13 101 11 [2,1,0,10,6,0,8,9,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step156221 : Forces 13 101 11 [2,1,0,0,6,10,8,9,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step156222 : Forces 13 101 11 [2,1,0,0,6,0,8,9,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step93273 : Forces 13 101 10 [2,1,0,0,6,0,8,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step156218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156219⟩, step156220⟩, True.intro⟩, step156221⟩, True.intro⟩, True.intro⟩, step156222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93274 : Forces 13 101 10 [2,1,0,0,6,0,8,0,9,5,7,4] [] Required := by
  refine priced 10003 [(556,p 0x5ca41c990628f2c518828c2),(555,p 0x54941c78e628d24418820c2),(556,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step45225 : Forces 13 101 9 [2,1,0,0,6,0,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step93269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93270⟩, step93271⟩, True.intro⟩, step93272⟩, True.intro⟩, step93273⟩, step93274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93275 : Forces 13 101 10 [2,1,0,0,6,0,0,8,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step93276 : Forces 13 101 10 [2,1,9,0,6,0,0,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step93277 : Forces 13 101 10 [2,1,0,9,6,0,0,8,0,5,7,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step156223 : Forces 13 101 11 [2,1,0,0,6,9,0,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156224 : Forces 13 101 11 [2,1,10,0,6,9,0,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156225 : Forces 13 101 11 [2,1,0,10,6,9,0,8,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step396016 : Forces 13 101 14 [2,1,0,0,6,9,10,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step396017 : Forces 13 101 14 [2,1,13,0,6,9,10,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396018 : Forces 13 101 14 [2,1,0,13,6,9,10,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step396019 : Forces 13 101 14 [2,1,0,0,6,9,10,8,13,5,7,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step333384 : Forces 13 101 13 [2,1,0,0,6,9,10,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step396016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396017⟩, step396018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238067 : Forces 13 101 12 [2,1,0,0,6,9,10,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333384
  decide +kernel

theorem step156226 : Forces 13 101 11 [2,1,0,0,6,9,10,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238067
  decide +kernel

theorem step156227 : Forces 13 101 11 [2,1,0,0,6,9,0,8,10,5,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step93278 : Forces 13 101 10 [2,1,0,0,6,9,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step156223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156224⟩, step156225⟩, True.intro⟩, True.intro⟩, step156226⟩, True.intro⟩, step156227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156228 : Forces 13 101 11 [2,1,0,0,6,0,9,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156229 : Forces 13 101 11 [2,1,10,0,6,0,9,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step156230 : Forces 13 101 11 [2,1,0,10,6,0,9,8,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step156231 : Forces 13 101 11 [2,1,0,0,6,10,9,8,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step156232 : Forces 13 101 11 [2,1,0,0,6,0,9,8,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step93279 : Forces 13 101 10 [2,1,0,0,6,0,9,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step156228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156229⟩, step156230⟩, True.intro⟩, step156231⟩, True.intro⟩, True.intro⟩, step156232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93280 : Forces 13 101 10 [2,1,0,0,6,0,0,8,9,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step45226 : Forces 13 101 9 [2,1,0,0,6,0,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step93275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93276⟩, step93277⟩, True.intro⟩, step93278⟩, step93279⟩, True.intro⟩, step93280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45227 : Forces 13 101 9 [2,1,0,0,6,0,0,0,8,5,7,4] [] Required := by
  refine priced 10002 [(667,p 0xcaa88e628f2c518828c2),(666,p 0x9a278e628d1c318818c2),(667,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19999 : Forces 13 101 8 [2,1,0,0,6,0,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step45221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45222⟩, step45223⟩, True.intro⟩, step45224⟩, step45225⟩, step45226⟩, step45227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9032 : Forces 13 101 7 [2,1,0,0,6,0,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step19992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19993⟩, step19994⟩, True.intro⟩, step19995⟩, step19996⟩, step19997⟩, step19998⟩, True.intro⟩, step19999⟩, True.intro⟩
  decide +kernel

theorem step20000 : Forces 13 101 8 [2,1,0,0,0,6,0,0,0,5,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20001 : Forces 13 101 8 [2,1,7,0,0,6,0,0,0,5,0,4] [] Required := by
  refine priced 5 [(1,p 0xc98b51755120e61e58841842082102)] ?_
  decide +kernel

end Pure13L101
