import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11853 : Forces 13 101 8 [1,5,0,0,2,0,0,0,4,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step26053 : Forces 13 101 9 [1,5,7,0,2,0,0,0,4,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step26054 : Forces 13 101 9 [1,5,7,8,2,0,0,0,4,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step26055 : Forces 13 101 9 [1,5,7,0,2,8,0,0,4,0,0,3] [] Required := by
  refine priced 10000 [(556,p 0x659314932a92730939478c41862083102),(277,p 0x65931492a990730839468c41852082902),(556,p 0x65529492239ce),(833,p 0x19294a2239ce),(556,p 0x64a52839ce)] ?_
  decide +kernel

theorem step57216 : Forces 13 101 10 [1,5,7,0,2,0,8,0,4,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step57217 : Forces 13 101 10 [1,5,7,9,2,0,8,0,4,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step57218 : Forces 13 101 10 [1,5,7,0,2,9,8,0,4,0,0,3] [] Required := by
  refine priced 9999 [(714,p 0x32c98a497290712830941478e41862083102),(715,p 0x655294926420e),(1071,p 0xcaa5292)] ?_
  decide +kernel

theorem step57219 : Forces 13 101 10 [1,5,7,0,2,0,8,9,4,0,0,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step57220 : Forces 13 101 10 [1,5,7,0,2,0,8,0,4,9,0,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step57221 : Forces 13 101 10 [1,5,7,0,2,0,8,0,4,0,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step26056 : Forces 13 101 9 [1,5,7,0,2,0,8,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step57216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57217⟩, True.intro⟩, step57218⟩, True.intro⟩, step57219⟩, True.intro⟩, step57220⟩, step57221⟩, True.intro⟩
  decide +kernel

theorem step26057 : Forces 13 101 9 [1,5,7,0,2,0,0,8,4,0,0,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step26058 : Forces 13 101 9 [1,5,7,0,2,0,0,0,4,8,0,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step57222 : Forces 13 101 10 [1,5,7,0,2,0,0,0,4,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step57223 : Forces 13 101 10 [1,5,7,9,2,0,0,0,4,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step57224 : Forces 13 101 10 [1,5,7,0,2,9,0,0,4,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step109366 : Forces 13 101 11 [1,5,7,0,2,0,9,0,4,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step109367 : Forces 13 101 11 [1,5,7,10,2,0,9,0,4,0,8,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step109368 : Forces 13 101 11 [1,5,7,0,2,10,9,0,4,0,8,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step109369 : Forces 13 101 11 [1,5,7,0,2,0,9,10,4,0,8,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c931468c41852082902),(527,p 0x64c52462904c931468a41852082902)] ?_
  decide +kernel

theorem step109370 : Forces 13 101 11 [1,5,7,0,2,0,9,0,4,10,8,3] [] Required := by
  refine priced 10003 [(145,p 0x2e4a0e3c731468c41852082902),(290,p 0x2e4a0e3c731468a41852082902),(145,p 0x26420e3c731468a41852082902),(2319,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step57225 : Forces 13 101 10 [1,5,7,0,2,0,9,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step109366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109367⟩, True.intro⟩, step109368⟩, True.intro⟩, step109369⟩, True.intro⟩, step109370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57226 : Forces 13 101 10 [1,5,7,0,2,0,0,9,4,0,8,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step57227 : Forces 13 101 10 [1,5,7,0,2,0,0,0,4,9,8,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step26059 : Forces 13 101 9 [1,5,7,0,2,0,0,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step57222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57223⟩, True.intro⟩, step57224⟩, step57225⟩, step57226⟩, True.intro⟩, step57227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11854 : Forces 13 101 8 [1,5,7,0,2,0,0,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step26053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26054⟩, True.intro⟩, step26055⟩, step26056⟩, step26057⟩, True.intro⟩, step26058⟩, step26059⟩, True.intro⟩
  decide +kernel

theorem step11855 : Forces 13 101 8 [1,5,0,7,2,0,0,0,4,0,0,3] [] Required := by
  refine priced 10003 [(133,p 0xcb262926554c9314418834618830c2),(534,p 0xcb262926554c831439882c518828c2),(400,p 0xcb2629255344731439882c518828c2),(266,p 0x19294a1e318c),(267,p 0x5ca528318c)] ?_
  decide +kernel

theorem step11856 : Forces 13 101 8 [1,5,0,0,2,7,0,0,4,0,0,3] [] Required := by
  refine priced 10003 [(333,p 0xcb2629265528e612728f34618830c2),(334,p 0xcb2629265524e612728f34618830c2),(333,p 0xcb25a924d11ce60e728b1c318818c2),(333,p 0xcb252924cf1ce60e728b1c318818c2),(1667,p 0x5ad6)] ?_
  decide +kernel

theorem step26060 : Forces 13 101 9 [1,5,0,0,2,0,7,0,4,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step57228 : Forces 13 101 10 [1,5,8,0,2,0,7,0,4,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step57229 : Forces 13 101 10 [1,5,8,9,2,0,7,0,4,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step57230 : Forces 13 101 10 [1,5,8,0,2,9,7,0,4,0,0,3] [] Required := by
  refine priced 9999 [(714,p 0x32c98a497290712830941478e41862083102),(715,p 0x655294926420e),(1071,p 0xcaa5292)] ?_
  decide +kernel

theorem step57231 : Forces 13 101 10 [1,5,8,0,2,0,7,9,4,0,0,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step57232 : Forces 13 101 10 [1,5,8,0,2,0,7,0,4,9,0,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step109371 : Forces 13 101 11 [1,5,8,0,2,0,7,0,4,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step109372 : Forces 13 101 11 [1,5,8,10,2,0,7,0,4,0,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step109373 : Forces 13 101 11 [1,5,8,0,2,10,7,0,4,0,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step109374 : Forces 13 101 11 [1,5,8,0,2,0,7,10,4,0,9,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step109375 : Forces 13 101 11 [1,5,8,0,2,0,7,0,4,10,9,3] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step57233 : Forces 13 101 10 [1,5,8,0,2,0,7,0,4,0,9,3] [] Required := by
  refine splitGap ?_ step109371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109372⟩, True.intro⟩, step109373⟩, True.intro⟩, step109374⟩, True.intro⟩, step109375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26061 : Forces 13 101 9 [1,5,8,0,2,0,7,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step57228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57229⟩, True.intro⟩, step57230⟩, True.intro⟩, step57231⟩, True.intro⟩, step57232⟩, step57233⟩, True.intro⟩
  decide +kernel

theorem step26062 : Forces 13 101 9 [1,5,0,8,2,0,7,0,4,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0x659314932620e54a31449883c718838c2),(257,p 0x659314932520e4c831439882c518828c2),(384,p 0x65931492a520e44831439882c518828c2),(257,p 0x65931492a4a0e44831439882c518828c2),(769,p 0x2e5294)] ?_
  decide +kernel

theorem step26063 : Forces 13 101 9 [1,5,0,0,2,8,7,0,4,0,0,3] [] Required := by
  refine priced 9999 [(345,p 0x659314932620e29061482913c718838c2),(172,p 0x659314932520e250612828f3c618830c2),(604,p 0x1964a524990838b1c318818c2),(258,p 0x659294910840b1c318818c2)] ?_
  decide +kernel

theorem step26064 : Forces 13 101 9 [1,5,0,0,2,0,7,8,4,0,0,3] [] Required := by
  refine priced 9998 [(85,p 0x659314918a40c51ca94628f34518828c2),(84,p 0x659314918a40b51c992628f34518828c2),(678,p 0x659314918a40a51c992628f34518828c2),(85,p 0x659314918a40a51c890628b2c518828c2),(254,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step26065 : Forces 13 101 9 [1,5,0,0,2,0,7,0,4,8,0,3] [] Required := by
  refine priced 10000 [(192,p 0x64c5a862d264b41c992628f34518828c2),(193,p 0x64c5a862d25ca41c992628f34518828c2),(384,p 0x64c5a862d254a41c88e628f2c518828c2),(193,p 0x64c5a862d254941c78e628b2c318818c2),(576,p 0x64c5a862d24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step57234 : Forces 13 101 10 [1,5,0,0,2,0,7,0,4,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109376 : Forces 13 101 11 [1,5,9,0,2,0,7,0,4,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step109377 : Forces 13 101 11 [1,5,9,10,2,0,7,0,4,0,8,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step354072 : Forces 13 101 14 [1,5,9,0,2,10,7,0,4,0,8,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354073 : Forces 13 101 14 [1,5,9,13,2,10,7,0,4,0,8,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step354074 : Forces 13 101 14 [1,5,9,0,2,10,7,13,4,0,8,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step354075 : Forces 13 101 14 [1,5,9,0,2,10,7,0,4,13,8,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step263962 : Forces 13 101 13 [1,5,9,0,2,10,7,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step354072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354074⟩, True.intro⟩, step354075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176061 : Forces 13 101 12 [1,5,9,0,2,10,7,0,4,0,8,3] [] Required := by
  refine advance 4 6 ?_ step263962
  decide +kernel

theorem step109378 : Forces 13 101 11 [1,5,9,0,2,10,7,0,4,0,8,3] [] Required := by
  refine advance 10 12 ?_ step176061
  decide +kernel

theorem step109379 : Forces 13 101 11 [1,5,9,0,2,0,7,10,4,0,8,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109380 : Forces 13 101 11 [1,5,9,0,2,0,7,0,4,10,8,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step57235 : Forces 13 101 10 [1,5,9,0,2,0,7,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step109376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109377⟩, True.intro⟩, step109378⟩, True.intro⟩, step109379⟩, True.intro⟩, step109380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57236 : Forces 13 101 10 [1,5,0,9,2,0,7,0,4,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step57237 : Forces 13 101 10 [1,5,0,0,2,9,7,0,4,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57238 : Forces 13 101 10 [1,5,0,0,2,0,7,9,4,0,8,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step57239 : Forces 13 101 10 [1,5,0,0,2,0,7,0,4,9,8,3] [] Required := by
  refine priced 10002 [(635,p 0x64a41c890628f2c518828c2),(159,p 0x54941c78e628d2c518828c2),(317,p 0x4c841c78e628d1c318818c2),(635,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step26066 : Forces 13 101 9 [1,5,0,0,2,0,7,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step57234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57235⟩, step57236⟩, True.intro⟩, step57237⟩, True.intro⟩, step57238⟩, True.intro⟩, step57239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11857 : Forces 13 101 8 [1,5,0,0,2,0,7,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step26060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26061⟩, step26062⟩, True.intro⟩, step26063⟩, True.intro⟩, step26064⟩, True.intro⟩, step26065⟩, step26066⟩, True.intro⟩
  decide +kernel

theorem step11858 : Forces 13 101 8 [1,5,0,0,2,0,0,7,4,0,0,3] [] Required := by
  refine priced 10002 [(236,p 0xcb2629231482ea92628f34618830c2),(40,p 0xcb2629231482ea92628d34618828c2),(236,p 0xcb2629231482a992628d34618828c2),(433,p 0xcb2629231482a990628d2c518828c2),(79,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step11859 : Forces 13 101 8 [1,5,0,0,2,0,0,0,4,7,0,3] [] Required := by
  refine priced 3334 [(52,p 0xc98b50c5a4caa992628f34618830c2),(52,p 0xc98b50c5a4caa992628f34518828c2),(417,p 0xc98b50c5a4aa678e628d2c318818c2)] ?_
  decide +kernel

theorem step26067 : Forces 13 101 9 [1,5,0,0,2,0,0,0,4,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step57240 : Forces 13 101 10 [1,5,8,0,2,0,0,0,4,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step57241 : Forces 13 101 10 [1,5,8,9,2,0,0,0,4,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step57242 : Forces 13 101 10 [1,5,8,0,2,9,0,0,4,0,7,3] [] Required := by
  refine priced 4999 [(147,p 0x19314932992730939478e41862083102),(294,p 0x1931492a990730739468c41852082902),(1618,p 0x294a2239ce)] ?_
  decide +kernel

theorem step176062 : Forces 13 101 12 [1,5,8,0,2,0,9,0,4,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176063 : Forces 13 101 12 [1,5,8,11,2,0,9,0,4,0,7,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step176064 : Forces 13 101 12 [1,5,8,0,2,11,9,0,4,0,7,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step176065 : Forces 13 101 12 [1,5,8,0,2,0,9,11,4,0,7,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step176066 : Forces 13 101 12 [1,5,8,0,2,0,9,0,4,11,7,3] [] Required := by
  refine priced 33 [(1,p 0x2a4a0e3c731468a41852082902),(1,p 0x264a0e3c731458a41852082902),(8,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step109381 : Forces 13 101 11 [1,5,8,0,2,0,9,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step176062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176063⟩, True.intro⟩, step176064⟩, True.intro⟩, step176065⟩, True.intro⟩, step176066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57243 : Forces 13 101 10 [1,5,8,0,2,0,9,0,4,0,7,3] [] Required := by
  refine advance 10 12 ?_ step109381
  decide +kernel

theorem step57244 : Forces 13 101 10 [1,5,8,0,2,0,0,9,4,0,7,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step57245 : Forces 13 101 10 [1,5,8,0,2,0,0,0,4,9,7,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step26068 : Forces 13 101 9 [1,5,8,0,2,0,0,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step57240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57241⟩, True.intro⟩, step57242⟩, step57243⟩, step57244⟩, True.intro⟩, step57245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26069 : Forces 13 101 9 [1,5,0,8,2,0,0,0,4,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step26070 : Forces 13 101 9 [1,5,0,0,2,8,0,0,4,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step57246 : Forces 13 101 10 [1,5,0,0,2,0,8,0,4,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step176067 : Forces 13 101 12 [1,5,9,0,2,0,8,0,4,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176068 : Forces 13 101 12 [1,5,9,11,2,0,8,0,4,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step263963 : Forces 13 101 13 [1,5,9,0,2,11,8,0,4,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step263964 : Forces 13 101 13 [1,5,9,12,2,11,8,0,4,0,7,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step263965 : Forces 13 101 13 [1,5,9,0,2,11,8,12,4,0,7,3] [] Required := by
  refine priced 10004 [(870,p 0x19314918a40a51c78c41852082902),(217,p 0x64c5242908)] ?_
  decide +kernel

theorem step263966 : Forces 13 101 13 [1,5,9,0,2,11,8,0,4,12,7,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step176069 : Forces 13 101 12 [1,5,9,0,2,11,8,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step263963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263965⟩, True.intro⟩, step263966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176070 : Forces 13 101 12 [1,5,9,0,2,0,8,11,4,0,7,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step176071 : Forces 13 101 12 [1,5,9,0,2,0,8,0,4,11,7,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step109382 : Forces 13 101 11 [1,5,9,0,2,0,8,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step176067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176068⟩, True.intro⟩, step176069⟩, True.intro⟩, step176070⟩, True.intro⟩, step176071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57247 : Forces 13 101 10 [1,5,9,0,2,0,8,0,4,0,7,3] [] Required := by
  refine advance 10 12 ?_ step109382
  decide +kernel

theorem step57248 : Forces 13 101 10 [1,5,0,9,2,0,8,0,4,0,7,3] [] Required := by
  refine priced 10003 [(526,p 0x19314932520e4c9314398834518828c2),(527,p 0x1931492a4a0e44831439882c518828c2),(1052,p 0x5294)] ?_
  decide +kernel

theorem step263967 : Forces 13 101 13 [1,5,0,0,2,9,8,0,4,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step263968 : Forces 13 101 13 [1,5,12,0,2,9,8,0,4,0,7,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step263969 : Forces 13 101 13 [1,5,0,12,2,9,8,0,4,0,7,3] [] Required := by
  refine priced 9997 [(128,p 0xc98a499310714830a4144a083c618830c2),(641,p 0x64c524c9483894184a0a3c618830c2)] ?_
  decide +kernel

theorem step263970 : Forces 13 101 13 [1,5,0,0,2,9,8,12,4,0,7,3] [] Required := by
  refine priced 10000 [(294,p 0x326292314814a38f34518828c2),(294,p 0x19314916a40f2c518828c2),(294,p 0x19314916a40d2c518828c2),(589,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step263971 : Forces 13 101 13 [1,5,0,0,2,9,8,0,4,12,7,3] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step176072 : Forces 13 101 12 [1,5,0,0,2,9,8,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step263967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263968⟩, step263969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263970⟩, True.intro⟩, step263971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109383 : Forces 13 101 11 [1,5,0,0,2,9,8,0,4,0,7,3] [] Required := by
  refine advance 4 6 ?_ step176072
  decide +kernel

theorem step57249 : Forces 13 101 10 [1,5,0,0,2,9,8,0,4,0,7,3] [] Required := by
  refine advance 10 12 ?_ step109383
  decide +kernel

theorem step57250 : Forces 13 101 10 [1,5,0,0,2,0,8,9,4,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step57251 : Forces 13 101 10 [1,5,0,0,2,0,8,0,4,9,7,3] [] Required := by
  refine priced 10002 [(635,p 0x64a41c890628f2c518828c2),(159,p 0x54941c78e628d2c518828c2),(317,p 0x4c841c78e628d1c318818c2),(635,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step26071 : Forces 13 101 9 [1,5,0,0,2,0,8,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step57246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57247⟩, step57248⟩, True.intro⟩, step57249⟩, True.intro⟩, step57250⟩, True.intro⟩, step57251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26072 : Forces 13 101 9 [1,5,0,0,2,0,0,8,4,0,7,3] [] Required := by
  refine priced 10003 [(526,p 0x32629231482a992628f2c518828c2),(527,p 0x326292314826990628d2c518828c2)] ?_
  decide +kernel

theorem step26073 : Forces 13 101 9 [1,5,0,0,2,0,0,0,4,8,7,3] [] Required := by
  refine priced 10003 [(541,p 0xcaa890628f2c518828c2),(540,p 0xaa278e628d2c318818c2),(270,p 0x9a278e628d1c318818c2),(541,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11860 : Forces 13 101 8 [1,5,0,0,2,0,0,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step26067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26068⟩, step26069⟩, True.intro⟩, step26070⟩, step26071⟩, step26072⟩, True.intro⟩, step26073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5023 : Forces 13 101 7 [1,5,0,0,2,0,0,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step11853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11854⟩, step11855⟩, True.intro⟩, step11856⟩, step11857⟩, step11858⟩, True.intro⟩, step11859⟩, step11860⟩, True.intro⟩
  decide +kernel

theorem step1842 : Forces 13 101 6 [1,5,0,0,2,0,0,0,4,0,0,3] [] Required := by
  refine advance 0 2 ?_ step5023
  decide +kernel

theorem step5024 : Forces 13 101 7 [1,0,5,0,2,0,0,0,4,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f1483162882),(1,p 0x1964c5249a688e628d1083122082),(1,p 0x19314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step26074 : Forces 13 101 9 [1,6,5,0,2,0,0,0,4,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step26075 : Forces 13 101 9 [1,6,5,8,2,0,0,0,4,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step26076 : Forces 13 101 9 [1,6,5,0,2,8,0,0,4,0,0,3] [] Required := by
  refine priced 10000 [(556,p 0x659314932a92730939478c41862083102),(277,p 0x65931492a990730839468c41852082902),(556,p 0x65529492239ce),(833,p 0x19294a2239ce),(556,p 0x64a52839ce)] ?_
  decide +kernel

theorem step26077 : Forces 13 101 9 [1,6,5,0,2,0,8,0,4,0,0,3] [] Required := by
  refine priced 10001 [(566,p 0x659314932520e4c931478c41852082902),(377,p 0x65931492a4a0e44731468a41852082902),(95,p 0x1964c524992838f1cc5162906),(566,p 0xcaa529221081a318a)] ?_
  decide +kernel

theorem step26078 : Forces 13 101 9 [1,6,5,0,2,0,0,8,4,0,0,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step26079 : Forces 13 101 9 [1,6,5,0,2,0,0,0,4,8,0,3] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step26080 : Forces 13 101 9 [1,6,5,0,2,0,0,0,4,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step11861 : Forces 13 101 8 [1,6,5,0,2,0,0,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step26074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26075⟩, True.intro⟩, step26076⟩, step26077⟩, step26078⟩, True.intro⟩, step26079⟩, step26080⟩, True.intro⟩
  decide +kernel

theorem step5025 : Forces 13 101 7 [1,6,5,0,2,0,0,0,4,0,0,3] [] Required := by
  refine advance 0 2 ?_ step11861
  decide +kernel

theorem step5026 : Forces 13 101 7 [1,0,5,6,2,0,0,0,4,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149329a6418a1cc4162882),(1,p 0x6593149269a2398a18c4122082),(1,p 0xc98a51344f18c50e1882)] ?_
  decide +kernel

theorem step5027 : Forces 13 101 7 [1,0,5,0,2,6,0,0,4,0,0,3] [] Required := by
  refine priced 10003 [(522,p 0xcb2629265524e612728f1c831a3082),(150,p 0xcb2629265524e612728d1883162882),(298,p 0xcb262924d11ce60e728b14830e1882),(448,p 0xcae52924cf1ce60e1882),(149,p 0xc94a5111ce70e1882)] ?_
  decide +kernel

theorem step5028 : Forces 13 101 7 [1,0,5,0,2,0,6,0,4,0,0,3] [] Required := by
  refine priced 9999 [(526,p 0xcb262925ca41c992628f1883162882),(1053,p 0xcb25a924c941c78e628b14830e1882),(789,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5029 : Forces 13 101 7 [1,0,5,0,2,0,0,6,4,0,0,3] [] Required := by
  refine priced 10002 [(1000,p 0xcb2629231482a990628d1883162882),(167,p 0x62d64d11cc50e1882)] ?_
  decide +kernel

theorem step5030 : Forces 13 101 7 [1,0,5,0,2,0,0,0,4,6,0,3] [] Required := by
  refine priced 50 [(1,p 0xc98b50c5a4cb2a94628f1c831a3082),(2,p 0xc98b50c5a4caa990628d1883162882),(4,p 0xc98b50c5a49a278e628b14830e1882)] ?_
  decide +kernel

theorem step11862 : Forces 13 101 8 [1,0,5,0,2,0,0,0,4,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step109384 : Forces 13 101 11 [1,7,5,0,2,0,0,0,4,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step109385 : Forces 13 101 11 [1,7,5,10,2,0,0,0,4,0,6,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step109386 : Forces 13 101 11 [1,7,5,0,2,10,0,0,4,0,6,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step176073 : Forces 13 101 12 [1,7,5,0,2,0,10,0,4,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176074 : Forces 13 101 12 [1,7,5,11,2,0,10,0,4,0,6,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step176075 : Forces 13 101 12 [1,7,5,0,2,11,10,0,4,0,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step176076 : Forces 13 101 12 [1,7,5,0,2,0,10,11,4,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step176077 : Forces 13 101 12 [1,7,5,0,2,0,10,0,4,11,6,3] [] Required := by
  refine priced 33 [(1,p 0x2a4a0e3c731468a41852082902),(1,p 0x264a0e3c731458a41852082902),(8,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step109387 : Forces 13 101 11 [1,7,5,0,2,0,10,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step176073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176074⟩, True.intro⟩, step176075⟩, True.intro⟩, step176076⟩, True.intro⟩, step176077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109388 : Forces 13 101 11 [1,7,5,0,2,0,0,10,4,0,6,3] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c931468c41852082902),(527,p 0x19314918a4134c931468a41852082902)] ?_
  decide +kernel

theorem step109389 : Forces 13 101 11 [1,7,5,0,2,0,0,0,4,10,6,3] [] Required := by
  refine priced 10003 [(145,p 0x5d33c731468c41852082902),(290,p 0x5d33c731468a41852082902),(145,p 0x4d13c731468a41852082902),(2319,p 0x4d13c63142908)] ?_
  decide +kernel

theorem step57252 : Forces 13 101 10 [1,7,5,0,2,0,0,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step109384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109385⟩, True.intro⟩, step109386⟩, step109387⟩, step109388⟩, True.intro⟩, step109389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26081 : Forces 13 101 9 [1,7,5,0,2,0,0,0,4,0,6,3] [] Required := by
  refine advance 10 12 ?_ step57252
  decide +kernel

theorem step11863 : Forces 13 101 8 [1,7,5,0,2,0,0,0,4,0,6,3] [] Required := by
  refine advance 0 2 ?_ step26081
  decide +kernel

theorem step11864 : Forces 13 101 8 [1,0,5,7,2,0,0,0,4,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11865 : Forces 13 101 8 [1,0,5,0,2,7,0,0,4,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step11866 : Forces 13 101 8 [1,0,5,0,2,0,7,0,4,0,6,3] [] Required := by
  refine priced 10000 [(312,p 0x32629264b41c992628f1c83162882),(313,p 0x3262925ca41c992628f1c83162882),(625,p 0x3262924c941c78e628b14830e1882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step11867 : Forces 13 101 8 [1,0,5,0,2,0,0,7,4,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11868 : Forces 13 101 8 [1,0,5,0,2,0,0,0,4,7,6,3] [] Required := by
  refine priced 10002 [(75,p 0xcaa990628f1883162882),(298,p 0xcaa990628f1483162882),(75,p 0xca6990628f1483162882),(74,p 0xca6890628f1483162882),(299,p 0xca6890628d1483162882),(75,p 0xaa2890628d1483161882),(149,p 0x2689e398a18840e1882),(373,p 0x2289e398a14840e1882),(149,p 0x2279e318a14840e1882),(75,p 0x1ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step5031 : Forces 13 101 7 [1,0,5,0,2,0,0,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step11862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11863⟩, True.intro⟩, step11864⟩, True.intro⟩, step11865⟩, step11866⟩, step11867⟩, True.intro⟩, step11868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1843 : Forces 13 101 6 [1,0,5,0,2,0,0,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step5024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5025⟩, True.intro⟩, step5026⟩, True.intro⟩, step5027⟩, step5028⟩, step5029⟩, True.intro⟩, step5030⟩, step5031⟩, True.intro⟩
  decide +kernel

theorem step1844 : Forces 13 101 6 [1,0,0,5,2,0,0,0,4,0,0,3] [] Required := by
  refine priced 9999 [(329,p 0x1964c524caa89062883106962882),(66,p 0x1964c524ca689062883105962882),(263,p 0x1964c524ca689062873105962882),(66,p 0x1964c524aa689062873105962882),(197,p 0x1964c524aa688e62873105962882),(197,p 0x1964c5249a688e62873105922082),(724,p 0x32529444f18c60a1082)] ?_
  decide +kernel

theorem step1845 : Forces 13 101 6 [1,0,0,0,2,5,0,0,4,0,0,3] [] Required := by
  refine priced 10004 [(349,p 0x1964c524cae51cc24e51e69a3082),(349,p 0x1964c524caa49cc24e51e69a3082),(465,p 0x1964b52499e39cc1ce51638e1882),(232,p 0xc5ac38a1082)] ?_
  decide +kernel

end Pure13L101
