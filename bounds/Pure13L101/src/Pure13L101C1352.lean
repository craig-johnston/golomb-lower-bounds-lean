import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38869 : Forces 13 101 9 [1,4,0,0,7,0,6,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step38870 : Forces 13 101 9 [1,4,8,0,7,0,6,3,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x65954a4a0524e44831458a41842082102),(2,p 0x32a9294863182108)] ?_
  decide +kernel

theorem step38871 : Forces 13 101 9 [1,4,0,8,7,0,6,3,0,0,0,2] [] Required := by
  refine priced 10001 [(741,p 0x65964c4a0524e4c831441882c518828c2),(370,p 0x65954a4a04a4e44831431882c518828c2),(741,p 0x325294)] ?_
  decide +kernel

theorem step38872 : Forces 13 101 9 [1,4,0,0,7,8,6,3,0,0,0,2] [] Required := by
  refine priced 9999 [(204,p 0x65964c4a0624e312616929344818840c2),(204,p 0x65964c4a0624e29261492933c618830c2),(1225,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step38873 : Forces 13 101 9 [1,4,0,0,7,0,6,3,8,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x659314918a40c51c992628f2c518828c2),(1,p 0x659314914a40a51c992628f2c518828c2),(2,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step142081 : Forces 13 101 11 [1,4,0,0,7,0,6,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step220035 : Forces 13 101 12 [1,4,10,0,7,0,6,3,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step220036 : Forces 13 101 12 [1,4,10,11,7,0,6,3,0,8,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step220037 : Forces 13 101 12 [1,4,10,0,7,11,6,3,0,8,0,2] [] Required := by
  refine priced 10001 [(1250,p 0x64c5a8a94940949c58a41842082102),(417,p 0x64c5a8a94940949c2908),(833,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step220038 : Forces 13 101 12 [1,4,10,0,7,0,6,3,11,8,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step313267 : Forces 13 101 13 [1,4,10,0,7,0,6,3,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step313268 : Forces 13 101 13 [1,4,10,12,7,0,6,3,0,8,11,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step313269 : Forces 13 101 13 [1,4,10,0,7,12,6,3,0,8,11,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step313270 : Forces 13 101 13 [1,4,10,0,7,0,6,3,12,8,11,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step220039 : Forces 13 101 12 [1,4,10,0,7,0,6,3,0,8,11,2] [] Required := by
  refine splitGap ?_ step313267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313268⟩, True.intro⟩, step313269⟩, True.intro⟩, True.intro⟩, step313270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142082 : Forces 13 101 11 [1,4,10,0,7,0,6,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step220035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220036⟩, True.intro⟩, step220037⟩, True.intro⟩, True.intro⟩, step220038⟩, True.intro⟩, step220039⟩, True.intro⟩
  decide +kernel

theorem step220040 : Forces 13 101 12 [1,4,0,10,7,0,6,3,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step220041 : Forces 13 101 12 [1,4,11,10,7,0,6,3,0,8,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step220042 : Forces 13 101 12 [1,4,0,10,7,11,6,3,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step220043 : Forces 13 101 12 [1,4,0,10,7,0,6,3,11,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step313271 : Forces 13 101 13 [1,4,0,10,7,0,6,3,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313272 : Forces 13 101 13 [1,4,12,10,7,0,6,3,0,8,11,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step313273 : Forces 13 101 13 [1,4,0,10,7,12,6,3,0,8,11,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step313274 : Forces 13 101 13 [1,4,0,10,7,0,6,3,12,8,11,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step220044 : Forces 13 101 12 [1,4,0,10,7,0,6,3,0,8,11,2] [] Required := by
  refine splitGap ?_ step313271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313272⟩, True.intro⟩, True.intro⟩, step313273⟩, True.intro⟩, True.intro⟩, step313274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142083 : Forces 13 101 11 [1,4,0,10,7,0,6,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step220040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220041⟩, True.intro⟩, True.intro⟩, step220042⟩, True.intro⟩, True.intro⟩, step220043⟩, True.intro⟩, step220044⟩, True.intro⟩
  decide +kernel

theorem step142084 : Forces 13 101 11 [1,4,0,0,7,10,6,3,0,8,0,2] [] Required := by
  refine priced 9993 [(265,p 0x3262d464c4a0624e312614929344818840c2),(177,p 0x3262d464c4a0624e292612929134518828c2),(1151,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step142085 : Forces 13 101 11 [1,4,0,0,7,0,6,3,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step220045 : Forces 13 101 12 [1,4,0,0,7,0,6,3,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step383927 : Forces 13 101 14 [1,4,11,0,7,0,6,3,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step383928 : Forces 13 101 14 [1,4,11,13,7,0,6,3,0,8,10,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step383929 : Forces 13 101 14 [1,4,11,0,7,13,6,3,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step383930 : Forces 13 101 14 [1,4,11,0,7,0,6,3,13,8,10,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step313275 : Forces 13 101 13 [1,4,11,0,7,0,6,3,0,8,10,2] [] Required := by
  refine splitGap ?_ step383927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383928⟩, True.intro⟩, step383929⟩, True.intro⟩, True.intro⟩, step383930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220046 : Forces 13 101 12 [1,4,11,0,7,0,6,3,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step313275
  decide +kernel

theorem step220047 : Forces 13 101 12 [1,4,0,11,7,0,6,3,0,8,10,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step220048 : Forces 13 101 12 [1,4,0,0,7,11,6,3,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step220049 : Forces 13 101 12 [1,4,0,0,7,0,6,3,11,8,10,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step142086 : Forces 13 101 11 [1,4,0,0,7,0,6,3,0,8,10,2] [] Required := by
  refine splitGap ?_ step220045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220046⟩, step220047⟩, True.intro⟩, step220048⟩, True.intro⟩, True.intro⟩, step220049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81422 : Forces 13 101 10 [1,4,0,0,7,0,6,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step142081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142082⟩, step142083⟩, True.intro⟩, step142084⟩, True.intro⟩, True.intro⟩, step142085⟩, True.intro⟩, step142086⟩, True.intro⟩
  decide +kernel

theorem step38874 : Forces 13 101 9 [1,4,0,0,7,0,6,3,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step81422
  decide +kernel

theorem step220050 : Forces 13 101 12 [1,4,0,0,7,0,6,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step313276 : Forces 13 101 13 [1,4,11,0,7,0,6,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step383931 : Forces 13 101 14 [1,4,11,12,7,0,6,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383932 : Forces 13 101 14 [1,4,11,12,7,13,6,3,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step383933 : Forces 13 101 14 [1,4,11,12,7,0,6,3,13,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step383934 : Forces 13 101 14 [1,4,11,12,7,0,6,3,0,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step313277 : Forces 13 101 13 [1,4,11,12,7,0,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step383931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383932⟩, True.intro⟩, True.intro⟩, step383933⟩, step383934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383935 : Forces 13 101 14 [1,4,11,0,7,12,6,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step383936 : Forces 13 101 14 [1,4,11,13,7,12,6,3,0,0,8,2] [] Required := by
  refine collision 1 4 4 8 28 ?_
  decide +kernel

theorem step383937 : Forces 13 101 14 [1,4,11,0,7,12,6,3,13,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step383938 : Forces 13 101 14 [1,4,11,0,7,12,6,3,0,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step313278 : Forces 13 101 13 [1,4,11,0,7,12,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step383935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383937⟩, step383938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313279 : Forces 13 101 13 [1,4,11,0,7,0,6,3,12,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step383939 : Forces 13 101 14 [1,4,11,0,7,0,6,3,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step383940 : Forces 13 101 14 [1,4,11,13,7,0,6,3,0,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step383941 : Forces 13 101 14 [1,4,11,0,7,13,6,3,0,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step383942 : Forces 13 101 14 [1,4,11,0,7,0,6,3,13,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step313280 : Forces 13 101 13 [1,4,11,0,7,0,6,3,0,12,8,2] [] Required := by
  refine splitGap ?_ step383939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383940⟩, True.intro⟩, step383941⟩, True.intro⟩, True.intro⟩, step383942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220051 : Forces 13 101 12 [1,4,11,0,7,0,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step313276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313277⟩, True.intro⟩, step313278⟩, True.intro⟩, True.intro⟩, step313279⟩, step313280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313281 : Forces 13 101 13 [1,4,0,11,7,0,6,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383943 : Forces 13 101 14 [1,4,12,11,7,0,6,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383944 : Forces 13 101 14 [1,4,12,11,7,13,6,3,0,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x195494a04a4e)] ?_
  decide +kernel

theorem step383945 : Forces 13 101 14 [1,4,12,11,7,0,6,3,13,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step383946 : Forces 13 101 14 [1,4,12,11,7,0,6,3,0,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step313282 : Forces 13 101 13 [1,4,12,11,7,0,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step383943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383944⟩, True.intro⟩, True.intro⟩, step383945⟩, step383946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313283 : Forces 13 101 13 [1,4,0,11,7,12,6,3,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step313284 : Forces 13 101 13 [1,4,0,11,7,0,6,3,12,0,8,2] [] Required := by
  refine priced 9997 [(294,p 0xc98a48c520628e4c9314418834518828c2),(294,p 0xc98a48c520628e4c931441882c518828c2),(294,p 0xc98a48c520528e4c931441882c518828c2),(1765,p 0x18c6)] ?_
  decide +kernel

theorem step383947 : Forces 13 101 14 [1,4,0,11,7,0,6,3,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383948 : Forces 13 101 14 [1,4,13,11,7,0,6,3,0,12,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step383949 : Forces 13 101 14 [1,4,0,11,7,13,6,3,0,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step383950 : Forces 13 101 14 [1,4,0,11,7,0,6,3,13,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step313285 : Forces 13 101 13 [1,4,0,11,7,0,6,3,0,12,8,2] [] Required := by
  refine splitGap ?_ step383947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383948⟩, True.intro⟩, True.intro⟩, step383949⟩, True.intro⟩, True.intro⟩, step383950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220052 : Forces 13 101 12 [1,4,0,11,7,0,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step313281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313282⟩, True.intro⟩, True.intro⟩, step313283⟩, True.intro⟩, True.intro⟩, step313284⟩, step313285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313286 : Forces 13 101 13 [1,4,0,0,7,11,6,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step313287 : Forces 13 101 13 [1,4,12,0,7,11,6,3,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step383951 : Forces 13 101 14 [1,4,0,12,7,11,6,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step383952 : Forces 13 101 14 [1,4,13,12,7,11,6,3,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step383953 : Forces 13 101 14 [1,4,0,12,7,11,6,3,13,0,8,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e2c518828c2),(833,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step421902 : Forces 13 101 15 [1,4,0,12,7,11,6,3,0,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421903 : Forces 13 101 15 [1,4,14,12,7,11,6,3,0,13,8,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step421904 : Forces 13 101 15 [1,4,0,12,7,11,6,3,14,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step383954 : Forces 13 101 14 [1,4,0,12,7,11,6,3,0,13,8,2] [] Required := by
  refine splitGap ?_ step421902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313288 : Forces 13 101 13 [1,4,0,12,7,11,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step383951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383953⟩, step383954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313289 : Forces 13 101 13 [1,4,0,0,7,11,6,3,12,0,8,2] [] Required := by
  refine priced 33 [(1,p 0x64c5246290314714a3112c518828c2),(2,p 0x326292314814a3912c518828c2),(6,p 0x18c6)] ?_
  decide +kernel

theorem step313290 : Forces 13 101 13 [1,4,0,0,7,11,6,3,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step220053 : Forces 13 101 12 [1,4,0,0,7,11,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step313286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313287⟩, step313288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313289⟩, step313290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220054 : Forces 13 101 12 [1,4,0,0,7,0,6,3,11,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c99262912c518828c2)] ?_
  decide +kernel

theorem step313291 : Forces 13 101 13 [1,4,0,0,7,0,6,3,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step383955 : Forces 13 101 14 [1,4,12,0,7,0,6,3,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421905 : Forces 13 101 15 [1,4,12,13,7,0,6,3,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421906 : Forces 13 101 15 [1,4,12,13,7,14,6,3,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step421907 : Forces 13 101 15 [1,4,12,13,7,0,6,3,14,11,8,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step383956 : Forces 13 101 14 [1,4,12,13,7,0,6,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step421905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421906⟩, True.intro⟩, True.intro⟩, step421907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383957 : Forces 13 101 14 [1,4,12,0,7,13,6,3,0,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step383958 : Forces 13 101 14 [1,4,12,0,7,0,6,3,13,11,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step313292 : Forces 13 101 13 [1,4,12,0,7,0,6,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step383955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383956⟩, True.intro⟩, step383957⟩, True.intro⟩, True.intro⟩, step383958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313293 : Forces 13 101 13 [1,4,0,12,7,0,6,3,0,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step313294 : Forces 13 101 13 [1,4,0,0,7,12,6,3,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step313295 : Forces 13 101 13 [1,4,0,0,7,0,6,3,12,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step220055 : Forces 13 101 12 [1,4,0,0,7,0,6,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step313291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313292⟩, step313293⟩, True.intro⟩, step313294⟩, True.intro⟩, True.intro⟩, step313295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142087 : Forces 13 101 11 [1,4,0,0,7,0,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step220050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220051⟩, step220052⟩, True.intro⟩, step220053⟩, True.intro⟩, True.intro⟩, step220054⟩, step220055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81423 : Forces 13 101 10 [1,4,0,0,7,0,6,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step142087
  decide +kernel

theorem step38875 : Forces 13 101 9 [1,4,0,0,7,0,6,3,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step81423
  decide +kernel

theorem step17437 : Forces 13 101 8 [1,4,0,0,7,0,6,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38870⟩, step38871⟩, True.intro⟩, step38872⟩, True.intro⟩, True.intro⟩, step38873⟩, step38874⟩, step38875⟩, True.intro⟩
  decide +kernel

theorem step38876 : Forces 13 101 9 [1,4,0,0,0,7,6,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step38877 : Forces 13 101 9 [1,4,8,0,0,7,6,3,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step38878 : Forces 13 101 9 [1,4,0,8,0,7,6,3,0,0,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x65954a4a04a4e252622314824418820c2),(1666,p 0x325294)] ?_
  decide +kernel

theorem step38879 : Forces 13 101 9 [1,4,0,0,8,7,6,3,0,0,0,2] [] Required := by
  refine priced 9999 [(204,p 0x65964c4a0624e312616929344818840c2),(204,p 0x65964c4a0624e29261492933c618830c2),(1225,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step38880 : Forces 13 101 9 [1,4,0,0,0,7,6,3,8,0,0,2] [] Required := by
  refine priced 9997 [(119,p 0x659314918a40c51c628c55344818840c2),(238,p 0x32c96a48a520528e44f24418820c2),(833,p 0x32c94a48a520528e44b24418820c2),(1429,p 0x64a52859218c6)] ?_
  decide +kernel

theorem step142088 : Forces 13 101 11 [1,4,0,0,0,7,6,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step142089 : Forces 13 101 11 [1,4,10,0,0,7,6,3,0,8,0,2] [] Required := by
  refine priced 9996 [(172,p 0x3262d464c4a0624e31262a99041882084102),(345,p 0x3262d454a4a0524e25262268841842082102),(345,p 0x19316a2a525025271e58841842082102),(2586,p 0x62d62529162108)] ?_
  decide +kernel

theorem step142090 : Forces 13 101 11 [1,4,0,10,0,7,6,3,0,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d454a4a0524e252622314824418820c2),(834,p 0x19316a2a5250252722314824418820c2)] ?_
  decide +kernel

theorem step142091 : Forces 13 101 11 [1,4,0,0,10,7,6,3,0,8,0,2] [] Required := by
  refine priced 9993 [(265,p 0x3262d464c4a0624e312614929344818840c2),(177,p 0x3262d464c4a0624e292612929134518828c2),(1151,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step142092 : Forces 13 101 11 [1,4,0,0,0,7,6,3,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step220056 : Forces 13 101 12 [1,4,0,0,0,7,6,3,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step220057 : Forces 13 101 12 [1,4,11,0,0,7,6,3,0,8,10,2] [] Required := by
  refine collision 0 3 5 8 16 ?_
  decide +kernel

theorem step421908 : Forces 13 101 15 [1,4,0,11,0,7,6,3,0,8,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step421909 : Forces 13 101 15 [1,4,14,11,0,7,6,3,0,8,10,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step440119 : Forces 13 101 16 [1,4,0,11,14,7,6,3,0,8,10,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440120 : Forces 13 101 16 [1,4,15,11,14,7,6,3,0,8,10,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step440121 : Forces 13 101 16 [1,4,0,11,14,7,6,3,15,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step421910 : Forces 13 101 15 [1,4,0,11,14,7,6,3,0,8,10,2] [] Required := by
  refine splitGap ?_ step440119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421911 : Forces 13 101 15 [1,4,0,11,0,7,6,3,14,8,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step383959 : Forces 13 101 14 [1,4,0,11,0,7,6,3,0,8,10,2] [] Required := by
  refine splitGap ?_ step421908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421909⟩, True.intro⟩, step421910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313296 : Forces 13 101 13 [1,4,0,11,0,7,6,3,0,8,10,2] [] Required := by
  refine advance 5 7 ?_ step383959
  decide +kernel

theorem step220058 : Forces 13 101 12 [1,4,0,11,0,7,6,3,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step313296
  decide +kernel

theorem step220059 : Forces 13 101 12 [1,4,0,0,11,7,6,3,0,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step220060 : Forces 13 101 12 [1,4,0,0,0,7,6,3,11,8,10,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step142093 : Forces 13 101 11 [1,4,0,0,0,7,6,3,0,8,10,2] [] Required := by
  refine splitGap ?_ step220056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220057⟩, step220058⟩, step220059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81424 : Forces 13 101 10 [1,4,0,0,0,7,6,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step142088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142089⟩, step142090⟩, step142091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142092⟩, True.intro⟩, step142093⟩, True.intro⟩
  decide +kernel

theorem step38881 : Forces 13 101 9 [1,4,0,0,0,7,6,3,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step81424
  decide +kernel

theorem step220061 : Forces 13 101 12 [1,4,0,0,0,7,6,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step220062 : Forces 13 101 12 [1,4,11,0,0,7,6,3,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 16 ?_
  decide +kernel

theorem step313297 : Forces 13 101 13 [1,4,0,11,0,7,6,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step313298 : Forces 13 101 13 [1,4,12,11,0,7,6,3,0,0,8,2] [] Required := by
  refine collision 1 3 5 8 16 ?_
  decide +kernel

theorem step313299 : Forces 13 101 13 [1,4,0,11,12,7,6,3,0,0,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x32a94940949c4a4c24418820c2),(1666,p 0x5294)] ?_
  decide +kernel

theorem step313300 : Forces 13 101 13 [1,4,0,11,0,7,6,3,12,0,8,2] [] Required := by
  refine priced 5002 [(345,p 0xc98a48c520628e294626414834518828c2),(517,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step421912 : Forces 13 101 15 [1,4,0,11,0,7,6,3,0,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step421913 : Forces 13 101 15 [1,4,14,11,0,7,6,3,0,12,8,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step440122 : Forces 13 101 16 [1,4,0,11,14,7,6,3,0,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440123 : Forces 13 101 16 [1,4,15,11,14,7,6,3,0,12,8,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step440124 : Forces 13 101 16 [1,4,0,11,14,7,6,3,15,12,8,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step421914 : Forces 13 101 15 [1,4,0,11,14,7,6,3,0,12,8,2] [] Required := by
  refine splitGap ?_ step440122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421915 : Forces 13 101 15 [1,4,0,11,0,7,6,3,14,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x22394824418820c2),(1,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step383960 : Forces 13 101 14 [1,4,0,11,0,7,6,3,0,12,8,2] [] Required := by
  refine splitGap ?_ step421912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421913⟩, True.intro⟩, step421914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313301 : Forces 13 101 13 [1,4,0,11,0,7,6,3,0,12,8,2] [] Required := by
  refine advance 5 7 ?_ step383960
  decide +kernel

theorem step220063 : Forces 13 101 12 [1,4,0,11,0,7,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step313297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313298⟩, True.intro⟩, step313299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313300⟩, step313301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220064 : Forces 13 101 12 [1,4,0,0,11,7,6,3,0,0,8,2] [] Required := by
  refine priced 33 [(1,p 0x1964c4a0624e29261292912c518828c2),(6,p 0x653252812938b24318818c2)] ?_
  decide +kernel

theorem step220065 : Forces 13 101 12 [1,4,0,0,0,7,6,3,11,0,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x52942c91c318818c2),(6667,p 0x294a162108)] ?_
  decide +kernel

theorem step220066 : Forces 13 101 12 [1,4,0,0,0,7,6,3,0,11,8,2] [] Required := by
  refine priced 9999 [(370,p 0xc98940c49c524c4d12c518828c2),(1111,p 0x264a5034b1c318818c2),(1112,p 0x264a503491c318818c2)] ?_
  decide +kernel

theorem step142094 : Forces 13 101 11 [1,4,0,0,0,7,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step220061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220062⟩, step220063⟩, step220064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220065⟩, step220066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81425 : Forces 13 101 10 [1,4,0,0,0,7,6,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step142094
  decide +kernel

theorem step38882 : Forces 13 101 9 [1,4,0,0,0,7,6,3,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step81425
  decide +kernel

theorem step17438 : Forces 13 101 8 [1,4,0,0,0,7,6,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38877⟩, step38878⟩, step38879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38880⟩, step38881⟩, step38882⟩, True.intro⟩
  decide +kernel

theorem step17439 : Forces 13 101 8 [1,4,0,0,0,0,6,3,7,0,0,2] [] Required := by
  refine priced 73 [(3,p 0xcb26292314818a3934d12c518828c2),(3,p 0xcb26292314816a39344f2c518828c2),(1,p 0xc94a5112cb24318818c2),(2,p 0xc94a5112c91c318818c2),(1,p 0xc94a50f2c91c318818c2),(2,p 0x18b58d2c91c318818c2),(2,p 0xc5ac2108)] ?_
  decide +kernel

end Pure13L101
