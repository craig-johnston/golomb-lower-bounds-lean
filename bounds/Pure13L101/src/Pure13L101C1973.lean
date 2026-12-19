import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20467 : Forces 13 101 8 [3,1,0,0,6,0,0,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20468 : Forces 13 101 8 [3,1,7,0,6,0,0,0,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb262925534c831468a41852082902),(1,p 0x32a94a4913c63182108),(1,p 0x64a52889e318c)] ?_
  decide +kernel

theorem step46890 : Forces 13 101 9 [3,1,0,7,6,0,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831439882c518828c2),(1,p 0xcb262924d3447314318824418820c2),(1,p 0x19314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step46891 : Forces 13 101 9 [3,1,8,7,6,0,0,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step46892 : Forces 13 101 9 [3,1,0,7,6,8,0,0,5,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step46893 : Forces 13 101 9 [3,1,0,7,6,0,8,0,5,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step46894 : Forces 13 101 9 [3,1,0,7,6,0,0,8,5,0,0,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step46895 : Forces 13 101 9 [3,1,0,7,6,0,0,0,5,8,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step96214 : Forces 13 101 10 [3,1,0,7,6,0,0,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step96215 : Forces 13 101 10 [3,1,9,7,6,0,0,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step96216 : Forces 13 101 10 [3,1,0,7,6,9,0,0,5,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x19314932a92730839439c834618828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step96217 : Forces 13 101 10 [3,1,0,7,6,0,9,0,5,0,8,2] [] Required := by
  refine priced 9997 [(588,p 0x19314932520e4c831439882c518828c2),(588,p 0x1931492a4a0e44731439882c518820c2),(589,p 0x318c)] ?_
  decide +kernel

theorem step96218 : Forces 13 101 10 [3,1,0,7,6,0,0,9,5,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step96219 : Forces 13 101 10 [3,1,0,7,6,0,0,0,5,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x65544731439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step46896 : Forces 13 101 9 [3,1,0,7,6,0,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96215⟩, True.intro⟩, True.intro⟩, step96216⟩, step96217⟩, step96218⟩, True.intro⟩, step96219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20469 : Forces 13 101 8 [3,1,0,7,6,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step46890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46891⟩, True.intro⟩, True.intro⟩, step46892⟩, step46893⟩, step46894⟩, True.intro⟩, step46895⟩, step46896⟩, True.intro⟩
  decide +kernel

theorem step46897 : Forces 13 101 9 [3,1,0,0,6,7,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step46898 : Forces 13 101 9 [3,1,8,0,6,7,0,0,5,0,0,2] [] Required := by
  refine priced 10004 [(185,p 0x659314932a94730939478e41872083102),(371,p 0x659314932a94730939478c41862083102),(185,p 0x65931492a992730839478c41862083102),(1296,p 0x65529492239ce)] ?_
  decide +kernel

theorem step46899 : Forces 13 101 9 [3,1,0,8,6,7,0,0,5,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step96220 : Forces 13 101 10 [3,1,0,0,6,7,8,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step96221 : Forces 13 101 10 [3,1,9,0,6,7,8,0,5,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step96222 : Forces 13 101 10 [3,1,0,9,6,7,8,0,5,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step96223 : Forces 13 101 10 [3,1,0,0,6,7,8,9,5,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0xcb26292314814a38f34518828c2),(294,p 0x659314916a40f2c518828c2),(294,p 0x659314916a40d2c518828c2),(589,p 0x32c94a48b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step161052 : Forces 13 101 11 [3,1,0,0,6,7,8,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step161053 : Forces 13 101 11 [3,1,10,0,6,7,8,0,5,9,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step161054 : Forces 13 101 11 [3,1,0,10,6,7,8,0,5,9,0,2] [] Required := by
  refine priced 10001 [(435,p 0xc98b50c5a4c9483894184a0a34618828c2),(217,p 0x64c5a862d254941c4a0c2c518820c2),(218,p 0x64c5a862d254941c4a0c24418820c2),(434,p 0x3262d43169264a0e24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step161055 : Forces 13 101 11 [3,1,0,0,6,7,8,10,5,9,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step161056 : Forces 13 101 11 [3,1,0,0,6,7,8,0,5,9,10,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step96224 : Forces 13 101 10 [3,1,0,0,6,7,8,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step161052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161053⟩, step161054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161055⟩, True.intro⟩, True.intro⟩, step161056⟩, True.intro⟩
  decide +kernel

theorem step161057 : Forces 13 101 11 [3,1,0,0,6,7,8,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step161058 : Forces 13 101 11 [3,1,10,0,6,7,8,0,5,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161059 : Forces 13 101 11 [3,1,0,10,6,7,8,0,5,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step161060 : Forces 13 101 11 [3,1,0,0,6,7,8,10,5,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step161061 : Forces 13 101 11 [3,1,0,0,6,7,8,0,5,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step96225 : Forces 13 101 10 [3,1,0,0,6,7,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step161057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161058⟩, step161059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161060⟩, True.intro⟩, step161061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46900 : Forces 13 101 9 [3,1,0,0,6,7,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step96220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96221⟩, step96222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96223⟩, True.intro⟩, step96224⟩, step96225⟩, True.intro⟩
  decide +kernel

theorem step46901 : Forces 13 101 9 [3,1,0,0,6,7,0,8,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step46902 : Forces 13 101 9 [3,1,0,0,6,7,0,0,5,8,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step96226 : Forces 13 101 10 [3,1,0,0,6,7,0,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step96227 : Forces 13 101 10 [3,1,9,0,6,7,0,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step245893 : Forces 13 101 12 [3,1,0,9,6,7,0,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step245894 : Forces 13 101 12 [3,1,11,9,6,7,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step245895 : Forces 13 101 12 [3,1,0,9,6,7,11,0,5,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x64c524c9483894184a0a34618830c2)] ?_
  decide +kernel

theorem step245896 : Forces 13 101 12 [3,1,0,9,6,7,0,11,5,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xc98a48c520a92730839439c834618828c2)] ?_
  decide +kernel

theorem step341922 : Forces 13 101 13 [3,1,0,9,6,7,0,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step341923 : Forces 13 101 13 [3,1,12,9,6,7,0,0,5,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step341924 : Forces 13 101 13 [3,1,0,9,6,7,12,0,5,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step341925 : Forces 13 101 13 [3,1,0,9,6,7,0,12,5,11,8,2] [] Required := by
  refine priced 11 [(1,p 0xa92730939439c834618828c2)] ?_
  decide +kernel

theorem step245897 : Forces 13 101 12 [3,1,0,9,6,7,0,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step341922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341924⟩, step341925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161062 : Forces 13 101 11 [3,1,0,9,6,7,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step245893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245895⟩, step245896⟩, True.intro⟩, step245897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96228 : Forces 13 101 10 [3,1,0,9,6,7,0,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161062
  decide +kernel

theorem step245898 : Forces 13 101 12 [3,1,0,0,6,7,9,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step245899 : Forces 13 101 12 [3,1,11,0,6,7,9,0,5,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step341926 : Forces 13 101 13 [3,1,0,11,6,7,9,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341927 : Forces 13 101 13 [3,1,12,11,6,7,9,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step341928 : Forces 13 101 13 [3,1,0,11,6,7,9,12,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step341929 : Forces 13 101 13 [3,1,0,11,6,7,9,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step245900 : Forces 13 101 12 [3,1,0,11,6,7,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step341926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341928⟩, True.intro⟩, step341929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245901 : Forces 13 101 12 [3,1,0,0,6,7,9,11,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step245902 : Forces 13 101 12 [3,1,0,0,6,7,9,0,5,11,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161063 : Forces 13 101 11 [3,1,0,0,6,7,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step245898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245899⟩, step245900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245901⟩, True.intro⟩, step245902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96229 : Forces 13 101 10 [3,1,0,0,6,7,9,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161063
  decide +kernel

theorem step245903 : Forces 13 101 12 [3,1,0,0,6,7,0,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245904 : Forces 13 101 12 [3,1,11,0,6,7,0,9,5,0,8,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520a92730939478c41862083102),(715,p 0x16a50739c2108),(1428,p 0xa52839ce)] ?_
  decide +kernel

theorem step245905 : Forces 13 101 12 [3,1,0,11,6,7,0,9,5,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xc98a48c520a92730839439c834618828c2)] ?_
  decide +kernel

theorem step245906 : Forces 13 101 12 [3,1,0,0,6,7,11,9,5,0,8,2] [] Required := by
  refine priced 9998 [(238,p 0x326292314814a38f34618828c2),(714,p 0x326292314814a38f2c518828c2),(477,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step341930 : Forces 13 101 13 [3,1,0,0,6,7,0,9,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step341931 : Forces 13 101 13 [3,1,12,0,6,7,0,9,5,11,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step341932 : Forces 13 101 13 [3,1,0,12,6,7,0,9,5,11,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step341933 : Forces 13 101 13 [3,1,0,0,6,7,12,9,5,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step245907 : Forces 13 101 12 [3,1,0,0,6,7,0,9,5,11,8,2] [] Required := by
  refine splitGap ?_ step341930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341931⟩, step341932⟩, True.intro⟩, True.intro⟩, step341933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161064 : Forces 13 101 11 [3,1,0,0,6,7,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step245903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245904⟩, step245905⟩, True.intro⟩, True.intro⟩, step245906⟩, True.intro⟩, True.intro⟩, step245907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96230 : Forces 13 101 10 [3,1,0,0,6,7,0,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161064
  decide +kernel

theorem step96231 : Forces 13 101 10 [3,1,0,0,6,7,0,0,5,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x5511ce60e728d1c318818c2),(1,p 0x54f1ce60e728d1c318818c2),(1,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46903 : Forces 13 101 9 [3,1,0,0,6,7,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96227⟩, step96228⟩, True.intro⟩, True.intro⟩, step96229⟩, step96230⟩, True.intro⟩, step96231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20470 : Forces 13 101 8 [3,1,0,0,6,7,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step46897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46898⟩, step46899⟩, True.intro⟩, True.intro⟩, step46900⟩, step46901⟩, True.intro⟩, step46902⟩, step46903⟩, True.intro⟩
  decide +kernel

theorem step46904 : Forces 13 101 9 [3,1,0,0,6,0,7,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step161065 : Forces 13 101 11 [3,1,8,0,6,0,7,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step161066 : Forces 13 101 11 [3,1,8,10,6,0,7,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step161067 : Forces 13 101 11 [3,1,8,0,6,10,7,0,5,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a495290712830941478c41862082902),(1429,p 0x32a94a4884202108),(1428,p 0x64a5284210)] ?_
  decide +kernel

theorem step161068 : Forces 13 101 11 [3,1,8,0,6,0,7,10,5,0,0,2] [] Required := by
  refine priced 10000 [(227,p 0x32c98a48c520528e4c931468a41852082902),(682,p 0x32c98a48a520528e4c831468a41852082902),(227,p 0xcaa52923c63142108),(1591,p 0xc94a5063182108),(228,p 0x64a528318c)] ?_
  decide +kernel

theorem step161069 : Forces 13 101 11 [3,1,8,0,6,0,7,0,5,10,0,2] [] Required := by
  refine priced 9998 [(882,p 0x3262d431692a520e4c831468a41852082902),(294,p 0x3262d431692a4a0e44731458a41852082102),(295,p 0x18b588420318c),(1176,p 0xc5ac318c)] ?_
  decide +kernel

theorem step161070 : Forces 13 101 11 [3,1,8,0,6,0,7,0,5,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step96232 : Forces 13 101 10 [3,1,8,0,6,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step161065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161066⟩, True.intro⟩, step161067⟩, True.intro⟩, step161068⟩, True.intro⟩, step161069⟩, step161070⟩, True.intro⟩
  decide +kernel

theorem step46905 : Forces 13 101 9 [3,1,8,0,6,0,7,0,5,0,0,2] [] Required := by
  refine advance 1 3 ?_ step96232
  decide +kernel

theorem step46906 : Forces 13 101 9 [3,1,0,8,6,0,7,0,5,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step96233 : Forces 13 101 10 [3,1,0,0,6,8,7,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step96234 : Forces 13 101 10 [3,1,9,0,6,8,7,0,5,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a499290714830941478c41862083102),(715,p 0x32a94a4884202108),(714,p 0x325294)] ?_
  decide +kernel

theorem step96235 : Forces 13 101 10 [3,1,0,9,6,8,7,0,5,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step96236 : Forces 13 101 10 [3,1,0,0,6,8,7,9,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step96237 : Forces 13 101 10 [3,1,0,0,6,8,7,0,5,9,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step161071 : Forces 13 101 11 [3,1,0,0,6,8,7,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step161072 : Forces 13 101 11 [3,1,10,0,6,8,7,0,5,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161073 : Forces 13 101 11 [3,1,0,10,6,8,7,0,5,0,9,2] [] Required := by
  refine priced 9997 [(196,p 0xc98a499310716830a4144a083c718838c2),(784,p 0x64c524a928389418420a2c518828c2),(1569,p 0x5294)] ?_
  decide +kernel

theorem step161074 : Forces 13 101 11 [3,1,0,0,6,8,7,10,5,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step161075 : Forces 13 101 11 [3,1,0,0,6,8,7,0,5,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step96238 : Forces 13 101 10 [3,1,0,0,6,8,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step161071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161072⟩, step161073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161074⟩, True.intro⟩, step161075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46907 : Forces 13 101 9 [3,1,0,0,6,8,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step96233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96234⟩, step96235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96236⟩, True.intro⟩, step96237⟩, step96238⟩, True.intro⟩
  decide +kernel

theorem step46908 : Forces 13 101 9 [3,1,0,0,6,0,7,8,5,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step96239 : Forces 13 101 10 [3,1,0,0,6,0,7,0,5,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96240 : Forces 13 101 10 [3,1,9,0,6,0,7,0,5,8,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step96241 : Forces 13 101 10 [3,1,0,9,6,0,7,0,5,8,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d431692e520e4c831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step161076 : Forces 13 101 11 [3,1,0,0,6,9,7,0,5,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step161077 : Forces 13 101 11 [3,1,10,0,6,9,7,0,5,8,0,2] [] Required := by
  refine priced 9998 [(714,p 0x19316a18b495290712830941478c41862082902),(1429,p 0x18b5884202108),(1428,p 0xc5ac4210)] ?_
  decide +kernel

theorem step161078 : Forces 13 101 11 [3,1,0,10,6,9,7,0,5,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step161079 : Forces 13 101 11 [3,1,0,0,6,9,7,10,5,8,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step161080 : Forces 13 101 11 [3,1,0,0,6,9,7,0,5,8,10,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step96242 : Forces 13 101 10 [3,1,0,0,6,9,7,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step161076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161077⟩, step161078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161079⟩, True.intro⟩, True.intro⟩, step161080⟩, True.intro⟩
  decide +kernel

theorem step96243 : Forces 13 101 10 [3,1,0,0,6,0,7,9,5,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step96244 : Forces 13 101 10 [3,1,0,0,6,0,7,0,5,8,9,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d24418818c2)] ?_
  decide +kernel

theorem step46909 : Forces 13 101 9 [3,1,0,0,6,0,7,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step96239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96240⟩, step96241⟩, True.intro⟩, step96242⟩, True.intro⟩, step96243⟩, True.intro⟩, True.intro⟩, step96244⟩, True.intro⟩
  decide +kernel

theorem step96245 : Forces 13 101 10 [3,1,0,0,6,0,7,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96246 : Forces 13 101 10 [3,1,9,0,6,0,7,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step245908 : Forces 13 101 12 [3,1,0,9,6,0,7,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step245909 : Forces 13 101 12 [3,1,11,9,6,0,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step341934 : Forces 13 101 13 [3,1,0,9,6,11,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341935 : Forces 13 101 13 [3,1,12,9,6,11,7,0,5,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step341936 : Forces 13 101 13 [3,1,0,9,6,11,7,12,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step341937 : Forces 13 101 13 [3,1,0,9,6,11,7,0,5,12,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step245910 : Forces 13 101 12 [3,1,0,9,6,11,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step341934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341936⟩, True.intro⟩, step341937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245911 : Forces 13 101 12 [3,1,0,9,6,0,7,11,5,0,8,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e4c9314418834618828c2),(4,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x318c1c318818c2)] ?_
  decide +kernel

theorem step341938 : Forces 13 101 13 [3,1,0,9,6,0,7,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step341939 : Forces 13 101 13 [3,1,12,9,6,0,7,0,5,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step341940 : Forces 13 101 13 [3,1,0,9,6,12,7,0,5,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step341941 : Forces 13 101 13 [3,1,0,9,6,0,7,12,5,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step245912 : Forces 13 101 12 [3,1,0,9,6,0,7,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step341938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341939⟩, True.intro⟩, True.intro⟩, step341940⟩, True.intro⟩, step341941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161081 : Forces 13 101 11 [3,1,0,9,6,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step245908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245909⟩, True.intro⟩, True.intro⟩, step245910⟩, True.intro⟩, step245911⟩, True.intro⟩, step245912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96247 : Forces 13 101 10 [3,1,0,9,6,0,7,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161081
  decide +kernel

theorem step245913 : Forces 13 101 12 [3,1,0,0,6,9,7,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step245914 : Forces 13 101 12 [3,1,11,0,6,9,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step341942 : Forces 13 101 13 [3,1,0,11,6,9,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step341943 : Forces 13 101 13 [3,1,12,11,6,9,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step341944 : Forces 13 101 13 [3,1,0,11,6,9,7,12,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step341945 : Forces 13 101 13 [3,1,0,11,6,9,7,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step245915 : Forces 13 101 12 [3,1,0,11,6,9,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step341942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341944⟩, True.intro⟩, step341945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245916 : Forces 13 101 12 [3,1,0,0,6,9,7,11,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step245917 : Forces 13 101 12 [3,1,0,0,6,9,7,0,5,11,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161082 : Forces 13 101 11 [3,1,0,0,6,9,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step245913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245914⟩, step245915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245916⟩, True.intro⟩, step245917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96248 : Forces 13 101 10 [3,1,0,0,6,9,7,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161082
  decide +kernel

theorem step96249 : Forces 13 101 10 [3,1,0,0,6,0,7,9,5,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step245918 : Forces 13 101 12 [3,1,0,0,6,0,7,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step245919 : Forces 13 101 12 [3,1,11,0,6,0,7,0,5,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458841842082102),(1,p 0x1321071e398a2c420c2104),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step245920 : Forces 13 101 12 [3,1,0,11,6,0,7,0,5,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step245921 : Forces 13 101 12 [3,1,0,0,6,11,7,0,5,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step245922 : Forces 13 101 12 [3,1,0,0,6,0,7,11,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step161083 : Forces 13 101 11 [3,1,0,0,6,0,7,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step245918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245919⟩, step245920⟩, True.intro⟩, step245921⟩, True.intro⟩, step245922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96250 : Forces 13 101 10 [3,1,0,0,6,0,7,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step161083
  decide +kernel

theorem step46910 : Forces 13 101 9 [3,1,0,0,6,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96246⟩, step96247⟩, True.intro⟩, step96248⟩, True.intro⟩, step96249⟩, True.intro⟩, step96250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20471 : Forces 13 101 8 [3,1,0,0,6,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step46904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46905⟩, step46906⟩, True.intro⟩, step46907⟩, True.intro⟩, step46908⟩, True.intro⟩, step46909⟩, step46910⟩, True.intro⟩
  decide +kernel

theorem step20472 : Forces 13 101 8 [3,1,0,0,6,0,0,7,5,0,0,2] [] Required := by
  refine priced 10000 [(270,p 0xcb2629231482a992628f34618830c2),(451,p 0xcb2629231482a992628d2c518828c2),(270,p 0xcb2629231482a990628d2c518828c2),(90,p 0x64a52879a318a1c318818c2),(90,p 0xb5ac318c)] ?_
  decide +kernel

theorem step46911 : Forces 13 101 9 [3,1,0,0,6,0,0,0,5,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step46912 : Forces 13 101 9 [3,1,8,0,6,0,0,0,5,7,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step46913 : Forces 13 101 9 [3,1,0,8,6,0,0,0,5,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a862d26554c8314398834618828c2),(1,p 0x64c5a862d265544731439882c518828c2),(2,p 0x316b1e318c)] ?_
  decide +kernel

theorem step96251 : Forces 13 101 10 [3,1,0,0,6,8,0,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step96252 : Forces 13 101 10 [3,1,9,0,6,8,0,0,5,7,0,2] [] Required := by
  refine priced 9999 [(588,p 0x3262d4316932a94730939478c41862083102),(98,p 0x3262d431692a990730739468c41862083102),(589,p 0xc96b5113c73982108),(588,p 0x325ad444739c2108),(588,p 0x316b2239ce)] ?_
  decide +kernel

theorem step96253 : Forces 13 101 10 [3,1,0,9,6,8,0,0,5,7,0,2] [] Required := by
  refine priced 9999 [(143,p 0x3262d4316932a92730939439c834618830c2),(143,p 0x3262d4316932a92730839439c834618828c2),(285,p 0x3262d431692a990730739439c824418820c2),(1000,p 0x19316a18b4954c739839ca24418818c2)] ?_
  decide +kernel

theorem step161084 : Forces 13 101 11 [3,1,0,0,6,8,9,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step161085 : Forces 13 101 11 [3,1,10,0,6,8,9,0,5,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step161086 : Forces 13 101 11 [3,1,0,10,6,8,9,0,5,7,0,2] [] Required := by
  refine priced 10001 [(556,p 0xc98b50c5a4c948389418420a2c518828c2),(370,p 0x64c5a862d254941c420c2c518828c2),(555,p 0x3262d4316926420e1c318818c2)] ?_
  decide +kernel

theorem step161087 : Forces 13 101 11 [3,1,0,0,6,8,9,10,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step161088 : Forces 13 101 11 [3,1,0,0,6,8,9,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step96254 : Forces 13 101 10 [3,1,0,0,6,8,9,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step161084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161085⟩, step161086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161087⟩, True.intro⟩, True.intro⟩, step161088⟩, True.intro⟩
  decide +kernel

theorem step96255 : Forces 13 101 10 [3,1,0,0,6,8,0,9,5,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step96256 : Forces 13 101 10 [3,1,0,0,6,8,0,0,5,7,9,2] [] Required := by
  refine priced 9 [(1,p 0x5511ce60e728d1c318818c2),(1,p 0x54f1ce60e728d1c318818c2),(1,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46914 : Forces 13 101 9 [3,1,0,0,6,8,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step96251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96252⟩, step96253⟩, True.intro⟩, True.intro⟩, step96254⟩, step96255⟩, True.intro⟩, True.intro⟩, step96256⟩, True.intro⟩
  decide +kernel

theorem step96257 : Forces 13 101 10 [3,1,0,0,6,0,8,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96258 : Forces 13 101 10 [3,1,9,0,6,0,8,0,5,7,0,2] [] Required := by
  refine priced 10003 [(536,p 0x3262d431692a520e4c831468a41852082902),(893,p 0x3262d431692a4a0e3c731458841842082102),(714,p 0xc5ac42103c63142108)] ?_
  decide +kernel

theorem step96259 : Forces 13 101 10 [3,1,0,9,6,0,8,0,5,7,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316932520e4c831439882c518828c2),(444,p 0x3262d431692a4a0e44731439882c518828c2),(889,p 0xb5ac318c)] ?_
  decide +kernel

theorem step161089 : Forces 13 101 11 [3,1,0,0,6,9,8,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step161090 : Forces 13 101 11 [3,1,10,0,6,9,8,0,5,7,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b499290714830941478c41862083102),(2777,p 0x18b5884202108)] ?_
  decide +kernel

theorem step161091 : Forces 13 101 11 [3,1,0,10,6,9,8,0,5,7,0,2] [] Required := by
  refine priced 10001 [(556,p 0xc98b50c5a4c948389418420a2c518828c2),(370,p 0x64c5a862d254941c420c2c518828c2),(555,p 0x3262d4316926420e1c318818c2)] ?_
  decide +kernel

theorem step161092 : Forces 13 101 11 [3,1,0,0,6,9,8,10,5,7,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step161093 : Forces 13 101 11 [3,1,0,0,6,9,8,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step96260 : Forces 13 101 10 [3,1,0,0,6,9,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step161089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161090⟩, step161091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161092⟩, True.intro⟩, True.intro⟩, step161093⟩, True.intro⟩
  decide +kernel

theorem step96261 : Forces 13 101 10 [3,1,0,0,6,0,8,9,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step96262 : Forces 13 101 10 [3,1,0,0,6,0,8,0,5,7,9,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d24418818c2)] ?_
  decide +kernel

theorem step46915 : Forces 13 101 9 [3,1,0,0,6,0,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step96257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96258⟩, step96259⟩, True.intro⟩, step96260⟩, True.intro⟩, step96261⟩, True.intro⟩, True.intro⟩, step96262⟩, True.intro⟩
  decide +kernel

theorem step46916 : Forces 13 101 9 [3,1,0,0,6,0,0,8,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step46917 : Forces 13 101 9 [3,1,0,0,6,0,0,0,5,7,8,2] [] Required := by
  refine priced 5 [(1,p 0xaa678e628d24418818c2)] ?_
  decide +kernel

theorem step20473 : Forces 13 101 8 [3,1,0,0,6,0,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step46911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46912⟩, step46913⟩, True.intro⟩, step46914⟩, step46915⟩, step46916⟩, True.intro⟩, True.intro⟩, step46917⟩, True.intro⟩
  decide +kernel

end Pure13L101
