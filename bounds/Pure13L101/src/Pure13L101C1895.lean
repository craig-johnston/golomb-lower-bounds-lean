import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step94371 : Forces 13 101 10 [3,1,0,5,0,0,0,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step94372 : Forces 13 101 10 [3,1,9,5,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step158630 : Forces 13 101 11 [3,1,0,5,9,0,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step158631 : Forces 13 101 11 [3,1,10,5,9,0,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step242289 : Forces 13 101 12 [3,1,0,5,9,10,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step242290 : Forces 13 101 12 [3,1,11,5,9,10,0,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step337924 : Forces 13 101 13 [3,1,0,5,9,10,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337925 : Forces 13 101 13 [3,1,12,5,9,10,11,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step337926 : Forces 13 101 13 [3,1,0,5,9,10,11,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step337927 : Forces 13 101 13 [3,1,0,5,9,10,11,0,7,12,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step242291 : Forces 13 101 12 [3,1,0,5,9,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step337924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337926⟩, True.intro⟩, step337927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337928 : Forces 13 101 13 [3,1,0,5,9,10,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337929 : Forces 13 101 13 [3,1,12,5,9,10,0,11,7,0,6,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step397831 : Forces 13 101 14 [3,1,0,5,9,10,12,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397832 : Forces 13 101 14 [3,1,13,5,9,10,12,11,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step397833 : Forces 13 101 14 [3,1,0,5,9,10,12,11,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step337930 : Forces 13 101 13 [3,1,0,5,9,10,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step397831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337931 : Forces 13 101 13 [3,1,0,5,9,10,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242292 : Forces 13 101 12 [3,1,0,5,9,10,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step337928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337930⟩, True.intro⟩, True.intro⟩, step337931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242293 : Forces 13 101 12 [3,1,0,5,9,10,0,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step158632 : Forces 13 101 11 [3,1,0,5,9,10,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step242289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242291⟩, step242292⟩, True.intro⟩, step242293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242294 : Forces 13 101 12 [3,1,0,5,9,0,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242295 : Forces 13 101 12 [3,1,11,5,9,0,10,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step337932 : Forces 13 101 13 [3,1,0,5,9,11,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337933 : Forces 13 101 13 [3,1,12,5,9,11,10,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step397834 : Forces 13 101 14 [3,1,0,5,9,11,10,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397835 : Forces 13 101 14 [3,1,13,5,9,11,10,12,7,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step397836 : Forces 13 101 14 [3,1,0,5,9,11,10,12,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step337934 : Forces 13 101 13 [3,1,0,5,9,11,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step397834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337935 : Forces 13 101 13 [3,1,0,5,9,11,10,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step242296 : Forces 13 101 12 [3,1,0,5,9,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step337932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337934⟩, True.intro⟩, step337935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337936 : Forces 13 101 13 [3,1,0,5,9,0,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337937 : Forces 13 101 13 [3,1,12,5,9,0,10,11,7,0,6,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337938 : Forces 13 101 13 [3,1,0,5,9,12,10,11,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step337939 : Forces 13 101 13 [3,1,0,5,9,0,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242297 : Forces 13 101 12 [3,1,0,5,9,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step337936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337937⟩, True.intro⟩, True.intro⟩, step337938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337940 : Forces 13 101 13 [3,1,0,5,9,0,10,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step337941 : Forces 13 101 13 [3,1,12,5,9,0,10,0,7,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337942 : Forces 13 101 13 [3,1,0,5,9,12,10,0,7,11,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step337943 : Forces 13 101 13 [3,1,0,5,9,0,10,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step242298 : Forces 13 101 12 [3,1,0,5,9,0,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step337940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337941⟩, True.intro⟩, True.intro⟩, step337942⟩, True.intro⟩, step337943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158633 : Forces 13 101 11 [3,1,0,5,9,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step242294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242295⟩, True.intro⟩, True.intro⟩, step242296⟩, True.intro⟩, step242297⟩, True.intro⟩, step242298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242299 : Forces 13 101 12 [3,1,0,5,9,0,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step242300 : Forces 13 101 12 [3,1,11,5,9,0,0,10,7,0,6,2] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step337944 : Forces 13 101 13 [3,1,0,5,9,11,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337945 : Forces 13 101 13 [3,1,12,5,9,11,0,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step397837 : Forces 13 101 14 [3,1,0,5,9,11,12,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397838 : Forces 13 101 14 [3,1,13,5,9,11,12,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step397839 : Forces 13 101 14 [3,1,0,5,9,11,12,10,7,13,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step337946 : Forces 13 101 13 [3,1,0,5,9,11,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step397837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337947 : Forces 13 101 13 [3,1,0,5,9,11,0,10,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step242301 : Forces 13 101 12 [3,1,0,5,9,11,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step337944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337946⟩, True.intro⟩, True.intro⟩, step337947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337948 : Forces 13 101 13 [3,1,0,5,9,0,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337949 : Forces 13 101 13 [3,1,12,5,9,0,11,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337950 : Forces 13 101 13 [3,1,0,5,9,12,11,10,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step337951 : Forces 13 101 13 [3,1,0,5,9,0,11,10,7,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step242302 : Forces 13 101 12 [3,1,0,5,9,0,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step337948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337949⟩, True.intro⟩, True.intro⟩, step337950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242303 : Forces 13 101 12 [3,1,0,5,9,0,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158634 : Forces 13 101 11 [3,1,0,5,9,0,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step242299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242300⟩, True.intro⟩, True.intro⟩, step242301⟩, step242302⟩, True.intro⟩, True.intro⟩, step242303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158635 : Forces 13 101 11 [3,1,0,5,9,0,0,0,7,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step94373 : Forces 13 101 10 [3,1,0,5,9,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step158630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158631⟩, True.intro⟩, True.intro⟩, step158632⟩, step158633⟩, step158634⟩, True.intro⟩, step158635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158636 : Forces 13 101 11 [3,1,0,5,0,9,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158637 : Forces 13 101 11 [3,1,10,5,0,9,0,0,7,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step242304 : Forces 13 101 12 [3,1,0,5,10,9,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step242305 : Forces 13 101 12 [3,1,11,5,10,9,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step337952 : Forces 13 101 13 [3,1,0,5,10,9,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337953 : Forces 13 101 13 [3,1,12,5,10,9,11,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step337954 : Forces 13 101 13 [3,1,0,5,10,9,11,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step337955 : Forces 13 101 13 [3,1,0,5,10,9,11,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step242306 : Forces 13 101 12 [3,1,0,5,10,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step337952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337954⟩, True.intro⟩, step337955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337956 : Forces 13 101 13 [3,1,0,5,10,9,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337957 : Forces 13 101 13 [3,1,12,5,10,9,0,11,7,0,6,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step397840 : Forces 13 101 14 [3,1,0,5,10,9,12,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397841 : Forces 13 101 14 [3,1,13,5,10,9,12,11,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step397842 : Forces 13 101 14 [3,1,0,5,10,9,12,11,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step337958 : Forces 13 101 13 [3,1,0,5,10,9,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step397840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337959 : Forces 13 101 13 [3,1,0,5,10,9,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242307 : Forces 13 101 12 [3,1,0,5,10,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step337956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337958⟩, True.intro⟩, True.intro⟩, step337959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242308 : Forces 13 101 12 [3,1,0,5,10,9,0,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step158638 : Forces 13 101 11 [3,1,0,5,10,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step242304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242306⟩, step242307⟩, True.intro⟩, step242308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242309 : Forces 13 101 12 [3,1,0,5,0,9,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step242310 : Forces 13 101 12 [3,1,11,5,0,9,10,0,7,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step337960 : Forces 13 101 13 [3,1,0,5,11,9,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337961 : Forces 13 101 13 [3,1,12,5,11,9,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step337962 : Forces 13 101 13 [3,1,0,5,11,9,10,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step337963 : Forces 13 101 13 [3,1,0,5,11,9,10,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step242311 : Forces 13 101 12 [3,1,0,5,11,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step337960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337962⟩, True.intro⟩, step337963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337964 : Forces 13 101 13 [3,1,0,5,0,9,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337965 : Forces 13 101 13 [3,1,12,5,0,9,10,11,7,0,6,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337966 : Forces 13 101 13 [3,1,0,5,12,9,10,11,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step337967 : Forces 13 101 13 [3,1,0,5,0,9,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242312 : Forces 13 101 12 [3,1,0,5,0,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step337964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337965⟩, True.intro⟩, step337966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242313 : Forces 13 101 12 [3,1,0,5,0,9,10,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step158639 : Forces 13 101 11 [3,1,0,5,0,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step242309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242310⟩, True.intro⟩, step242311⟩, True.intro⟩, True.intro⟩, step242312⟩, True.intro⟩, step242313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242314 : Forces 13 101 12 [3,1,0,5,0,9,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242315 : Forces 13 101 12 [3,1,11,5,0,9,0,10,7,0,6,2] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step337968 : Forces 13 101 13 [3,1,0,5,11,9,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337969 : Forces 13 101 13 [3,1,12,5,11,9,0,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step397843 : Forces 13 101 14 [3,1,0,5,11,9,12,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397844 : Forces 13 101 14 [3,1,13,5,11,9,12,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step397845 : Forces 13 101 14 [3,1,0,5,11,9,12,10,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step337970 : Forces 13 101 13 [3,1,0,5,11,9,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step397843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337971 : Forces 13 101 13 [3,1,0,5,11,9,0,10,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step242316 : Forces 13 101 12 [3,1,0,5,11,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step337968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337970⟩, True.intro⟩, True.intro⟩, step337971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337972 : Forces 13 101 13 [3,1,0,5,0,9,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337973 : Forces 13 101 13 [3,1,12,5,0,9,11,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337974 : Forces 13 101 13 [3,1,0,5,12,9,11,10,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step337975 : Forces 13 101 13 [3,1,0,5,0,9,11,10,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step242317 : Forces 13 101 12 [3,1,0,5,0,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step337972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337973⟩, True.intro⟩, step337974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242318 : Forces 13 101 12 [3,1,0,5,0,9,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158640 : Forces 13 101 11 [3,1,0,5,0,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step242314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242315⟩, True.intro⟩, step242316⟩, True.intro⟩, step242317⟩, True.intro⟩, True.intro⟩, step242318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242319 : Forces 13 101 12 [3,1,0,5,0,9,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242320 : Forces 13 101 12 [3,1,11,5,0,9,0,0,7,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step242321 : Forces 13 101 12 [3,1,0,5,11,9,0,0,7,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step337976 : Forces 13 101 13 [3,1,0,5,0,9,11,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337977 : Forces 13 101 13 [3,1,12,5,0,9,11,0,7,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step337978 : Forces 13 101 13 [3,1,0,5,12,9,11,0,7,10,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step337979 : Forces 13 101 13 [3,1,0,5,0,9,11,12,7,10,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step242322 : Forces 13 101 12 [3,1,0,5,0,9,11,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step337976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337977⟩, True.intro⟩, step337978⟩, True.intro⟩, True.intro⟩, step337979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242323 : Forces 13 101 12 [3,1,0,5,0,9,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step158641 : Forces 13 101 11 [3,1,0,5,0,9,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step242319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242320⟩, True.intro⟩, step242321⟩, True.intro⟩, step242322⟩, step242323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94374 : Forces 13 101 10 [3,1,0,5,0,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step158636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158637⟩, True.intro⟩, step158638⟩, True.intro⟩, step158639⟩, step158640⟩, True.intro⟩, step158641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158642 : Forces 13 101 11 [3,1,0,5,0,0,9,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step158643 : Forces 13 101 11 [3,1,10,5,0,0,9,0,7,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step242324 : Forces 13 101 12 [3,1,0,5,10,0,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242325 : Forces 13 101 12 [3,1,11,5,10,0,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step337980 : Forces 13 101 13 [3,1,0,5,10,11,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337981 : Forces 13 101 13 [3,1,12,5,10,11,9,0,7,0,6,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step337982 : Forces 13 101 13 [3,1,0,5,10,11,9,12,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step337983 : Forces 13 101 13 [3,1,0,5,10,11,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step242326 : Forces 13 101 12 [3,1,0,5,10,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step337980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337982⟩, True.intro⟩, step337983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337984 : Forces 13 101 13 [3,1,0,5,10,0,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337985 : Forces 13 101 13 [3,1,12,5,10,0,9,11,7,0,6,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337986 : Forces 13 101 13 [3,1,0,5,10,12,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step337987 : Forces 13 101 13 [3,1,0,5,10,0,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step242327 : Forces 13 101 12 [3,1,0,5,10,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step337984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337985⟩, True.intro⟩, True.intro⟩, step337986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337988 : Forces 13 101 13 [3,1,0,5,10,0,9,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step337989 : Forces 13 101 13 [3,1,12,5,10,0,9,0,7,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step397846 : Forces 13 101 14 [3,1,0,5,10,12,9,0,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step397847 : Forces 13 101 14 [3,1,13,5,10,12,9,0,7,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step397848 : Forces 13 101 14 [3,1,0,5,10,12,9,13,7,11,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step337990 : Forces 13 101 13 [3,1,0,5,10,12,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step397846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337991 : Forces 13 101 13 [3,1,0,5,10,0,9,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step242328 : Forces 13 101 12 [3,1,0,5,10,0,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step337988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337989⟩, True.intro⟩, True.intro⟩, step337990⟩, True.intro⟩, step337991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158644 : Forces 13 101 11 [3,1,0,5,10,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step242324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242325⟩, True.intro⟩, True.intro⟩, step242326⟩, True.intro⟩, step242327⟩, True.intro⟩, step242328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242329 : Forces 13 101 12 [3,1,0,5,0,10,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step242330 : Forces 13 101 12 [3,1,11,5,0,10,9,0,7,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step337992 : Forces 13 101 13 [3,1,0,5,11,10,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337993 : Forces 13 101 13 [3,1,12,5,11,10,9,0,7,0,6,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step337994 : Forces 13 101 13 [3,1,0,5,11,10,9,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step337995 : Forces 13 101 13 [3,1,0,5,11,10,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step242331 : Forces 13 101 12 [3,1,0,5,11,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step337992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337994⟩, True.intro⟩, step337995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337996 : Forces 13 101 13 [3,1,0,5,0,10,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337997 : Forces 13 101 13 [3,1,12,5,0,10,9,11,7,0,6,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337998 : Forces 13 101 13 [3,1,0,5,12,10,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step337999 : Forces 13 101 13 [3,1,0,5,0,10,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step242332 : Forces 13 101 12 [3,1,0,5,0,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step337996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337997⟩, True.intro⟩, step337998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242333 : Forces 13 101 12 [3,1,0,5,0,10,9,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step158645 : Forces 13 101 11 [3,1,0,5,0,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step242329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242330⟩, True.intro⟩, step242331⟩, True.intro⟩, True.intro⟩, step242332⟩, True.intro⟩, step242333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242334 : Forces 13 101 12 [3,1,0,5,0,0,9,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step242335 : Forces 13 101 12 [3,1,11,5,0,0,9,10,7,0,6,2] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step338000 : Forces 13 101 13 [3,1,0,5,11,0,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338001 : Forces 13 101 13 [3,1,12,5,11,0,9,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step397849 : Forces 13 101 14 [3,1,0,5,11,12,9,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397850 : Forces 13 101 14 [3,1,13,5,11,12,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step397851 : Forces 13 101 14 [3,1,0,5,11,12,9,10,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step338002 : Forces 13 101 13 [3,1,0,5,11,12,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step397849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338003 : Forces 13 101 13 [3,1,0,5,11,0,9,10,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step242336 : Forces 13 101 12 [3,1,0,5,11,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step338000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338001⟩, True.intro⟩, True.intro⟩, step338002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338004 : Forces 13 101 13 [3,1,0,5,0,11,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step338005 : Forces 13 101 13 [3,1,12,5,0,11,9,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step338006 : Forces 13 101 13 [3,1,0,5,12,11,9,10,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step338007 : Forces 13 101 13 [3,1,0,5,0,11,9,10,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step242337 : Forces 13 101 12 [3,1,0,5,0,11,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step338004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338005⟩, True.intro⟩, step338006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242338 : Forces 13 101 12 [3,1,0,5,0,0,9,10,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step158646 : Forces 13 101 11 [3,1,0,5,0,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step242334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242335⟩, True.intro⟩, step242336⟩, step242337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242339 : Forces 13 101 12 [3,1,0,5,0,0,9,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step242340 : Forces 13 101 12 [3,1,11,5,0,0,9,0,7,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step242341 : Forces 13 101 12 [3,1,0,5,11,0,9,0,7,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step338008 : Forces 13 101 13 [3,1,0,5,0,11,9,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step338009 : Forces 13 101 13 [3,1,12,5,0,11,9,0,7,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step338010 : Forces 13 101 13 [3,1,0,5,12,11,9,0,7,10,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step338011 : Forces 13 101 13 [3,1,0,5,0,11,9,12,7,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step242342 : Forces 13 101 12 [3,1,0,5,0,11,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step338008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338009⟩, True.intro⟩, step338010⟩, True.intro⟩, True.intro⟩, step338011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242343 : Forces 13 101 12 [3,1,0,5,0,0,9,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step158647 : Forces 13 101 11 [3,1,0,5,0,0,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step242339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242340⟩, True.intro⟩, step242341⟩, step242342⟩, True.intro⟩, step242343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94375 : Forces 13 101 10 [3,1,0,5,0,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step158642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158643⟩, True.intro⟩, step158644⟩, step158645⟩, True.intro⟩, step158646⟩, True.intro⟩, step158647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158648 : Forces 13 101 11 [3,1,0,5,0,0,0,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step158649 : Forces 13 101 11 [3,1,10,5,0,0,0,9,7,0,6,2] [] Required := by
  refine collision 1 4 7 9 16 ?_
  decide +kernel

theorem step242344 : Forces 13 101 12 [3,1,0,5,10,0,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step242345 : Forces 13 101 12 [3,1,11,5,10,0,0,9,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step338012 : Forces 13 101 13 [3,1,0,5,10,11,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step338013 : Forces 13 101 13 [3,1,12,5,10,11,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338014 : Forces 13 101 13 [3,1,0,5,10,11,12,9,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step338015 : Forces 13 101 13 [3,1,0,5,10,11,0,9,7,12,6,2] [] Required := by
  refine priced 9 [(1,p 0xa92730739439c82c518828c2)] ?_
  decide +kernel

theorem step242346 : Forces 13 101 12 [3,1,0,5,10,11,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step338012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338014⟩, True.intro⟩, True.intro⟩, step338015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338016 : Forces 13 101 13 [3,1,0,5,10,0,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338017 : Forces 13 101 13 [3,1,12,5,10,0,11,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338018 : Forces 13 101 13 [3,1,0,5,10,12,11,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338019 : Forces 13 101 13 [3,1,0,5,10,0,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step242347 : Forces 13 101 12 [3,1,0,5,10,0,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step338016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338017⟩, True.intro⟩, True.intro⟩, step338018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242348 : Forces 13 101 12 [3,1,0,5,10,0,0,9,7,11,6,2] [] Required := by
  refine priced 10001 [(769,p 0x154c831439882c518828c2),(385,p 0x1344731431882c518820c2)] ?_
  decide +kernel

theorem step158650 : Forces 13 101 11 [3,1,0,5,10,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step242344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242345⟩, True.intro⟩, True.intro⟩, step242346⟩, step242347⟩, True.intro⟩, True.intro⟩, step242348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242349 : Forces 13 101 12 [3,1,0,5,0,10,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242350 : Forces 13 101 12 [3,1,11,5,0,10,0,9,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step242351 : Forces 13 101 12 [3,1,0,5,11,10,0,9,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step338020 : Forces 13 101 13 [3,1,0,5,0,10,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step338021 : Forces 13 101 13 [3,1,12,5,0,10,11,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338022 : Forces 13 101 13 [3,1,0,5,12,10,11,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338023 : Forces 13 101 13 [3,1,0,5,0,10,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step242352 : Forces 13 101 12 [3,1,0,5,0,10,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step338020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338021⟩, True.intro⟩, step338022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242353 : Forces 13 101 12 [3,1,0,5,0,10,0,9,7,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158651 : Forces 13 101 11 [3,1,0,5,0,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step242349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242350⟩, True.intro⟩, step242351⟩, True.intro⟩, step242352⟩, True.intro⟩, True.intro⟩, step242353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242354 : Forces 13 101 12 [3,1,0,5,0,0,10,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step242355 : Forces 13 101 12 [3,1,11,5,0,0,10,9,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step242356 : Forces 13 101 12 [3,1,0,5,11,0,10,9,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step338024 : Forces 13 101 13 [3,1,0,5,0,11,10,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step338025 : Forces 13 101 13 [3,1,12,5,0,11,10,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step397852 : Forces 13 101 14 [3,1,0,5,12,11,10,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397853 : Forces 13 101 14 [3,1,13,5,12,11,10,9,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step397854 : Forces 13 101 14 [3,1,0,5,12,11,10,9,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step338026 : Forces 13 101 13 [3,1,0,5,12,11,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step397852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338027 : Forces 13 101 13 [3,1,0,5,0,11,10,9,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step242357 : Forces 13 101 12 [3,1,0,5,0,11,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step338024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338025⟩, True.intro⟩, step338026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242358 : Forces 13 101 12 [3,1,0,5,0,0,10,9,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step158652 : Forces 13 101 11 [3,1,0,5,0,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step242354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242355⟩, True.intro⟩, step242356⟩, step242357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158653 : Forces 13 101 11 [3,1,0,5,0,0,0,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step94376 : Forces 13 101 10 [3,1,0,5,0,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step158648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158649⟩, True.intro⟩, step158650⟩, step158651⟩, step158652⟩, True.intro⟩, True.intro⟩, step158653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94377 : Forces 13 101 10 [3,1,0,5,0,0,0,0,7,9,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xaa679e314824418820c2),(1666,p 0x2279a294a)] ?_
  decide +kernel

theorem step46009 : Forces 13 101 9 [3,1,0,5,0,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94372⟩, True.intro⟩, step94373⟩, step94374⟩, step94375⟩, step94376⟩, True.intro⟩, step94377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20241 : Forces 13 101 8 [3,1,0,5,0,0,0,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46009
  decide +kernel

end Pure13L101
