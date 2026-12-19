import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step98939 : Forces 13 101 10 [3,5,0,0,1,0,0,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step165087 : Forces 13 101 11 [3,5,9,0,1,0,0,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step165088 : Forces 13 101 11 [3,5,9,10,1,0,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step348478 : Forces 13 101 13 [3,5,9,0,1,10,0,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step348479 : Forces 13 101 13 [3,5,9,12,1,10,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step403507 : Forces 13 101 14 [3,5,9,0,1,10,12,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403508 : Forces 13 101 14 [3,5,9,13,1,10,12,0,7,0,4,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step444431 : Forces 13 101 16 [3,5,9,0,1,10,12,13,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444432 : Forces 13 101 16 [3,5,9,15,1,10,12,13,7,0,4,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step444433 : Forces 13 101 16 [3,5,9,0,1,10,12,13,7,15,4,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step431893 : Forces 13 101 15 [3,5,9,0,1,10,12,13,7,0,4,2] [] Required := by
  refine splitGap ?_ step444431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403509 : Forces 13 101 14 [3,5,9,0,1,10,12,13,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step431893
  decide +kernel

theorem step403510 : Forces 13 101 14 [3,5,9,0,1,10,12,0,7,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step348480 : Forces 13 101 13 [3,5,9,0,1,10,12,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step403507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403509⟩, True.intro⟩, step403510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403511 : Forces 13 101 14 [3,5,9,0,1,10,0,12,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403512 : Forces 13 101 14 [3,5,9,13,1,10,0,12,7,0,4,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step444434 : Forces 13 101 16 [3,5,9,0,1,10,13,12,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444435 : Forces 13 101 16 [3,5,9,15,1,10,13,12,7,0,4,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step444436 : Forces 13 101 16 [3,5,9,0,1,10,13,12,7,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step431894 : Forces 13 101 15 [3,5,9,0,1,10,13,12,7,0,4,2] [] Required := by
  refine splitGap ?_ step444434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403513 : Forces 13 101 14 [3,5,9,0,1,10,13,12,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step431894
  decide +kernel

theorem step403514 : Forces 13 101 14 [3,5,9,0,1,10,0,12,7,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348481 : Forces 13 101 13 [3,5,9,0,1,10,0,12,7,0,4,2] [] Required := by
  refine splitGap ?_ step403511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403512⟩, True.intro⟩, True.intro⟩, step403513⟩, True.intro⟩, True.intro⟩, step403514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348482 : Forces 13 101 13 [3,5,9,0,1,10,0,0,7,12,4,2] [] Required := by
  refine priced 4 [(1,p 0x134473982908),(1,p 0x44739c2908)] ?_
  decide +kernel

theorem step252302 : Forces 13 101 12 [3,5,9,0,1,10,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step348478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348479⟩, True.intro⟩, True.intro⟩, step348480⟩, step348481⟩, True.intro⟩, step348482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165089 : Forces 13 101 11 [3,5,9,0,1,10,0,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step252302
  decide +kernel

theorem step252303 : Forces 13 101 12 [3,5,9,0,1,0,10,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252304 : Forces 13 101 12 [3,5,9,11,1,0,10,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step403515 : Forces 13 101 14 [3,5,9,0,1,11,10,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403516 : Forces 13 101 14 [3,5,9,13,1,11,10,0,7,0,4,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step444437 : Forces 13 101 16 [3,5,9,0,1,11,10,13,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444438 : Forces 13 101 16 [3,5,9,15,1,11,10,13,7,0,4,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step444439 : Forces 13 101 16 [3,5,9,0,1,11,10,13,7,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step431895 : Forces 13 101 15 [3,5,9,0,1,11,10,13,7,0,4,2] [] Required := by
  refine splitGap ?_ step444437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403517 : Forces 13 101 14 [3,5,9,0,1,11,10,13,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step431895
  decide +kernel

theorem step403518 : Forces 13 101 14 [3,5,9,0,1,11,10,0,7,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step348483 : Forces 13 101 13 [3,5,9,0,1,11,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step403515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403517⟩, True.intro⟩, step403518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252305 : Forces 13 101 12 [3,5,9,0,1,11,10,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step348483
  decide +kernel

theorem step348484 : Forces 13 101 13 [3,5,9,0,1,0,10,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348485 : Forces 13 101 13 [3,5,9,12,1,0,10,11,7,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step444440 : Forces 13 101 16 [3,5,9,0,1,12,10,11,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444441 : Forces 13 101 16 [3,5,9,15,1,12,10,11,7,0,4,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step444442 : Forces 13 101 16 [3,5,9,0,1,12,10,11,7,15,4,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step431896 : Forces 13 101 15 [3,5,9,0,1,12,10,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step444440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403519 : Forces 13 101 14 [3,5,9,0,1,12,10,11,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step431896
  decide +kernel

theorem step348486 : Forces 13 101 13 [3,5,9,0,1,12,10,11,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step403519
  decide +kernel

theorem step348487 : Forces 13 101 13 [3,5,9,0,1,0,10,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step252306 : Forces 13 101 12 [3,5,9,0,1,0,10,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step348484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348485⟩, True.intro⟩, step348486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252307 : Forces 13 101 12 [3,5,9,0,1,0,10,0,7,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step165090 : Forces 13 101 11 [3,5,9,0,1,0,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step252303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252304⟩, True.intro⟩, step252305⟩, True.intro⟩, step252306⟩, True.intro⟩, step252307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165091 : Forces 13 101 11 [3,5,9,0,1,0,0,10,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step165092 : Forces 13 101 11 [3,5,9,0,1,0,0,0,7,10,4,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step98940 : Forces 13 101 10 [3,5,9,0,1,0,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step165087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165088⟩, True.intro⟩, step165089⟩, step165090⟩, step165091⟩, True.intro⟩, step165092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98941 : Forces 13 101 10 [3,5,0,9,1,0,0,0,7,0,4,2] [] Required := by
  refine priced 10004 [(122,p 0x3262926534c8314398834518828c2),(488,p 0x3262926534c831439882c518828c2),(366,p 0x32629265344831439882c518828c2),(122,p 0x3262925533c731439882c518828c2),(365,p 0xa52879a318a)] ?_
  decide +kernel

theorem step252308 : Forces 13 101 12 [3,5,0,0,1,9,0,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step348488 : Forces 13 101 13 [3,5,11,0,1,9,0,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step348489 : Forces 13 101 13 [3,5,11,12,1,9,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step403520 : Forces 13 101 14 [3,5,11,0,1,9,12,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403521 : Forces 13 101 14 [3,5,11,13,1,9,12,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431897 : Forces 13 101 15 [3,5,11,0,1,9,12,13,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431898 : Forces 13 101 15 [3,5,11,14,1,9,12,13,7,0,4,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step431899 : Forces 13 101 15 [3,5,11,0,1,9,12,13,7,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step403522 : Forces 13 101 14 [3,5,11,0,1,9,12,13,7,0,4,2] [] Required := by
  refine splitGap ?_ step431897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403523 : Forces 13 101 14 [3,5,11,0,1,9,12,0,7,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step348490 : Forces 13 101 13 [3,5,11,0,1,9,12,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step403520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403522⟩, True.intro⟩, step403523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348491 : Forces 13 101 13 [3,5,11,0,1,9,0,12,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step348492 : Forces 13 101 13 [3,5,11,0,1,9,0,0,7,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step252309 : Forces 13 101 12 [3,5,11,0,1,9,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step348488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348489⟩, True.intro⟩, True.intro⟩, step348490⟩, step348491⟩, True.intro⟩, step348492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252310 : Forces 13 101 12 [3,5,0,11,1,9,0,0,7,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x19314932992730839439c834618830c2),(1667,p 0x294a2239ce)] ?_
  decide +kernel

theorem step348493 : Forces 13 101 13 [3,5,0,0,1,9,11,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step348494 : Forces 13 101 13 [3,5,12,0,1,9,11,0,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step348495 : Forces 13 101 13 [3,5,0,12,1,9,11,0,7,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0x64c524c9483894184a0a34618828c2),(323,p 0x64c524a928388418420a2c518828c2),(1290,p 0x5294)] ?_
  decide +kernel

theorem step403524 : Forces 13 101 14 [3,5,0,0,1,9,11,12,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step403525 : Forces 13 101 14 [3,5,13,0,1,9,11,12,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step403526 : Forces 13 101 14 [3,5,0,13,1,9,11,12,7,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step403527 : Forces 13 101 14 [3,5,0,0,1,9,11,12,7,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348496 : Forces 13 101 13 [3,5,0,0,1,9,11,12,7,0,4,2] [] Required := by
  refine splitGap ?_ step403524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403525⟩, step403526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348497 : Forces 13 101 13 [3,5,0,0,1,9,11,0,7,12,4,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step252311 : Forces 13 101 12 [3,5,0,0,1,9,11,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step348493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348494⟩, step348495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348496⟩, True.intro⟩, step348497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348498 : Forces 13 101 13 [3,5,0,0,1,9,0,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step403528 : Forces 13 101 14 [3,5,12,0,1,9,0,11,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403529 : Forces 13 101 14 [3,5,12,13,1,9,0,11,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431900 : Forces 13 101 15 [3,5,12,0,1,9,13,11,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431901 : Forces 13 101 15 [3,5,12,14,1,9,13,11,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step431902 : Forces 13 101 15 [3,5,12,0,1,9,13,11,7,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step403530 : Forces 13 101 14 [3,5,12,0,1,9,13,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step431900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403531 : Forces 13 101 14 [3,5,12,0,1,9,0,11,7,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step348499 : Forces 13 101 13 [3,5,12,0,1,9,0,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step403528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403529⟩, True.intro⟩, True.intro⟩, step403530⟩, True.intro⟩, True.intro⟩, step403531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348500 : Forces 13 101 13 [3,5,0,12,1,9,0,11,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step403532 : Forces 13 101 14 [3,5,0,0,1,9,12,11,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step403533 : Forces 13 101 14 [3,5,13,0,1,9,12,11,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step403534 : Forces 13 101 14 [3,5,0,13,1,9,12,11,7,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step403535 : Forces 13 101 14 [3,5,0,0,1,9,12,11,7,13,4,2] [] Required := by
  refine priced 9999 [(833,p 0xf2c518828c2),(834,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step348501 : Forces 13 101 13 [3,5,0,0,1,9,12,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step403532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403533⟩, step403534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348502 : Forces 13 101 13 [3,5,0,0,1,9,0,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step252312 : Forces 13 101 12 [3,5,0,0,1,9,0,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step348498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348499⟩, step348500⟩, True.intro⟩, True.intro⟩, step348501⟩, True.intro⟩, True.intro⟩, step348502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252313 : Forces 13 101 12 [3,5,0,0,1,9,0,0,7,11,4,2] [] Required := by
  refine priced 3 [(1,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step165093 : Forces 13 101 11 [3,5,0,0,1,9,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step252308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252309⟩, step252310⟩, True.intro⟩, True.intro⟩, step252311⟩, step252312⟩, True.intro⟩, step252313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98942 : Forces 13 101 10 [3,5,0,0,1,9,0,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step165093
  decide +kernel

theorem step165094 : Forces 13 101 11 [3,5,0,0,1,0,9,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252314 : Forces 13 101 12 [3,5,10,0,1,0,9,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252315 : Forces 13 101 12 [3,5,10,11,1,0,9,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step403536 : Forces 13 101 14 [3,5,10,0,1,11,9,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403537 : Forces 13 101 14 [3,5,10,13,1,11,9,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step403538 : Forces 13 101 14 [3,5,10,0,1,11,9,13,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step403539 : Forces 13 101 14 [3,5,10,0,1,11,9,0,7,13,4,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step348503 : Forces 13 101 13 [3,5,10,0,1,11,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step403536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403538⟩, True.intro⟩, step403539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252316 : Forces 13 101 12 [3,5,10,0,1,11,9,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step348503
  decide +kernel

theorem step252317 : Forces 13 101 12 [3,5,10,0,1,0,9,11,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step252318 : Forces 13 101 12 [3,5,10,0,1,0,9,0,7,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165095 : Forces 13 101 11 [3,5,10,0,1,0,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step252314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252315⟩, True.intro⟩, step252316⟩, True.intro⟩, step252317⟩, True.intro⟩, step252318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165096 : Forces 13 101 11 [3,5,0,10,1,0,9,0,7,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x193149324a0e448314398834518828c2),(527,p 0x193149324a0e44831439882c518828c2),(526,p 0x529421081a318a)] ?_
  decide +kernel

theorem step348504 : Forces 13 101 13 [3,5,0,0,1,10,9,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step348505 : Forces 13 101 13 [3,5,12,0,1,10,9,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step431903 : Forces 13 101 15 [3,5,0,12,1,10,9,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step431904 : Forces 13 101 15 [3,5,14,12,1,10,9,0,7,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step431905 : Forces 13 101 15 [3,5,0,12,1,10,9,14,7,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step431906 : Forces 13 101 15 [3,5,0,12,1,10,9,0,7,14,4,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step403540 : Forces 13 101 14 [3,5,0,12,1,10,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step431903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431905⟩, True.intro⟩, step431906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348506 : Forces 13 101 13 [3,5,0,12,1,10,9,0,7,0,4,2] [] Required := by
  refine advance 3 5 ?_ step403540
  decide +kernel

theorem step348507 : Forces 13 101 13 [3,5,0,0,1,10,9,12,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step348508 : Forces 13 101 13 [3,5,0,0,1,10,9,0,7,12,4,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step252319 : Forces 13 101 12 [3,5,0,0,1,10,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step348504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348505⟩, step348506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348507⟩, True.intro⟩, step348508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165097 : Forces 13 101 11 [3,5,0,0,1,10,9,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step252319
  decide +kernel

theorem step165098 : Forces 13 101 11 [3,5,0,0,1,0,9,10,7,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f34518828c2),(454,p 0x19314918a40a51c992628f34518828c2)] ?_
  decide +kernel

theorem step165099 : Forces 13 101 11 [3,5,0,0,1,0,9,0,7,10,4,2] [] Required := by
  refine priced 10000 [(588,p 0x64a41c890628f2c518828c2),(588,p 0x4c941c78e628d2c318818c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98943 : Forces 13 101 10 [3,5,0,0,1,0,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step165094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165095⟩, step165096⟩, True.intro⟩, step165097⟩, True.intro⟩, step165098⟩, True.intro⟩, step165099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165100 : Forces 13 101 11 [3,5,0,0,1,0,0,9,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step252320 : Forces 13 101 12 [3,5,10,0,1,0,0,9,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step252321 : Forces 13 101 12 [3,5,10,11,1,0,0,9,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step403541 : Forces 13 101 14 [3,5,10,0,1,11,0,9,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403542 : Forces 13 101 14 [3,5,10,13,1,11,0,9,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431907 : Forces 13 101 15 [3,5,10,0,1,11,13,9,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431908 : Forces 13 101 15 [3,5,10,14,1,11,13,9,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step431909 : Forces 13 101 15 [3,5,10,0,1,11,13,9,7,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step403543 : Forces 13 101 14 [3,5,10,0,1,11,13,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step431907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403544 : Forces 13 101 14 [3,5,10,0,1,11,0,9,7,13,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x88e73073942908),(3333,p 0x739c2908)] ?_
  decide +kernel

theorem step348509 : Forces 13 101 13 [3,5,10,0,1,11,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step403541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403542⟩, True.intro⟩, True.intro⟩, step403543⟩, True.intro⟩, True.intro⟩, step403544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252322 : Forces 13 101 12 [3,5,10,0,1,11,0,9,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step348509
  decide +kernel

theorem step348510 : Forces 13 101 13 [3,5,10,0,1,0,11,9,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348511 : Forces 13 101 13 [3,5,10,12,1,0,11,9,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step431910 : Forces 13 101 15 [3,5,10,0,1,12,11,9,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431911 : Forces 13 101 15 [3,5,10,14,1,12,11,9,7,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step431912 : Forces 13 101 15 [3,5,10,0,1,12,11,9,7,14,4,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step403545 : Forces 13 101 14 [3,5,10,0,1,12,11,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step431910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348512 : Forces 13 101 13 [3,5,10,0,1,12,11,9,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step403545
  decide +kernel

theorem step348513 : Forces 13 101 13 [3,5,10,0,1,0,11,9,7,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step252323 : Forces 13 101 12 [3,5,10,0,1,0,11,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step348510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348511⟩, True.intro⟩, step348512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252324 : Forces 13 101 12 [3,5,10,0,1,0,0,9,7,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165101 : Forces 13 101 11 [3,5,10,0,1,0,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step252320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252321⟩, True.intro⟩, step252322⟩, step252323⟩, True.intro⟩, True.intro⟩, step252324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165102 : Forces 13 101 11 [3,5,0,10,1,0,0,9,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step348514 : Forces 13 101 13 [3,5,0,0,1,10,0,9,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step403546 : Forces 13 101 14 [3,5,12,0,1,10,0,9,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403547 : Forces 13 101 14 [3,5,12,13,1,10,0,9,7,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403548 : Forces 13 101 14 [3,5,12,0,1,10,13,9,7,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a40a51c78c41852082902)] ?_
  decide +kernel

theorem step403549 : Forces 13 101 14 [3,5,12,0,1,10,0,9,7,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step348515 : Forces 13 101 13 [3,5,12,0,1,10,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step403546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403547⟩, True.intro⟩, True.intro⟩, step403548⟩, True.intro⟩, True.intro⟩, step403549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348516 : Forces 13 101 13 [3,5,0,12,1,10,0,9,7,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834618828c2),(527,p 0x64c52462904c939841ca2c518820c2)] ?_
  decide +kernel

theorem step348517 : Forces 13 101 13 [3,5,0,0,1,10,12,9,7,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f34518828c2)] ?_
  decide +kernel

theorem step348518 : Forces 13 101 13 [3,5,0,0,1,10,0,9,7,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step252325 : Forces 13 101 12 [3,5,0,0,1,10,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step348514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348515⟩, step348516⟩, True.intro⟩, True.intro⟩, step348517⟩, True.intro⟩, True.intro⟩, step348518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165103 : Forces 13 101 11 [3,5,0,0,1,10,0,9,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step252325
  decide +kernel

theorem step165104 : Forces 13 101 11 [3,5,0,0,1,0,10,9,7,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step165105 : Forces 13 101 11 [3,5,0,0,1,0,0,9,7,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step98944 : Forces 13 101 10 [3,5,0,0,1,0,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step165100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165101⟩, step165102⟩, True.intro⟩, step165103⟩, step165104⟩, True.intro⟩, True.intro⟩, step165105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98945 : Forces 13 101 10 [3,5,0,0,1,0,0,0,7,9,4,2] [] Required := by
  refine priced 10001 [(625,p 0xcaa890628f2c518828c2),(313,p 0x9a278e628d2c318818c2),(312,p 0x9a278e628d1c318818c2),(625,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step48472 : Forces 13 101 9 [3,5,0,0,1,0,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step98939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98940⟩, step98941⟩, True.intro⟩, step98942⟩, step98943⟩, step98944⟩, True.intro⟩, step98945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21227 : Forces 13 101 8 [3,5,0,0,1,0,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48472
  decide +kernel

theorem step21228 : Forces 13 101 8 [3,5,0,0,1,0,0,0,0,7,4,2] [] Required := by
  refine priced 20 [(1,p 0x32caa890628f2c518828c2),(1,p 0x329a278e628b1c318818c2),(1,p 0x2a8a268c628b1c318818c2),(2,p 0x1345134631458e18c4),(1,p 0x4d13cd18c51618c6)] ?_
  decide +kernel

end Pure13L101
