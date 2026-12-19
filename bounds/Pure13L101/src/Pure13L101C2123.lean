import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step98918 : Forces 13 101 10 [3,5,7,0,1,0,0,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step98919 : Forces 13 101 10 [3,5,7,9,1,0,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step98920 : Forces 13 101 10 [3,5,7,0,1,9,0,0,0,0,4,2] [] Required := by
  refine priced 10001 [(635,p 0x32cb2990730839478c41862083102),(317,p 0x329a278e73073942908),(1111,p 0x65344739c2108),(2858,p 0x9a239ce)] ?_
  decide +kernel

theorem step165020 : Forces 13 101 11 [3,5,7,0,1,0,9,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step165021 : Forces 13 101 11 [3,5,7,10,1,0,9,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step165022 : Forces 13 101 11 [3,5,7,0,1,10,9,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x329a6420e2c420c2104),(1,p 0x6534c841c2908),(1,p 0x65344841c2908),(1,p 0x55344841c2908),(4,p 0x4a52)] ?_
  decide +kernel

theorem step252211 : Forces 13 101 12 [3,5,7,0,1,0,9,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252212 : Forces 13 101 12 [3,5,7,11,1,0,9,10,0,0,4,2] [] Required := by
  refine collision 2 5 6 8 19 ?_
  decide +kernel

theorem step252213 : Forces 13 101 12 [3,5,7,0,1,11,9,10,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step403434 : Forces 13 101 14 [3,5,7,0,1,0,9,10,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403435 : Forces 13 101 14 [3,5,7,13,1,0,9,10,11,0,4,2] [] Required := by
  refine collision 2 5 7 9 21 ?_
  decide +kernel

theorem step449214 : Forces 13 101 17 [3,5,7,0,1,13,9,10,11,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449215 : Forces 13 101 17 [3,5,7,16,1,13,9,10,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step449216 : Forces 13 101 17 [3,5,7,0,1,13,9,10,11,16,4,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step444413 : Forces 13 101 16 [3,5,7,0,1,13,9,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step449214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431868 : Forces 13 101 15 [3,5,7,0,1,13,9,10,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step444413
  decide +kernel

theorem step403436 : Forces 13 101 14 [3,5,7,0,1,13,9,10,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step431868
  decide +kernel

theorem step403437 : Forces 13 101 14 [3,5,7,0,1,0,9,10,11,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step348413 : Forces 13 101 13 [3,5,7,0,1,0,9,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step403434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403435⟩, True.intro⟩, step403436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252214 : Forces 13 101 12 [3,5,7,0,1,0,9,10,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step348413
  decide +kernel

theorem step252215 : Forces 13 101 12 [3,5,7,0,1,0,9,10,0,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step165023 : Forces 13 101 11 [3,5,7,0,1,0,9,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step252211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252212⟩, True.intro⟩, step252213⟩, True.intro⟩, True.intro⟩, step252214⟩, step252215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252216 : Forces 13 101 12 [3,5,7,0,1,0,9,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252217 : Forces 13 101 12 [3,5,7,11,1,0,9,0,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step252218 : Forces 13 101 12 [3,5,7,0,1,11,9,0,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step403438 : Forces 13 101 14 [3,5,7,0,1,0,9,11,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403439 : Forces 13 101 14 [3,5,7,13,1,0,9,11,10,0,4,2] [] Required := by
  refine collision 2 5 7 9 21 ?_
  decide +kernel

theorem step449217 : Forces 13 101 17 [3,5,7,0,1,13,9,11,10,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449218 : Forces 13 101 17 [3,5,7,16,1,13,9,11,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step449219 : Forces 13 101 17 [3,5,7,0,1,13,9,11,10,16,4,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step444414 : Forces 13 101 16 [3,5,7,0,1,13,9,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step449217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431869 : Forces 13 101 15 [3,5,7,0,1,13,9,11,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step444414
  decide +kernel

theorem step403440 : Forces 13 101 14 [3,5,7,0,1,13,9,11,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step431869
  decide +kernel

theorem step431870 : Forces 13 101 15 [3,5,7,0,1,0,9,11,10,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step431871 : Forces 13 101 15 [3,5,7,14,1,0,9,11,10,13,4,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step431872 : Forces 13 101 15 [3,5,7,0,1,14,9,11,10,13,4,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step403441 : Forces 13 101 14 [3,5,7,0,1,0,9,11,10,13,4,2] [] Required := by
  refine splitGap ?_ step431870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431871⟩, True.intro⟩, step431872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348414 : Forces 13 101 13 [3,5,7,0,1,0,9,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step403438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403439⟩, True.intro⟩, step403440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252219 : Forces 13 101 12 [3,5,7,0,1,0,9,11,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step348414
  decide +kernel

theorem step252220 : Forces 13 101 12 [3,5,7,0,1,0,9,0,10,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step165024 : Forces 13 101 11 [3,5,7,0,1,0,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step252216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252217⟩, True.intro⟩, step252218⟩, True.intro⟩, step252219⟩, True.intro⟩, step252220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165025 : Forces 13 101 11 [3,5,7,0,1,0,9,0,0,10,4,2] [] Required := by
  refine priced 10 [(1,p 0x32990838f1cc5162906),(1,p 0xaa6420e3463142908),(2,p 0x9a2420e3463142908)] ?_
  decide +kernel

theorem step98921 : Forces 13 101 10 [3,5,7,0,1,0,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step165020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165021⟩, True.intro⟩, step165022⟩, True.intro⟩, step165023⟩, step165024⟩, step165025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165026 : Forces 13 101 11 [3,5,7,0,1,0,0,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step165027 : Forces 13 101 11 [3,5,7,10,1,0,0,9,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step165028 : Forces 13 101 11 [3,5,7,0,1,10,0,9,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1964a4a0990730839468c41852082902),(1,p 0x6494a439ce),(2,p 0x94a439ce)] ?_
  decide +kernel

theorem step252221 : Forces 13 101 12 [3,5,7,0,1,0,10,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252222 : Forces 13 101 12 [3,5,7,11,1,0,10,9,0,0,4,2] [] Required := by
  refine collision 2 5 6 8 19 ?_
  decide +kernel

theorem step252223 : Forces 13 101 12 [3,5,7,0,1,11,10,9,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step403442 : Forces 13 101 14 [3,5,7,0,1,0,10,9,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403443 : Forces 13 101 14 [3,5,7,13,1,0,10,9,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step449220 : Forces 13 101 17 [3,5,7,0,1,13,10,9,11,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449221 : Forces 13 101 17 [3,5,7,16,1,13,10,9,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step449222 : Forces 13 101 17 [3,5,7,0,1,13,10,9,11,16,4,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step444415 : Forces 13 101 16 [3,5,7,0,1,13,10,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step449220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431873 : Forces 13 101 15 [3,5,7,0,1,13,10,9,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step444415
  decide +kernel

theorem step403444 : Forces 13 101 14 [3,5,7,0,1,13,10,9,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step431873
  decide +kernel

theorem step403445 : Forces 13 101 14 [3,5,7,0,1,0,10,9,11,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step348415 : Forces 13 101 13 [3,5,7,0,1,0,10,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step403442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403443⟩, True.intro⟩, step403444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252224 : Forces 13 101 12 [3,5,7,0,1,0,10,9,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step348415
  decide +kernel

theorem step252225 : Forces 13 101 12 [3,5,7,0,1,0,10,9,0,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step165029 : Forces 13 101 11 [3,5,7,0,1,0,10,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step252221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252222⟩, True.intro⟩, step252223⟩, True.intro⟩, True.intro⟩, step252224⟩, step252225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252226 : Forces 13 101 12 [3,5,7,0,1,0,0,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step252227 : Forces 13 101 12 [3,5,7,11,1,0,0,9,10,0,4,2] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step252228 : Forces 13 101 12 [3,5,7,0,1,11,0,9,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step403446 : Forces 13 101 14 [3,5,7,0,1,0,11,9,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403447 : Forces 13 101 14 [3,5,7,13,1,0,11,9,10,0,4,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step449223 : Forces 13 101 17 [3,5,7,0,1,13,11,9,10,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449224 : Forces 13 101 17 [3,5,7,16,1,13,11,9,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step449225 : Forces 13 101 17 [3,5,7,0,1,13,11,9,10,16,4,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step444416 : Forces 13 101 16 [3,5,7,0,1,13,11,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step449223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431874 : Forces 13 101 15 [3,5,7,0,1,13,11,9,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step444416
  decide +kernel

theorem step403448 : Forces 13 101 14 [3,5,7,0,1,13,11,9,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step431874
  decide +kernel

theorem step403449 : Forces 13 101 14 [3,5,7,0,1,0,11,9,10,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348416 : Forces 13 101 13 [3,5,7,0,1,0,11,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step403446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403447⟩, True.intro⟩, step403448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252229 : Forces 13 101 12 [3,5,7,0,1,0,11,9,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step348416
  decide +kernel

theorem step252230 : Forces 13 101 12 [3,5,7,0,1,0,0,9,10,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step165030 : Forces 13 101 11 [3,5,7,0,1,0,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step252226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252227⟩, True.intro⟩, step252228⟩, step252229⟩, True.intro⟩, True.intro⟩, step252230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165031 : Forces 13 101 11 [3,5,7,0,1,0,0,9,0,10,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98941344831468c41852082902),(1,p 0x94a479a318a)] ?_
  decide +kernel

theorem step98922 : Forces 13 101 10 [3,5,7,0,1,0,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step165026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165027⟩, True.intro⟩, step165028⟩, step165029⟩, True.intro⟩, step165030⟩, step165031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165032 : Forces 13 101 11 [3,5,7,0,1,0,0,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step165033 : Forces 13 101 11 [3,5,7,10,1,0,0,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step165034 : Forces 13 101 11 [3,5,7,0,1,10,0,0,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1931492a990730839468c41852082902),(3,p 0x294a2239ce)] ?_
  decide +kernel

theorem step252231 : Forces 13 101 12 [3,5,7,0,1,0,10,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252232 : Forces 13 101 12 [3,5,7,11,1,0,10,0,9,0,4,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step252233 : Forces 13 101 12 [3,5,7,0,1,11,10,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step403450 : Forces 13 101 14 [3,5,7,0,1,0,10,11,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403451 : Forces 13 101 14 [3,5,7,13,1,0,10,11,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step449226 : Forces 13 101 17 [3,5,7,0,1,13,10,11,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449227 : Forces 13 101 17 [3,5,7,16,1,13,10,11,9,0,4,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step449228 : Forces 13 101 17 [3,5,7,0,1,13,10,11,9,16,4,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step444417 : Forces 13 101 16 [3,5,7,0,1,13,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step449226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431875 : Forces 13 101 15 [3,5,7,0,1,13,10,11,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step444417
  decide +kernel

theorem step403452 : Forces 13 101 14 [3,5,7,0,1,13,10,11,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step431875
  decide +kernel

theorem step431876 : Forces 13 101 15 [3,5,7,0,1,0,10,11,9,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step431877 : Forces 13 101 15 [3,5,7,14,1,0,10,11,9,13,4,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step431878 : Forces 13 101 15 [3,5,7,0,1,14,10,11,9,13,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step403453 : Forces 13 101 14 [3,5,7,0,1,0,10,11,9,13,4,2] [] Required := by
  refine splitGap ?_ step431876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431877⟩, True.intro⟩, step431878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348417 : Forces 13 101 13 [3,5,7,0,1,0,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step403450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403451⟩, True.intro⟩, step403452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252234 : Forces 13 101 12 [3,5,7,0,1,0,10,11,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step348417
  decide +kernel

theorem step252235 : Forces 13 101 12 [3,5,7,0,1,0,10,0,9,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step165035 : Forces 13 101 11 [3,5,7,0,1,0,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step252231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252232⟩, True.intro⟩, step252233⟩, True.intro⟩, step252234⟩, True.intro⟩, step252235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252236 : Forces 13 101 12 [3,5,7,0,1,0,0,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step252237 : Forces 13 101 12 [3,5,7,11,1,0,0,10,9,0,4,2] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step252238 : Forces 13 101 12 [3,5,7,0,1,11,0,10,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step403454 : Forces 13 101 14 [3,5,7,0,1,0,11,10,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403455 : Forces 13 101 14 [3,5,7,13,1,0,11,10,9,0,4,2] [] Required := by
  refine collision 2 5 6 8 21 ?_
  decide +kernel

theorem step449229 : Forces 13 101 17 [3,5,7,0,1,13,11,10,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449230 : Forces 13 101 17 [3,5,7,16,1,13,11,10,9,0,4,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step449231 : Forces 13 101 17 [3,5,7,0,1,13,11,10,9,16,4,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step444418 : Forces 13 101 16 [3,5,7,0,1,13,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step449229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431879 : Forces 13 101 15 [3,5,7,0,1,13,11,10,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step444418
  decide +kernel

theorem step403456 : Forces 13 101 14 [3,5,7,0,1,13,11,10,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step431879
  decide +kernel

theorem step403457 : Forces 13 101 14 [3,5,7,0,1,0,11,10,9,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348418 : Forces 13 101 13 [3,5,7,0,1,0,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step403454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403455⟩, True.intro⟩, step403456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252239 : Forces 13 101 12 [3,5,7,0,1,0,11,10,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step348418
  decide +kernel

theorem step252240 : Forces 13 101 12 [3,5,7,0,1,0,0,10,9,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step165036 : Forces 13 101 11 [3,5,7,0,1,0,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step252236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252237⟩, True.intro⟩, step252238⟩, step252239⟩, True.intro⟩, True.intro⟩, step252240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165037 : Forces 13 101 11 [3,5,7,0,1,0,0,0,9,10,4,2] [] Required := by
  refine priced 10003 [(230,p 0x6533c731468c41852082902),(115,p 0x6533c731468a41852082902),(230,p 0x4d13c731468a41852082902),(2299,p 0x4d13c63142908)] ?_
  decide +kernel

theorem step98923 : Forces 13 101 10 [3,5,7,0,1,0,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step165032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165033⟩, True.intro⟩, step165034⟩, step165035⟩, step165036⟩, True.intro⟩, step165037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98924 : Forces 13 101 10 [3,5,7,0,1,0,0,0,0,9,4,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step48469 : Forces 13 101 9 [3,5,7,0,1,0,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step98918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98919⟩, True.intro⟩, step98920⟩, step98921⟩, step98922⟩, step98923⟩, step98924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21222 : Forces 13 101 8 [3,5,7,0,1,0,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48469
  decide +kernel

theorem step21223 : Forces 13 101 8 [3,5,0,7,1,0,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 8 ?_
  decide +kernel

theorem step21224 : Forces 13 101 8 [3,5,0,0,1,7,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step98925 : Forces 13 101 10 [3,5,0,0,1,0,7,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step165038 : Forces 13 101 11 [3,5,9,0,1,0,7,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step165039 : Forces 13 101 11 [3,5,9,10,1,0,7,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step165040 : Forces 13 101 11 [3,5,9,0,1,10,7,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step165041 : Forces 13 101 11 [3,5,9,0,1,0,7,10,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step252241 : Forces 13 101 12 [3,5,9,0,1,0,7,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252242 : Forces 13 101 12 [3,5,9,11,1,0,7,0,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step403458 : Forces 13 101 14 [3,5,9,0,1,11,7,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403459 : Forces 13 101 14 [3,5,9,13,1,11,7,0,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step444419 : Forces 13 101 16 [3,5,9,0,1,11,7,13,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444420 : Forces 13 101 16 [3,5,9,15,1,11,7,13,10,0,4,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step444421 : Forces 13 101 16 [3,5,9,0,1,11,7,13,10,15,4,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step431880 : Forces 13 101 15 [3,5,9,0,1,11,7,13,10,0,4,2] [] Required := by
  refine splitGap ?_ step444419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403460 : Forces 13 101 14 [3,5,9,0,1,11,7,13,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step431880
  decide +kernel

theorem step403461 : Forces 13 101 14 [3,5,9,0,1,11,7,0,10,13,4,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step348419 : Forces 13 101 13 [3,5,9,0,1,11,7,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step403458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403460⟩, True.intro⟩, step403461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252243 : Forces 13 101 12 [3,5,9,0,1,11,7,0,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step348419
  decide +kernel

theorem step348420 : Forces 13 101 13 [3,5,9,0,1,0,7,11,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348421 : Forces 13 101 13 [3,5,9,12,1,0,7,11,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step444422 : Forces 13 101 16 [3,5,9,0,1,12,7,11,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444423 : Forces 13 101 16 [3,5,9,15,1,12,7,11,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step444424 : Forces 13 101 16 [3,5,9,0,1,12,7,11,10,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step431881 : Forces 13 101 15 [3,5,9,0,1,12,7,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step444422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403462 : Forces 13 101 14 [3,5,9,0,1,12,7,11,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step431881
  decide +kernel

theorem step348422 : Forces 13 101 13 [3,5,9,0,1,12,7,11,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step403462
  decide +kernel

theorem step348423 : Forces 13 101 13 [3,5,9,0,1,0,7,11,10,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step252244 : Forces 13 101 12 [3,5,9,0,1,0,7,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step348420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348421⟩, True.intro⟩, step348422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252245 : Forces 13 101 12 [3,5,9,0,1,0,7,0,10,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step165042 : Forces 13 101 11 [3,5,9,0,1,0,7,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step252241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252242⟩, True.intro⟩, step252243⟩, True.intro⟩, step252244⟩, True.intro⟩, step252245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165043 : Forces 13 101 11 [3,5,9,0,1,0,7,0,0,10,4,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step98926 : Forces 13 101 10 [3,5,9,0,1,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step165038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165039⟩, True.intro⟩, step165040⟩, True.intro⟩, step165041⟩, step165042⟩, step165043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98927 : Forces 13 101 10 [3,5,0,9,1,0,7,0,0,0,4,2] [] Required := by
  refine priced 10002 [(149,p 0x32cb2620e4c931441883c618830c2),(150,p 0x32cb2520e44831439882c518828c2),(746,p 0x32cae4a0e44831439882c518828c2),(298,p 0x5d321081a318a),(150,p 0x2a4a52)] ?_
  decide +kernel

theorem step98928 : Forces 13 101 10 [3,5,0,0,1,9,7,0,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x32cb2520e25061282913c618830c2),(2,p 0xca6990838b1c318818c2),(3,p 0x65344841c58e18c4),(6,p 0x4a52)] ?_
  decide +kernel

theorem step165044 : Forces 13 101 11 [3,5,0,0,1,0,7,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252246 : Forces 13 101 12 [3,5,10,0,1,0,7,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252247 : Forces 13 101 12 [3,5,10,11,1,0,7,9,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252248 : Forces 13 101 12 [3,5,10,0,1,11,7,9,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step348424 : Forces 13 101 13 [3,5,10,0,1,0,7,9,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348425 : Forces 13 101 13 [3,5,10,12,1,0,7,9,11,0,4,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step348426 : Forces 13 101 13 [3,5,10,0,1,12,7,9,11,0,4,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step348427 : Forces 13 101 13 [3,5,10,0,1,0,7,9,11,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step252249 : Forces 13 101 12 [3,5,10,0,1,0,7,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step348424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348425⟩, True.intro⟩, step348426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252250 : Forces 13 101 12 [3,5,10,0,1,0,7,9,0,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165045 : Forces 13 101 11 [3,5,10,0,1,0,7,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step252246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252247⟩, True.intro⟩, step252248⟩, True.intro⟩, True.intro⟩, step252249⟩, step252250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165046 : Forces 13 101 11 [3,5,0,10,1,0,7,9,0,0,4,2] [] Required := by
  refine priced 10003 [(263,p 0x1964c4a05a4e4c9314418834518828c2),(790,p 0x1964b4a04a4e44831439882c518828c2),(263,p 0x324a5234631418c6)] ?_
  decide +kernel

theorem step165047 : Forces 13 101 11 [3,5,0,0,1,10,7,9,0,0,4,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step252251 : Forces 13 101 12 [3,5,0,0,1,0,7,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step252252 : Forces 13 101 12 [3,5,11,0,1,0,7,9,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step252253 : Forces 13 101 12 [3,5,0,11,1,0,7,9,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step252254 : Forces 13 101 12 [3,5,0,0,1,11,7,9,10,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step252255 : Forces 13 101 12 [3,5,0,0,1,0,7,9,10,11,4,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step165048 : Forces 13 101 11 [3,5,0,0,1,0,7,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step252251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252252⟩, step252253⟩, True.intro⟩, step252254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step252255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165049 : Forces 13 101 11 [3,5,0,0,1,0,7,9,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step98929 : Forces 13 101 10 [3,5,0,0,1,0,7,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step165044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165045⟩, step165046⟩, True.intro⟩, step165047⟩, True.intro⟩, True.intro⟩, step165048⟩, step165049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165050 : Forces 13 101 11 [3,5,0,0,1,0,7,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252256 : Forces 13 101 12 [3,5,10,0,1,0,7,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252257 : Forces 13 101 12 [3,5,10,11,1,0,7,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252258 : Forces 13 101 12 [3,5,10,0,1,11,7,0,9,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step252259 : Forces 13 101 12 [3,5,10,0,1,0,7,11,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step252260 : Forces 13 101 12 [3,5,10,0,1,0,7,0,9,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165051 : Forces 13 101 11 [3,5,10,0,1,0,7,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step252256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252257⟩, True.intro⟩, step252258⟩, True.intro⟩, step252259⟩, True.intro⟩, step252260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348428 : Forces 13 101 13 [3,5,0,10,1,0,7,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step348429 : Forces 13 101 13 [3,5,12,10,1,0,7,0,9,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step348430 : Forces 13 101 13 [3,5,0,10,1,12,7,0,9,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0x64c524c9483894184a0a34618828c2),(323,p 0x64c524a928388418420a2c518828c2),(1290,p 0x5294)] ?_
  decide +kernel

theorem step348431 : Forces 13 101 13 [3,5,0,10,1,0,7,12,9,0,4,2] [] Required := by
  refine priced 84 [(3,p 0xc98a48c520628e4c9314418834518828c2),(2,p 0xc98a48c520528e44831439882c518828c2),(4,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step403463 : Forces 13 101 14 [3,5,0,10,1,0,7,0,9,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step403464 : Forces 13 101 14 [3,5,13,10,1,0,7,0,9,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step403465 : Forces 13 101 14 [3,5,0,10,1,13,7,0,9,12,4,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step403466 : Forces 13 101 14 [3,5,0,10,1,0,7,13,9,12,4,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step348432 : Forces 13 101 13 [3,5,0,10,1,0,7,0,9,12,4,2] [] Required := by
  refine splitGap ?_ step403463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403464⟩, True.intro⟩, True.intro⟩, step403465⟩, True.intro⟩, step403466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252261 : Forces 13 101 12 [3,5,0,10,1,0,7,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step348428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348429⟩, True.intro⟩, True.intro⟩, step348430⟩, True.intro⟩, step348431⟩, True.intro⟩, step348432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165052 : Forces 13 101 11 [3,5,0,10,1,0,7,0,9,0,4,2] [] Required := by
  refine advance 3 5 ?_ step252261
  decide +kernel

theorem step348433 : Forces 13 101 13 [3,5,0,0,1,10,7,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step348434 : Forces 13 101 13 [3,5,12,0,1,10,7,0,9,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step348435 : Forces 13 101 13 [3,5,0,12,1,10,7,0,9,0,4,2] [] Required := by
  refine priced 20 [(1,p 0xc98a4992d0712830941442083c618830c2),(1,p 0x64c5249928388418420a2c518818c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step403467 : Forces 13 101 14 [3,5,0,0,1,10,7,12,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step403468 : Forces 13 101 14 [3,5,13,0,1,10,7,12,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step403469 : Forces 13 101 14 [3,5,0,13,1,10,7,12,9,0,4,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step403470 : Forces 13 101 14 [3,5,0,0,1,10,7,12,9,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step348436 : Forces 13 101 13 [3,5,0,0,1,10,7,12,9,0,4,2] [] Required := by
  refine splitGap ?_ step403467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403468⟩, step403469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348437 : Forces 13 101 13 [3,5,0,0,1,10,7,0,9,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step252262 : Forces 13 101 12 [3,5,0,0,1,10,7,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step348433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348434⟩, step348435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348436⟩, True.intro⟩, step348437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165053 : Forces 13 101 11 [3,5,0,0,1,10,7,0,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step252262
  decide +kernel

theorem step252263 : Forces 13 101 12 [3,5,0,0,1,0,7,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step252264 : Forces 13 101 12 [3,5,11,0,1,0,7,10,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step252265 : Forces 13 101 12 [3,5,0,11,1,0,7,10,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step252266 : Forces 13 101 12 [3,5,0,0,1,11,7,10,9,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step252267 : Forces 13 101 12 [3,5,0,0,1,0,7,10,9,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step165054 : Forces 13 101 11 [3,5,0,0,1,0,7,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step252263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252264⟩, step252265⟩, True.intro⟩, step252266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step252267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252268 : Forces 13 101 12 [3,5,0,0,1,0,7,0,9,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252269 : Forces 13 101 12 [3,5,11,0,1,0,7,0,9,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step252270 : Forces 13 101 12 [3,5,0,11,1,0,7,0,9,10,4,2] [] Required := by
  refine priced 9998 [(769,p 0x32520e44831439882c518828c2),(385,p 0x26420e3c731431882c318818c2),(384,p 0x26420e3c731431881c318818c2)] ?_
  decide +kernel

theorem step252271 : Forces 13 101 12 [3,5,0,0,1,11,7,0,9,10,4,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step252272 : Forces 13 101 12 [3,5,0,0,1,0,7,11,9,10,4,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step165055 : Forces 13 101 11 [3,5,0,0,1,0,7,0,9,10,4,2] [] Required := by
  refine splitGap ?_ step252268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252269⟩, step252270⟩, True.intro⟩, step252271⟩, True.intro⟩, step252272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98930 : Forces 13 101 10 [3,5,0,0,1,0,7,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step165050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165051⟩, step165052⟩, True.intro⟩, step165053⟩, True.intro⟩, step165054⟩, True.intro⟩, step165055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165056 : Forces 13 101 11 [3,5,0,0,1,0,7,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step165057 : Forces 13 101 11 [3,5,10,0,1,0,7,0,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step165058 : Forces 13 101 11 [3,5,0,10,1,0,7,0,0,9,4,2] [] Required := by
  refine priced 10001 [(667,p 0xcb2520e44831439882c518828c2),(333,p 0xcaa4a0e44831439882c518828c2),(1000,p 0x26421034631418c6)] ?_
  decide +kernel

theorem step165059 : Forces 13 101 11 [3,5,0,0,1,10,7,0,0,9,4,2] [] Required := by
  refine priced 10000 [(556,p 0x32990838d1c318818c2),(555,p 0x2e990838d1c318818c2),(1667,p 0x26990838b1c318818c2),(555,p 0x990840b1c318818c2),(1111,p 0x4c84202908)] ?_
  decide +kernel

theorem step252273 : Forces 13 101 12 [3,5,0,0,1,0,7,10,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step348438 : Forces 13 101 13 [3,5,11,0,1,0,7,10,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step348439 : Forces 13 101 13 [3,5,11,12,1,0,7,10,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step348440 : Forces 13 101 13 [3,5,11,0,1,12,7,10,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step348441 : Forces 13 101 13 [3,5,11,0,1,0,7,10,12,9,4,2] [] Required := by
  refine priced 2 [(1,p 0x3463142908)] ?_
  decide +kernel

theorem step252274 : Forces 13 101 12 [3,5,11,0,1,0,7,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step348438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348439⟩, True.intro⟩, step348440⟩, True.intro⟩, True.intro⟩, step348441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252275 : Forces 13 101 12 [3,5,0,11,1,0,7,10,0,9,4,2] [] Required := by
  refine priced 10003 [(526,p 0x64c4a0524e44831441882c518828c2),(527,p 0x64b4a04a4e44831439882c518828c2),(526,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step252276 : Forces 13 101 12 [3,5,0,0,1,11,7,10,0,9,4,2] [] Required := by
  refine priced 10000 [(1667,p 0xa92940b1c318818c2),(1666,p 0x14948b1c318818c2),(1667,p 0x94a42108)] ?_
  decide +kernel

theorem step252277 : Forces 13 101 12 [3,5,0,0,1,0,7,10,11,9,4,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step165060 : Forces 13 101 11 [3,5,0,0,1,0,7,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step252273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252274⟩, step252275⟩, True.intro⟩, step252276⟩, True.intro⟩, True.intro⟩, step252277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165061 : Forces 13 101 11 [3,5,0,0,1,0,7,0,10,9,4,2] [] Required := by
  refine priced 10000 [(588,p 0x64a41c890628f2c518828c2),(588,p 0x4c941c78e628d2c318818c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98931 : Forces 13 101 10 [3,5,0,0,1,0,7,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step165056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165057⟩, step165058⟩, True.intro⟩, step165059⟩, True.intro⟩, step165060⟩, step165061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48470 : Forces 13 101 9 [3,5,0,0,1,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step98925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98926⟩, step98927⟩, True.intro⟩, step98928⟩, True.intro⟩, step98929⟩, step98930⟩, step98931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21225 : Forces 13 101 8 [3,5,0,0,1,0,7,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48470
  decide +kernel

end Pure13L101
