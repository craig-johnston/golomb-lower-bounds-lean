import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21229 : Forces 13 101 8 [3,0,5,0,1,0,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step48473 : Forces 13 101 9 [3,7,5,0,1,0,0,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step48474 : Forces 13 101 9 [3,7,5,8,1,0,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step48475 : Forces 13 101 9 [3,7,5,0,1,8,0,0,0,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x32cb2990730839478c41862082902),(2500,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step98946 : Forces 13 101 10 [3,7,5,0,1,0,8,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step98947 : Forces 13 101 10 [3,7,5,9,1,0,8,0,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step98948 : Forces 13 101 10 [3,7,5,0,1,9,8,0,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step252326 : Forces 13 101 12 [3,7,5,0,1,0,8,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252327 : Forces 13 101 12 [3,7,5,11,1,0,8,9,0,0,4,2] [] Required := by
  refine collision 2 5 6 8 17 ?_
  decide +kernel

theorem step252328 : Forces 13 101 12 [3,7,5,0,1,11,8,9,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step403550 : Forces 13 101 14 [3,7,5,0,1,0,8,9,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403551 : Forces 13 101 14 [3,7,5,13,1,0,8,9,11,0,4,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step449232 : Forces 13 101 17 [3,7,5,0,1,13,8,9,11,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449233 : Forces 13 101 17 [3,7,5,16,1,13,8,9,11,0,4,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step449234 : Forces 13 101 17 [3,7,5,0,1,13,8,9,11,16,4,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step444443 : Forces 13 101 16 [3,7,5,0,1,13,8,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step449232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431913 : Forces 13 101 15 [3,7,5,0,1,13,8,9,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step444443
  decide +kernel

theorem step403552 : Forces 13 101 14 [3,7,5,0,1,13,8,9,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step431913
  decide +kernel

theorem step403553 : Forces 13 101 14 [3,7,5,0,1,0,8,9,11,13,4,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step348519 : Forces 13 101 13 [3,7,5,0,1,0,8,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step403550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403551⟩, True.intro⟩, step403552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252329 : Forces 13 101 12 [3,7,5,0,1,0,8,9,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step348519
  decide +kernel

theorem step252330 : Forces 13 101 12 [3,7,5,0,1,0,8,9,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step165106 : Forces 13 101 11 [3,7,5,0,1,0,8,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step252326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252327⟩, True.intro⟩, step252328⟩, True.intro⟩, True.intro⟩, step252329⟩, step252330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98949 : Forces 13 101 10 [3,7,5,0,1,0,8,9,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165106
  decide +kernel

theorem step252331 : Forces 13 101 12 [3,7,5,0,1,0,8,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252332 : Forces 13 101 12 [3,7,5,11,1,0,8,0,9,0,4,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step252333 : Forces 13 101 12 [3,7,5,0,1,11,8,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step403554 : Forces 13 101 14 [3,7,5,0,1,0,8,11,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403555 : Forces 13 101 14 [3,7,5,13,1,0,8,11,9,0,4,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step449235 : Forces 13 101 17 [3,7,5,0,1,13,8,11,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449236 : Forces 13 101 17 [3,7,5,16,1,13,8,11,9,0,4,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step449237 : Forces 13 101 17 [3,7,5,0,1,13,8,11,9,16,4,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step444444 : Forces 13 101 16 [3,7,5,0,1,13,8,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step449235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431914 : Forces 13 101 15 [3,7,5,0,1,13,8,11,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step444444
  decide +kernel

theorem step403556 : Forces 13 101 14 [3,7,5,0,1,13,8,11,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step431914
  decide +kernel

theorem step403557 : Forces 13 101 14 [3,7,5,0,1,0,8,11,9,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step348520 : Forces 13 101 13 [3,7,5,0,1,0,8,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step403554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403555⟩, True.intro⟩, step403556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252334 : Forces 13 101 12 [3,7,5,0,1,0,8,11,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step348520
  decide +kernel

theorem step252335 : Forces 13 101 12 [3,7,5,0,1,0,8,0,9,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step165107 : Forces 13 101 11 [3,7,5,0,1,0,8,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step252331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252332⟩, True.intro⟩, step252333⟩, True.intro⟩, step252334⟩, True.intro⟩, step252335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98950 : Forces 13 101 10 [3,7,5,0,1,0,8,0,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165107
  decide +kernel

theorem step98951 : Forces 13 101 10 [3,7,5,0,1,0,8,0,0,9,4,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step48476 : Forces 13 101 9 [3,7,5,0,1,0,8,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step98946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98947⟩, True.intro⟩, step98948⟩, True.intro⟩, step98949⟩, step98950⟩, step98951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98952 : Forces 13 101 10 [3,7,5,0,1,0,0,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step98953 : Forces 13 101 10 [3,7,5,9,1,0,0,8,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step98954 : Forces 13 101 10 [3,7,5,0,1,9,0,8,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step252336 : Forces 13 101 12 [3,7,5,0,1,0,9,8,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252337 : Forces 13 101 12 [3,7,5,11,1,0,9,8,0,0,4,2] [] Required := by
  refine collision 2 5 6 8 17 ?_
  decide +kernel

theorem step252338 : Forces 13 101 12 [3,7,5,0,1,11,9,8,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step403558 : Forces 13 101 14 [3,7,5,0,1,0,9,8,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403559 : Forces 13 101 14 [3,7,5,13,1,0,9,8,11,0,4,2] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step449238 : Forces 13 101 17 [3,7,5,0,1,13,9,8,11,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449239 : Forces 13 101 17 [3,7,5,16,1,13,9,8,11,0,4,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step449240 : Forces 13 101 17 [3,7,5,0,1,13,9,8,11,16,4,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step444445 : Forces 13 101 16 [3,7,5,0,1,13,9,8,11,0,4,2] [] Required := by
  refine splitGap ?_ step449238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431915 : Forces 13 101 15 [3,7,5,0,1,13,9,8,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step444445
  decide +kernel

theorem step403560 : Forces 13 101 14 [3,7,5,0,1,13,9,8,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step431915
  decide +kernel

theorem step403561 : Forces 13 101 14 [3,7,5,0,1,0,9,8,11,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348521 : Forces 13 101 13 [3,7,5,0,1,0,9,8,11,0,4,2] [] Required := by
  refine splitGap ?_ step403558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403559⟩, True.intro⟩, step403560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252339 : Forces 13 101 12 [3,7,5,0,1,0,9,8,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step348521
  decide +kernel

theorem step252340 : Forces 13 101 12 [3,7,5,0,1,0,9,8,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step165108 : Forces 13 101 11 [3,7,5,0,1,0,9,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step252336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252337⟩, True.intro⟩, step252338⟩, True.intro⟩, True.intro⟩, step252339⟩, step252340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98955 : Forces 13 101 10 [3,7,5,0,1,0,9,8,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165108
  decide +kernel

theorem step98956 : Forces 13 101 10 [3,7,5,0,1,0,0,8,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step98957 : Forces 13 101 10 [3,7,5,0,1,0,0,8,0,9,4,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step48477 : Forces 13 101 9 [3,7,5,0,1,0,0,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step98952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98953⟩, True.intro⟩, step98954⟩, step98955⟩, True.intro⟩, step98956⟩, step98957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98958 : Forces 13 101 10 [3,7,5,0,1,0,0,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step98959 : Forces 13 101 10 [3,7,5,9,1,0,0,0,8,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step98960 : Forces 13 101 10 [3,7,5,0,1,9,0,0,8,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step252341 : Forces 13 101 12 [3,7,5,0,1,0,9,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252342 : Forces 13 101 12 [3,7,5,11,1,0,9,0,8,0,4,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step252343 : Forces 13 101 12 [3,7,5,0,1,11,9,0,8,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step403562 : Forces 13 101 14 [3,7,5,0,1,0,9,11,8,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403563 : Forces 13 101 14 [3,7,5,13,1,0,9,11,8,0,4,2] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step449241 : Forces 13 101 17 [3,7,5,0,1,13,9,11,8,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449242 : Forces 13 101 17 [3,7,5,16,1,13,9,11,8,0,4,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step449243 : Forces 13 101 17 [3,7,5,0,1,13,9,11,8,16,4,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step444446 : Forces 13 101 16 [3,7,5,0,1,13,9,11,8,0,4,2] [] Required := by
  refine splitGap ?_ step449241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431916 : Forces 13 101 15 [3,7,5,0,1,13,9,11,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step444446
  decide +kernel

theorem step403564 : Forces 13 101 14 [3,7,5,0,1,13,9,11,8,0,4,2] [] Required := by
  refine advance 4 6 ?_ step431916
  decide +kernel

theorem step403565 : Forces 13 101 14 [3,7,5,0,1,0,9,11,8,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348522 : Forces 13 101 13 [3,7,5,0,1,0,9,11,8,0,4,2] [] Required := by
  refine splitGap ?_ step403562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403563⟩, True.intro⟩, step403564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252344 : Forces 13 101 12 [3,7,5,0,1,0,9,11,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step348522
  decide +kernel

theorem step252345 : Forces 13 101 12 [3,7,5,0,1,0,9,0,8,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step165109 : Forces 13 101 11 [3,7,5,0,1,0,9,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step252341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252342⟩, True.intro⟩, step252343⟩, True.intro⟩, step252344⟩, True.intro⟩, step252345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98961 : Forces 13 101 10 [3,7,5,0,1,0,9,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165109
  decide +kernel

theorem step98962 : Forces 13 101 10 [3,7,5,0,1,0,0,9,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step98963 : Forces 13 101 10 [3,7,5,0,1,0,0,0,8,9,4,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step48478 : Forces 13 101 9 [3,7,5,0,1,0,0,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step98958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98959⟩, True.intro⟩, step98960⟩, step98961⟩, step98962⟩, True.intro⟩, step98963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48479 : Forces 13 101 9 [3,7,5,0,1,0,0,0,0,8,4,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step21230 : Forces 13 101 8 [3,7,5,0,1,0,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step48473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48474⟩, True.intro⟩, step48475⟩, step48476⟩, step48477⟩, step48478⟩, step48479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21231 : Forces 13 101 8 [3,0,5,7,1,0,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step21232 : Forces 13 101 8 [3,0,5,0,1,7,0,0,0,0,4,2] [] Required := by
  refine priced 10003 [(444,p 0x65965324e612728f18831a2882),(223,p 0x65965320e610728d1883162882),(222,p 0x6594d120e610728d14830e1882),(667,p 0x1955344739839ca14840e1882),(666,p 0x1084)] ?_
  decide +kernel

theorem step48480 : Forces 13 101 9 [3,0,5,0,1,0,7,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step98964 : Forces 13 101 10 [3,8,5,0,1,0,7,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step98965 : Forces 13 101 10 [3,8,5,9,1,0,7,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step98966 : Forces 13 101 10 [3,8,5,0,1,9,7,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step98967 : Forces 13 101 10 [3,8,5,0,1,0,7,9,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step165110 : Forces 13 101 11 [3,8,5,0,1,0,7,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step165111 : Forces 13 101 11 [3,8,5,10,1,0,7,0,9,0,4,2] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step165112 : Forces 13 101 11 [3,8,5,0,1,10,7,0,9,0,4,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step165113 : Forces 13 101 11 [3,8,5,0,1,0,7,10,9,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step165114 : Forces 13 101 11 [3,8,5,0,1,0,7,0,9,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step98968 : Forces 13 101 10 [3,8,5,0,1,0,7,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step165110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165111⟩, True.intro⟩, step165112⟩, True.intro⟩, step165113⟩, True.intro⟩, step165114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98969 : Forces 13 101 10 [3,8,5,0,1,0,7,0,0,9,4,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step48481 : Forces 13 101 9 [3,8,5,0,1,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step98964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98965⟩, True.intro⟩, step98966⟩, True.intro⟩, step98967⟩, step98968⟩, step98969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48482 : Forces 13 101 9 [3,0,5,8,1,0,7,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step48483 : Forces 13 101 9 [3,0,5,0,1,8,7,0,0,0,4,2] [] Required := by
  refine priced 10001 [(366,p 0x32cb2520e250612828f1c831a3082),(610,p 0x19653250710830b14830e1882),(487,p 0x19553210710830b14830e1882),(122,p 0xca6890838b14830e1882),(366,p 0x55321080e1882)] ?_
  decide +kernel

theorem step98970 : Forces 13 101 10 [3,0,5,0,1,0,7,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step165115 : Forces 13 101 11 [3,9,5,0,1,0,7,8,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step165116 : Forces 13 101 11 [3,9,5,10,1,0,7,8,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step165117 : Forces 13 101 11 [3,9,5,0,1,10,7,8,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step165118 : Forces 13 101 11 [3,9,5,0,1,0,7,8,10,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step165119 : Forces 13 101 11 [3,9,5,0,1,0,7,8,0,10,4,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step98971 : Forces 13 101 10 [3,9,5,0,1,0,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step165115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165116⟩, True.intro⟩, step165117⟩, True.intro⟩, True.intro⟩, step165118⟩, step165119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98972 : Forces 13 101 10 [3,0,5,9,1,0,7,8,0,0,4,2] [] Required := by
  refine collision 2 5 6 8 15 ?_
  decide +kernel

theorem step98973 : Forces 13 101 10 [3,0,5,0,1,9,7,8,0,0,4,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e2d2612929120831a3082),(139,p 0x653252812938b1483122082),(416,p 0x653252812938b10830e1882),(139,p 0x32992940b10830e1882),(139,p 0xca64a5014840e1882),(556,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step98974 : Forces 13 101 10 [3,0,5,0,1,0,7,8,9,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98975 : Forces 13 101 10 [3,0,5,0,1,0,7,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step48484 : Forces 13 101 9 [3,0,5,0,1,0,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step98970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98971⟩, True.intro⟩, step98972⟩, True.intro⟩, step98973⟩, True.intro⟩, True.intro⟩, step98974⟩, step98975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48485 : Forces 13 101 9 [3,0,5,0,1,0,7,0,8,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x32629264a41c992628f1c83162882),(2,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step48486 : Forces 13 101 9 [3,0,5,0,1,0,7,0,0,8,4,2] [] Required := by
  refine priced 10000 [(833,p 0x194c941c78e628b14830e1882),(1667,p 0x154c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step21233 : Forces 13 101 8 [3,0,5,0,1,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step48480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48481⟩, True.intro⟩, step48482⟩, True.intro⟩, step48483⟩, True.intro⟩, step48484⟩, step48485⟩, step48486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48487 : Forces 13 101 9 [3,0,5,0,1,0,0,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step98976 : Forces 13 101 10 [3,8,5,0,1,0,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step98977 : Forces 13 101 10 [3,8,5,9,1,0,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step98978 : Forces 13 101 10 [3,8,5,0,1,9,0,7,0,0,4,2] [] Required := by
  refine priced 9997 [(196,p 0x1964c4a0992730939478c41862083102),(588,p 0x1964b4a0990730839468c41852082902),(392,p 0x65325282239cc1ce5162906),(2353,p 0x5494a439ce)] ?_
  decide +kernel

theorem step98979 : Forces 13 101 10 [3,8,5,0,1,0,9,7,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step98980 : Forces 13 101 10 [3,8,5,0,1,0,0,7,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step98981 : Forces 13 101 10 [3,8,5,0,1,0,0,7,0,9,4,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step48488 : Forces 13 101 9 [3,8,5,0,1,0,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step98976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98977⟩, True.intro⟩, step98978⟩, step98979⟩, True.intro⟩, step98980⟩, step98981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48489 : Forces 13 101 9 [3,0,5,8,1,0,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step48490 : Forces 13 101 9 [3,0,5,0,1,8,0,7,0,0,4,2] [] Required := by
  refine priced 10001 [(323,p 0x32c98941524e612728f18831a2882),(161,p 0x32c98941524e612728d1883162882),(322,p 0x32c98941320e610728d1883162882),(646,p 0xca64a5044739839ca14840e1882),(322,p 0x294a0a1082)] ?_
  decide +kernel

theorem step98982 : Forces 13 101 10 [3,0,5,0,1,0,8,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step165120 : Forces 13 101 11 [3,9,5,0,1,0,8,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step165121 : Forces 13 101 11 [3,9,5,10,1,0,8,7,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step165122 : Forces 13 101 11 [3,9,5,0,1,10,8,7,0,0,4,2] [] Required := by
  refine priced 9999 [(588,p 0xcb26250292712930949478c41862083102),(1177,p 0x194c94a02908),(588,p 0x2a4a52)] ?_
  decide +kernel

theorem step165123 : Forces 13 101 11 [3,9,5,0,1,0,8,7,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step165124 : Forces 13 101 11 [3,9,5,0,1,0,8,7,0,10,4,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step98983 : Forces 13 101 10 [3,9,5,0,1,0,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step165120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165121⟩, True.intro⟩, step165122⟩, True.intro⟩, True.intro⟩, step165123⟩, step165124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98984 : Forces 13 101 10 [3,0,5,9,1,0,8,7,0,0,4,2] [] Required := by
  refine collision 2 5 6 8 15 ?_
  decide +kernel

theorem step98985 : Forces 13 101 10 [3,0,5,0,1,9,8,7,0,0,4,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e2d2612929120831a3082),(139,p 0x653252812938b1483122082),(416,p 0x653252812938b10830e1882),(139,p 0x32992940b10830e1882),(139,p 0xca64a5014840e1882),(556,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step98986 : Forces 13 101 10 [3,0,5,0,1,0,8,7,9,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98987 : Forces 13 101 10 [3,0,5,0,1,0,8,7,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step48491 : Forces 13 101 9 [3,0,5,0,1,0,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step98982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98983⟩, True.intro⟩, step98984⟩, True.intro⟩, step98985⟩, True.intro⟩, True.intro⟩, step98986⟩, step98987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48492 : Forces 13 101 9 [3,0,5,0,1,0,0,7,8,0,4,2] [] Required := by
  refine priced 10003 [(208,p 0x326292314832992628d1883162882),(417,p 0x32629231482a992628d1883162882),(417,p 0x3262922d4826990628d1883162082)] ?_
  decide +kernel

theorem step48493 : Forces 13 101 9 [3,0,5,0,1,0,0,7,0,8,4,2] [] Required := by
  refine priced 10000 [(833,p 0x1931282a890628d1883162882),(417,p 0x1525282288e628b14830e1882),(417,p 0x4a5244f18c50e1882)] ?_
  decide +kernel

theorem step21234 : Forces 13 101 8 [3,0,5,0,1,0,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step48487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48488⟩, True.intro⟩, step48489⟩, True.intro⟩, step48490⟩, step48491⟩, True.intro⟩, step48492⟩, step48493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48494 : Forces 13 101 9 [3,0,5,0,1,0,0,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step98988 : Forces 13 101 10 [3,8,5,0,1,0,0,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step98989 : Forces 13 101 10 [3,8,5,9,1,0,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step98990 : Forces 13 101 10 [3,8,5,0,1,9,0,0,7,0,4,2] [] Required := by
  refine priced 10000 [(435,p 0x19314932a92730939478e41862083102),(217,p 0x19314932992730939468c41852082902),(435,p 0x64c5249a239cc1ce5162906),(1087,p 0x294a2239ce)] ?_
  decide +kernel

theorem step165125 : Forces 13 101 11 [3,8,5,0,1,0,9,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step165126 : Forces 13 101 11 [3,8,5,10,1,0,9,0,7,0,4,2] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step165127 : Forces 13 101 11 [3,8,5,0,1,10,9,0,7,0,4,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step165128 : Forces 13 101 11 [3,8,5,0,1,0,9,10,7,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step165129 : Forces 13 101 11 [3,8,5,0,1,0,9,0,7,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step98991 : Forces 13 101 10 [3,8,5,0,1,0,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step165125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165126⟩, True.intro⟩, step165127⟩, True.intro⟩, step165128⟩, True.intro⟩, step165129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98992 : Forces 13 101 10 [3,8,5,0,1,0,0,9,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step98993 : Forces 13 101 10 [3,8,5,0,1,0,0,0,7,9,4,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step48495 : Forces 13 101 9 [3,8,5,0,1,0,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step98988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98989⟩, True.intro⟩, step98990⟩, step98991⟩, step98992⟩, True.intro⟩, step98993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48496 : Forces 13 101 9 [3,0,5,8,1,0,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step48497 : Forces 13 101 9 [3,0,5,0,1,8,0,0,7,0,4,2] [] Required := by
  refine priced 10002 [(429,p 0x32629265524e612728f1c831a2882),(246,p 0x32629265324e612728d1883162882),(61,p 0x3262924d320e60e728b14830e1882),(430,p 0x3262924d11ce60e728b14830e1882),(552,p 0x14a5111ce70e1882)] ?_
  decide +kernel

theorem step48498 : Forces 13 101 9 [3,0,5,0,1,0,8,0,7,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x32629264a41c992628f1c83162882),(2,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step48499 : Forces 13 101 9 [3,0,5,0,1,0,0,8,7,0,4,2] [] Required := by
  refine priced 10003 [(208,p 0x326292314832992628d1883162882),(417,p 0x32629231482a992628d1883162882),(417,p 0x3262922d4826990628d1883162082)] ?_
  decide +kernel

theorem step48500 : Forces 13 101 9 [3,0,5,0,1,0,0,0,7,8,4,2] [] Required := by
  refine priced 10002 [(75,p 0xcaa990628f1883162882),(298,p 0xcaa990628f1483162882),(75,p 0xca6990628f1483162882),(74,p 0xca6890628f1483162882),(299,p 0xca6890628d1483162882),(75,p 0xaa2890628d1483161882),(149,p 0x2689e398a18840e1882),(373,p 0x2289e398a14840e1882),(149,p 0x2279e318a14840e1882),(75,p 0x1ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step21235 : Forces 13 101 8 [3,0,5,0,1,0,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step48494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48495⟩, True.intro⟩, step48496⟩, True.intro⟩, step48497⟩, step48498⟩, step48499⟩, True.intro⟩, step48500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21236 : Forces 13 101 8 [3,0,5,0,1,0,0,0,0,7,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x329a278e628b14830e1882),(833,p 0x2a8a278e628b14830e1882)] ?_
  decide +kernel

theorem step9822 : Forces 13 101 7 [3,0,5,0,1,0,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step21229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21230⟩, True.intro⟩, step21231⟩, True.intro⟩, step21232⟩, step21233⟩, step21234⟩, step21235⟩, step21236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3858 : Forces 13 101 6 [3,0,5,0,1,0,0,0,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step9822
  decide +kernel

theorem step3859 : Forces 13 101 6 [3,0,0,5,1,0,0,0,0,0,4,2] [] Required := by
  refine collision 3 5 10 12 6 ?_
  decide +kernel

theorem step3860 : Forces 13 101 6 [3,0,0,0,1,5,0,0,0,0,4,2] [] Required := by
  refine collision 4 6 10 12 6 ?_
  decide +kernel

end Pure13L101
