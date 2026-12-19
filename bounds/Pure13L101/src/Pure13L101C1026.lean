import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33835 : Forces 13 101 9 [1,0,3,0,4,0,6,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step132421 : Forces 13 101 11 [1,8,3,0,4,0,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step132422 : Forces 13 101 11 [1,8,3,10,4,0,6,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step132423 : Forces 13 101 11 [1,8,3,0,4,10,6,0,0,0,5,2] [] Required := by
  refine priced 2 [(1,p 0x154c84202908),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step375974 : Forces 13 101 14 [1,8,3,0,4,0,6,10,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step375975 : Forces 13 101 14 [1,8,3,13,4,0,6,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step417310 : Forces 13 101 15 [1,8,3,0,4,13,6,10,0,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step417311 : Forces 13 101 15 [1,8,3,14,4,13,6,10,0,0,5,2] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step437964 : Forces 13 101 16 [1,8,3,0,4,13,6,10,14,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437965 : Forces 13 101 16 [1,8,3,15,4,13,6,10,14,0,5,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step437966 : Forces 13 101 16 [1,8,3,0,4,13,6,10,14,15,5,2] [] Required := by
  refine collision 5 8 8 10 29 ?_
  decide +kernel

theorem step417312 : Forces 13 101 15 [1,8,3,0,4,13,6,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step437964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417313 : Forces 13 101 15 [1,8,3,0,4,13,6,10,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step375976 : Forces 13 101 14 [1,8,3,0,4,13,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step417310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417312⟩, step417313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417314 : Forces 13 101 15 [1,8,3,0,4,0,6,10,13,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417315 : Forces 13 101 15 [1,8,3,14,4,0,6,10,13,0,5,2] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step437967 : Forces 13 101 16 [1,8,3,0,4,14,6,10,13,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437968 : Forces 13 101 16 [1,8,3,15,4,14,6,10,13,0,5,2] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step437969 : Forces 13 101 16 [1,8,3,0,4,14,6,10,13,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step417316 : Forces 13 101 15 [1,8,3,0,4,14,6,10,13,0,5,2] [] Required := by
  refine splitGap ?_ step437967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437970 : Forces 13 101 16 [1,8,3,0,4,0,6,10,13,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step437971 : Forces 13 101 16 [1,8,3,15,4,0,6,10,13,14,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step437972 : Forces 13 101 16 [1,8,3,0,4,15,6,10,13,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step417317 : Forces 13 101 15 [1,8,3,0,4,0,6,10,13,14,5,2] [] Required := by
  refine splitGap ?_ step437970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437971⟩, True.intro⟩, step437972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375977 : Forces 13 101 14 [1,8,3,0,4,0,6,10,13,0,5,2] [] Required := by
  refine splitGap ?_ step417314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417315⟩, True.intro⟩, step417316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417318 : Forces 13 101 15 [1,8,3,0,4,0,6,10,0,13,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step417319 : Forces 13 101 15 [1,8,3,14,4,0,6,10,0,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step417320 : Forces 13 101 15 [1,8,3,0,4,14,6,10,0,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step437973 : Forces 13 101 16 [1,8,3,0,4,0,6,10,14,13,5,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step437974 : Forces 13 101 16 [1,8,3,15,4,0,6,10,14,13,5,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step449776 : Forces 13 101 18 [1,8,3,0,4,15,6,10,14,13,5,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449777 : Forces 13 101 18 [1,8,3,17,4,15,6,10,14,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step446340 : Forces 13 101 17 [1,8,3,0,4,15,6,10,14,13,5,2] [] Required := by
  refine splitGap ?_ step449776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437975 : Forces 13 101 16 [1,8,3,0,4,15,6,10,14,13,5,2] [] Required := by
  refine advance 6 8 ?_ step446340
  decide +kernel

theorem step417321 : Forces 13 101 15 [1,8,3,0,4,0,6,10,14,13,5,2] [] Required := by
  refine splitGap ?_ step437973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437974⟩, True.intro⟩, step437975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375978 : Forces 13 101 14 [1,8,3,0,4,0,6,10,0,13,5,2] [] Required := by
  refine splitGap ?_ step417318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417319⟩, True.intro⟩, step417320⟩, True.intro⟩, True.intro⟩, step417321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301357 : Forces 13 101 13 [1,8,3,0,4,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step375974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375975⟩, True.intro⟩, step375976⟩, True.intro⟩, True.intro⟩, step375977⟩, step375978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208907 : Forces 13 101 12 [1,8,3,0,4,0,6,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301357
  decide +kernel

theorem step132424 : Forces 13 101 11 [1,8,3,0,4,0,6,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step208907
  decide +kernel

theorem step375979 : Forces 13 101 14 [1,8,3,0,4,0,6,0,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step375980 : Forces 13 101 14 [1,8,3,13,4,0,6,0,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417322 : Forces 13 101 15 [1,8,3,0,4,13,6,0,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417323 : Forces 13 101 15 [1,8,3,14,4,13,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step437976 : Forces 13 101 16 [1,8,3,0,4,13,6,14,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437977 : Forces 13 101 16 [1,8,3,15,4,13,6,14,10,0,5,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step437978 : Forces 13 101 16 [1,8,3,0,4,13,6,14,10,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step417324 : Forces 13 101 15 [1,8,3,0,4,13,6,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step437976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417325 : Forces 13 101 15 [1,8,3,0,4,13,6,0,10,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step375981 : Forces 13 101 14 [1,8,3,0,4,13,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step417322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417324⟩, True.intro⟩, step417325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417326 : Forces 13 101 15 [1,8,3,0,4,0,6,13,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417327 : Forces 13 101 15 [1,8,3,14,4,0,6,13,10,0,5,2] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step437979 : Forces 13 101 16 [1,8,3,0,4,14,6,13,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437980 : Forces 13 101 16 [1,8,3,15,4,14,6,13,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step437981 : Forces 13 101 16 [1,8,3,0,4,14,6,13,10,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step417328 : Forces 13 101 15 [1,8,3,0,4,14,6,13,10,0,5,2] [] Required := by
  refine splitGap ?_ step437979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417329 : Forces 13 101 15 [1,8,3,0,4,0,6,13,10,14,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step375982 : Forces 13 101 14 [1,8,3,0,4,0,6,13,10,0,5,2] [] Required := by
  refine splitGap ?_ step417326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417327⟩, True.intro⟩, step417328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417330 : Forces 13 101 15 [1,8,3,0,4,0,6,0,10,13,5,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step417331 : Forces 13 101 15 [1,8,3,14,4,0,6,0,10,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step417332 : Forces 13 101 15 [1,8,3,0,4,14,6,0,10,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step417333 : Forces 13 101 15 [1,8,3,0,4,0,6,14,10,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step375983 : Forces 13 101 14 [1,8,3,0,4,0,6,0,10,13,5,2] [] Required := by
  refine splitGap ?_ step417330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417331⟩, True.intro⟩, step417332⟩, True.intro⟩, step417333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301358 : Forces 13 101 13 [1,8,3,0,4,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step375979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375980⟩, True.intro⟩, step375981⟩, True.intro⟩, step375982⟩, True.intro⟩, step375983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208908 : Forces 13 101 12 [1,8,3,0,4,0,6,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301358
  decide +kernel

theorem step132425 : Forces 13 101 11 [1,8,3,0,4,0,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step208908
  decide +kernel

theorem step132426 : Forces 13 101 11 [1,8,3,0,4,0,6,0,0,10,5,2] [] Required := by
  refine priced 4 [(1,p 0x2a990838f1cc5162906),(1,p 0x264210)] ?_
  decide +kernel

theorem step72852 : Forces 13 101 10 [1,8,3,0,4,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step132421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132422⟩, True.intro⟩, step132423⟩, True.intro⟩, step132424⟩, step132425⟩, step132426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33836 : Forces 13 101 9 [1,8,3,0,4,0,6,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step72852
  decide +kernel

theorem step33837 : Forces 13 101 9 [1,0,3,8,4,0,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0x32cb2620e44831439881cc3162882),(833,p 0x19653250722398a1cc4162882)] ?_
  decide +kernel

theorem step72853 : Forces 13 101 10 [1,0,3,0,4,8,6,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step72854 : Forces 13 101 10 [1,9,3,0,4,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step72855 : Forces 13 101 10 [1,0,3,9,4,8,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step72856 : Forces 13 101 10 [1,0,3,0,4,8,6,9,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step132427 : Forces 13 101 11 [1,0,3,0,4,8,6,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132428 : Forces 13 101 11 [1,10,3,0,4,8,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step132429 : Forces 13 101 11 [1,0,3,10,4,8,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step132430 : Forces 13 101 11 [1,0,3,0,4,8,6,10,9,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xc94a48b14830e1882)] ?_
  decide +kernel

theorem step132431 : Forces 13 101 11 [1,0,3,0,4,8,6,0,9,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x13250710830d18830e1882),(1,p 0x13250710830b14830e1882),(1,p 0x990838b14830e1882),(1,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step72857 : Forces 13 101 10 [1,0,3,0,4,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step132427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132428⟩, True.intro⟩, step132429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132430⟩, True.intro⟩, step132431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72858 : Forces 13 101 10 [1,0,3,0,4,8,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step33838 : Forces 13 101 9 [1,0,3,0,4,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72854⟩, True.intro⟩, step72855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72856⟩, step72857⟩, step72858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72859 : Forces 13 101 10 [1,0,3,0,4,0,6,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step208909 : Forces 13 101 12 [1,9,3,0,4,0,6,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step208910 : Forces 13 101 12 [1,9,3,11,4,0,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step208911 : Forces 13 101 12 [1,9,3,0,4,11,6,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step437982 : Forces 13 101 16 [1,9,3,0,4,0,6,8,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step437983 : Forces 13 101 16 [1,9,3,15,4,0,6,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step437984 : Forces 13 101 16 [1,9,3,0,4,15,6,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step446341 : Forces 13 101 17 [1,9,3,0,4,0,6,8,11,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446342 : Forces 13 101 17 [1,9,3,16,4,0,6,8,11,15,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step446343 : Forces 13 101 17 [1,9,3,0,4,16,6,8,11,15,5,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step437985 : Forces 13 101 16 [1,9,3,0,4,0,6,8,11,15,5,2] [] Required := by
  refine splitGap ?_ step446341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446342⟩, True.intro⟩, step446343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417334 : Forces 13 101 15 [1,9,3,0,4,0,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step437982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437983⟩, True.intro⟩, step437984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375984 : Forces 13 101 14 [1,9,3,0,4,0,6,8,11,0,5,2] [] Required := by
  refine advance 6 8 ?_ step417334
  decide +kernel

theorem step301359 : Forces 13 101 13 [1,9,3,0,4,0,6,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375984
  decide +kernel

theorem step208912 : Forces 13 101 12 [1,9,3,0,4,0,6,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301359
  decide +kernel

theorem step437986 : Forces 13 101 16 [1,9,3,0,4,0,6,8,0,11,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step437987 : Forces 13 101 16 [1,9,3,15,4,0,6,8,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step437988 : Forces 13 101 16 [1,9,3,0,4,15,6,8,0,11,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x132528122106),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step449778 : Forces 13 101 18 [1,9,3,0,4,0,6,8,15,11,5,2] [17] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step449779 : Forces 13 101 18 [1,9,3,17,4,0,6,8,15,11,5,2] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step449780 : Forces 13 101 18 [1,9,3,0,4,17,6,8,15,11,5,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step446344 : Forces 13 101 17 [1,9,3,0,4,0,6,8,15,11,5,2] [] Required := by
  refine splitGap ?_ step449778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449779⟩, True.intro⟩, step449780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437989 : Forces 13 101 16 [1,9,3,0,4,0,6,8,15,11,5,2] [] Required := by
  refine advance 9 11 ?_ step446344
  decide +kernel

theorem step417335 : Forces 13 101 15 [1,9,3,0,4,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step437986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437987⟩, True.intro⟩, step437988⟩, True.intro⟩, True.intro⟩, step437989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375985 : Forces 13 101 14 [1,9,3,0,4,0,6,8,0,11,5,2] [] Required := by
  refine advance 6 8 ?_ step417335
  decide +kernel

theorem step301360 : Forces 13 101 13 [1,9,3,0,4,0,6,8,0,11,5,2] [] Required := by
  refine advance 0 3 ?_ step375985
  decide +kernel

theorem step208913 : Forces 13 101 12 [1,9,3,0,4,0,6,8,0,11,5,2] [] Required := by
  refine advance 1 3 ?_ step301360
  decide +kernel

theorem step132432 : Forces 13 101 11 [1,9,3,0,4,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step208909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208910⟩, True.intro⟩, step208911⟩, True.intro⟩, True.intro⟩, step208912⟩, step208913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72860 : Forces 13 101 10 [1,9,3,0,4,0,6,8,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132432
  decide +kernel

theorem step72861 : Forces 13 101 10 [1,0,3,9,4,0,6,8,0,0,5,2] [] Required := by
  refine priced 10003 [(391,p 0x1964c4a0624e44831439881cc3162882),(625,p 0x1964a4a04a4e448314398818c3162882),(234,p 0xca64a5018c60e1882),(234,p 0xaa64a5018c60e1882)] ?_
  decide +kernel

theorem step72862 : Forces 13 101 10 [1,0,3,0,4,9,6,8,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step132433 : Forces 13 101 11 [1,0,3,0,4,0,6,8,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step132434 : Forces 13 101 11 [1,10,3,0,4,0,6,8,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step132435 : Forces 13 101 11 [1,0,3,10,4,0,6,8,9,0,5,2] [] Required := by
  refine collision 2 5 7 9 17 ?_
  decide +kernel

theorem step132436 : Forces 13 101 11 [1,0,3,0,4,10,6,8,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step132437 : Forces 13 101 11 [1,0,3,0,4,0,6,8,9,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step72863 : Forces 13 101 10 [1,0,3,0,4,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step132433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132434⟩, True.intro⟩, step132435⟩, True.intro⟩, step132436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72864 : Forces 13 101 10 [1,0,3,0,4,0,6,8,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step33839 : Forces 13 101 9 [1,0,3,0,4,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step72859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72860⟩, True.intro⟩, step72861⟩, True.intro⟩, step72862⟩, True.intro⟩, True.intro⟩, step72863⟩, step72864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72865 : Forces 13 101 10 [1,0,3,0,4,0,6,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step208914 : Forces 13 101 12 [1,9,3,0,4,0,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step208915 : Forces 13 101 12 [1,9,3,11,4,0,6,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417336 : Forces 13 101 15 [1,9,3,0,4,11,6,0,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417337 : Forces 13 101 15 [1,9,3,14,4,11,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step446345 : Forces 13 101 17 [1,9,3,0,4,11,6,14,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446346 : Forces 13 101 17 [1,9,3,16,4,11,6,14,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step446347 : Forces 13 101 17 [1,9,3,0,4,11,6,14,8,16,5,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step437990 : Forces 13 101 16 [1,9,3,0,4,11,6,14,8,0,5,2] [] Required := by
  refine splitGap ?_ step446345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417338 : Forces 13 101 15 [1,9,3,0,4,11,6,14,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step437990
  decide +kernel

theorem step417339 : Forces 13 101 15 [1,9,3,0,4,11,6,0,8,14,5,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step375986 : Forces 13 101 14 [1,9,3,0,4,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step417336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417338⟩, True.intro⟩, step417339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301361 : Forces 13 101 13 [1,9,3,0,4,11,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375986
  decide +kernel

theorem step208916 : Forces 13 101 12 [1,9,3,0,4,11,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301361
  decide +kernel

theorem step417340 : Forces 13 101 15 [1,9,3,0,4,0,6,11,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417341 : Forces 13 101 15 [1,9,3,14,4,0,6,11,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step437991 : Forces 13 101 16 [1,9,3,0,4,14,6,11,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437992 : Forces 13 101 16 [1,9,3,15,4,14,6,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step437993 : Forces 13 101 16 [1,9,3,0,4,14,6,11,8,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step417342 : Forces 13 101 15 [1,9,3,0,4,14,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step437991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417343 : Forces 13 101 15 [1,9,3,0,4,0,6,11,8,14,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step375987 : Forces 13 101 14 [1,9,3,0,4,0,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step417340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417341⟩, True.intro⟩, step417342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301362 : Forces 13 101 13 [1,9,3,0,4,0,6,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375987
  decide +kernel

theorem step208917 : Forces 13 101 12 [1,9,3,0,4,0,6,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301362
  decide +kernel

theorem step208918 : Forces 13 101 12 [1,9,3,0,4,0,6,0,8,11,5,2] [] Required := by
  refine priced 4 [(1,p 0x990838f1cc5162906)] ?_
  decide +kernel

theorem step132438 : Forces 13 101 11 [1,9,3,0,4,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step208914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208915⟩, True.intro⟩, step208916⟩, True.intro⟩, step208917⟩, True.intro⟩, step208918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72866 : Forces 13 101 10 [1,9,3,0,4,0,6,0,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132438
  decide +kernel

theorem step72867 : Forces 13 101 10 [1,0,3,9,4,0,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(682,p 0xc98a499250726418a1cc4162882),(227,p 0xc98a493250722398a18c4162882),(227,p 0xc98a493250722398a18c4122082),(228,p 0x64b524992838f1cc5122082)] ?_
  decide +kernel

theorem step132439 : Forces 13 101 11 [1,0,3,0,4,9,6,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132440 : Forces 13 101 11 [1,10,3,0,4,9,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step132441 : Forces 13 101 11 [1,0,3,10,4,9,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step132442 : Forces 13 101 11 [1,0,3,0,4,9,6,10,8,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xc94a48b14830e1882)] ?_
  decide +kernel

theorem step132443 : Forces 13 101 11 [1,0,3,0,4,9,6,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72868 : Forces 13 101 10 [1,0,3,0,4,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step132439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132440⟩, True.intro⟩, step132441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132442⟩, True.intro⟩, step132443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132444 : Forces 13 101 11 [1,0,3,0,4,0,6,9,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step301363 : Forces 13 101 13 [1,10,3,0,4,0,6,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step301364 : Forces 13 101 13 [1,10,3,12,4,0,6,9,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step450921 : Forces 13 101 20 [1,10,3,0,4,12,6,9,8,0,5,2] [19] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450922 : Forces 13 101 20 [1,10,3,19,4,12,6,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step450923 : Forces 13 101 20 [1,10,3,0,4,12,6,9,8,19,5,2] [] Required := by
  refine collision 5 8 8 10 27 ?_
  decide +kernel

theorem step450648 : Forces 13 101 19 [1,10,3,0,4,12,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step450921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449781 : Forces 13 101 18 [1,10,3,0,4,12,6,9,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step450648
  decide +kernel

theorem step446348 : Forces 13 101 17 [1,10,3,0,4,12,6,9,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step449781
  decide +kernel

theorem step437994 : Forces 13 101 16 [1,10,3,0,4,12,6,9,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step446348
  decide +kernel

theorem step417344 : Forces 13 101 15 [1,10,3,0,4,12,6,9,8,0,5,2] [] Required := by
  refine advance 6 8 ?_ step437994
  decide +kernel

theorem step375988 : Forces 13 101 14 [1,10,3,0,4,12,6,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417344
  decide +kernel

theorem step301365 : Forces 13 101 13 [1,10,3,0,4,12,6,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375988
  decide +kernel

theorem step301366 : Forces 13 101 13 [1,10,3,0,4,0,6,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step208919 : Forces 13 101 12 [1,10,3,0,4,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step301363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301364⟩, True.intro⟩, step301365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132445 : Forces 13 101 11 [1,10,3,0,4,0,6,9,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step208919
  decide +kernel

theorem step132446 : Forces 13 101 11 [1,0,3,10,4,0,6,9,8,0,5,2] [] Required := by
  refine collision 2 5 7 9 17 ?_
  decide +kernel

theorem step132447 : Forces 13 101 11 [1,0,3,0,4,10,6,9,8,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xc94a48b14830e1882)] ?_
  decide +kernel

theorem step132448 : Forces 13 101 11 [1,0,3,0,4,0,6,9,8,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step72869 : Forces 13 101 10 [1,0,3,0,4,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step132444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132445⟩, True.intro⟩, step132446⟩, True.intro⟩, step132447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72870 : Forces 13 101 10 [1,0,3,0,4,0,6,0,8,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step33840 : Forces 13 101 9 [1,0,3,0,4,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step72865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72866⟩, True.intro⟩, step72867⟩, True.intro⟩, step72868⟩, True.intro⟩, step72869⟩, True.intro⟩, step72870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72871 : Forces 13 101 10 [1,0,3,0,4,0,6,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step72872 : Forces 13 101 10 [1,9,3,0,4,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step72873 : Forces 13 101 10 [1,0,3,9,4,0,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step72874 : Forces 13 101 10 [1,0,3,0,4,9,6,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step72875 : Forces 13 101 10 [1,0,3,0,4,0,6,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step72876 : Forces 13 101 10 [1,0,3,0,4,0,6,0,9,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step33841 : Forces 13 101 9 [1,0,3,0,4,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step72871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72872⟩, True.intro⟩, step72873⟩, True.intro⟩, step72874⟩, True.intro⟩, step72875⟩, step72876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14903 : Forces 13 101 8 [1,0,3,0,4,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step33835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33836⟩, True.intro⟩, step33837⟩, True.intro⟩, step33838⟩, True.intro⟩, step33839⟩, step33840⟩, step33841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6893 : Forces 13 101 7 [1,0,3,0,4,0,6,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step14903
  decide +kernel

theorem step33842 : Forces 13 101 9 [1,0,3,0,4,0,0,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step132449 : Forces 13 101 11 [1,8,3,0,4,0,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step132450 : Forces 13 101 11 [1,8,3,10,4,0,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step132451 : Forces 13 101 11 [1,8,3,0,4,10,0,6,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1964a4a0990730839468c41852082902),(3,p 0x5494a439ce)] ?_
  decide +kernel

theorem step375989 : Forces 13 101 14 [1,8,3,0,4,0,10,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step375990 : Forces 13 101 14 [1,8,3,13,4,0,10,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step417345 : Forces 13 101 15 [1,8,3,0,4,13,10,6,0,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step417346 : Forces 13 101 15 [1,8,3,14,4,13,10,6,0,0,5,2] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step437995 : Forces 13 101 16 [1,8,3,0,4,13,10,6,14,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437996 : Forces 13 101 16 [1,8,3,15,4,13,10,6,14,0,5,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step437997 : Forces 13 101 16 [1,8,3,0,4,13,10,6,14,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step417347 : Forces 13 101 15 [1,8,3,0,4,13,10,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step437995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437998 : Forces 13 101 16 [1,8,3,0,4,13,10,6,0,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step437999 : Forces 13 101 16 [1,8,3,15,4,13,10,6,0,14,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step438000 : Forces 13 101 16 [1,8,3,0,4,13,10,6,15,14,5,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step417348 : Forces 13 101 15 [1,8,3,0,4,13,10,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step437998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375991 : Forces 13 101 14 [1,8,3,0,4,13,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step417345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417347⟩, step417348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417349 : Forces 13 101 15 [1,8,3,0,4,0,10,6,13,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417350 : Forces 13 101 15 [1,8,3,14,4,0,10,6,13,0,5,2] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step438001 : Forces 13 101 16 [1,8,3,0,4,14,10,6,13,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438002 : Forces 13 101 16 [1,8,3,15,4,14,10,6,13,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step438003 : Forces 13 101 16 [1,8,3,0,4,14,10,6,13,15,5,2] [] Required := by
  refine collision 4 7 8 10 28 ?_
  decide +kernel

theorem step417351 : Forces 13 101 15 [1,8,3,0,4,14,10,6,13,0,5,2] [] Required := by
  refine splitGap ?_ step438001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417352 : Forces 13 101 15 [1,8,3,0,4,0,10,6,13,14,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step375992 : Forces 13 101 14 [1,8,3,0,4,0,10,6,13,0,5,2] [] Required := by
  refine splitGap ?_ step417349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417350⟩, True.intro⟩, step417351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417353 : Forces 13 101 15 [1,8,3,0,4,0,10,6,0,13,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step417354 : Forces 13 101 15 [1,8,3,14,4,0,10,6,0,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step417355 : Forces 13 101 15 [1,8,3,0,4,14,10,6,0,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step417356 : Forces 13 101 15 [1,8,3,0,4,0,10,6,14,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step375993 : Forces 13 101 14 [1,8,3,0,4,0,10,6,0,13,5,2] [] Required := by
  refine splitGap ?_ step417353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417354⟩, True.intro⟩, step417355⟩, True.intro⟩, True.intro⟩, step417356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301367 : Forces 13 101 13 [1,8,3,0,4,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step375989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375990⟩, True.intro⟩, step375991⟩, True.intro⟩, True.intro⟩, step375992⟩, step375993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208920 : Forces 13 101 12 [1,8,3,0,4,0,10,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301367
  decide +kernel

theorem step132452 : Forces 13 101 11 [1,8,3,0,4,0,10,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step208920
  decide +kernel

theorem step375994 : Forces 13 101 14 [1,8,3,0,4,0,0,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step375995 : Forces 13 101 14 [1,8,3,13,4,0,0,6,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step375996 : Forces 13 101 14 [1,8,3,0,4,13,0,6,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520990730839468c41852082902),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step417357 : Forces 13 101 15 [1,8,3,0,4,0,13,6,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417358 : Forces 13 101 15 [1,8,3,14,4,0,13,6,10,0,5,2] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step438004 : Forces 13 101 16 [1,8,3,0,4,14,13,6,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438005 : Forces 13 101 16 [1,8,3,15,4,14,13,6,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step438006 : Forces 13 101 16 [1,8,3,0,4,14,13,6,10,15,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step417359 : Forces 13 101 15 [1,8,3,0,4,14,13,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step438004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417360 : Forces 13 101 15 [1,8,3,0,4,0,13,6,10,14,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step375997 : Forces 13 101 14 [1,8,3,0,4,0,13,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step417357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417358⟩, True.intro⟩, step417359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375998 : Forces 13 101 14 [1,8,3,0,4,0,0,6,10,13,5,2] [] Required := by
  refine priced 10 [(1,p 0x1344831468c41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step301368 : Forces 13 101 13 [1,8,3,0,4,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step375994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375995⟩, True.intro⟩, step375996⟩, step375997⟩, True.intro⟩, True.intro⟩, step375998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208921 : Forces 13 101 12 [1,8,3,0,4,0,0,6,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301368
  decide +kernel

theorem step132453 : Forces 13 101 11 [1,8,3,0,4,0,0,6,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step208921
  decide +kernel

theorem step132454 : Forces 13 101 11 [1,8,3,0,4,0,0,6,0,10,5,2] [] Required := by
  refine priced 11 [(1,p 0xc98941344831468a41852082902),(2,p 0x1294913463142108)] ?_
  decide +kernel

theorem step72877 : Forces 13 101 10 [1,8,3,0,4,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132450⟩, True.intro⟩, step132451⟩, step132452⟩, True.intro⟩, step132453⟩, step132454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33843 : Forces 13 101 9 [1,8,3,0,4,0,0,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step72877
  decide +kernel

theorem step33844 : Forces 13 101 9 [1,0,3,8,4,0,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(175,p 0x32c989413448314398818c3162882),(878,p 0x32c989413448314318818c3162882),(175,p 0x329929413448314318818c3162882)] ?_
  decide +kernel

theorem step72878 : Forces 13 101 10 [1,0,3,0,4,8,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step72879 : Forces 13 101 10 [1,9,3,0,4,8,0,6,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step72880 : Forces 13 101 10 [1,0,3,9,4,8,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step72881 : Forces 13 101 10 [1,0,3,0,4,8,9,6,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step72882 : Forces 13 101 10 [1,0,3,0,4,8,0,6,9,0,5,2] [] Required := by
  refine priced 10003 [(263,p 0x19314918a41524e612728d1883162882),(526,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(263,p 0x52941ce70e1882),(263,p 0xe1882)] ?_
  decide +kernel

theorem step132455 : Forces 13 101 11 [1,0,3,0,4,8,0,6,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132456 : Forces 13 101 11 [1,10,3,0,4,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step132457 : Forces 13 101 11 [1,0,3,10,4,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step132458 : Forces 13 101 11 [1,0,3,0,4,8,10,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step132459 : Forces 13 101 11 [1,0,3,0,4,8,0,6,10,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72883 : Forces 13 101 10 [1,0,3,0,4,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step132455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132456⟩, True.intro⟩, step132457⟩, True.intro⟩, True.intro⟩, step132458⟩, True.intro⟩, step132459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33845 : Forces 13 101 9 [1,0,3,0,4,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step72878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72879⟩, True.intro⟩, step72880⟩, True.intro⟩, True.intro⟩, step72881⟩, True.intro⟩, step72882⟩, step72883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72884 : Forces 13 101 10 [1,0,3,0,4,0,8,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step208922 : Forces 13 101 12 [1,9,3,0,4,0,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step208923 : Forces 13 101 12 [1,9,3,11,4,0,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step208924 : Forces 13 101 12 [1,9,3,0,4,11,8,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x6532528162906),(1,p 0x2a4a52),(1,p 0x4a52)] ?_
  decide +kernel

theorem step438007 : Forces 13 101 16 [1,9,3,0,4,0,8,6,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step438008 : Forces 13 101 16 [1,9,3,15,4,0,8,6,11,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x64c52452904483143188)] ?_
  decide +kernel

theorem step446349 : Forces 13 101 17 [1,9,3,0,4,15,8,6,11,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446350 : Forces 13 101 17 [1,9,3,16,4,15,8,6,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step446351 : Forces 13 101 17 [1,9,3,0,4,15,8,6,11,16,5,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step438009 : Forces 13 101 16 [1,9,3,0,4,15,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step446349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446352 : Forces 13 101 17 [1,9,3,0,4,0,8,6,11,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446353 : Forces 13 101 17 [1,9,3,16,4,0,8,6,11,15,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step446354 : Forces 13 101 17 [1,9,3,0,4,16,8,6,11,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step438010 : Forces 13 101 16 [1,9,3,0,4,0,8,6,11,15,5,2] [] Required := by
  refine splitGap ?_ step446352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446353⟩, True.intro⟩, step446354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417361 : Forces 13 101 15 [1,9,3,0,4,0,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step438007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438008⟩, True.intro⟩, step438009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375999 : Forces 13 101 14 [1,9,3,0,4,0,8,6,11,0,5,2] [] Required := by
  refine advance 6 8 ?_ step417361
  decide +kernel

theorem step301369 : Forces 13 101 13 [1,9,3,0,4,0,8,6,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375999
  decide +kernel

theorem step208925 : Forces 13 101 12 [1,9,3,0,4,0,8,6,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301369
  decide +kernel

theorem step438011 : Forces 13 101 16 [1,9,3,0,4,0,8,6,0,11,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438012 : Forces 13 101 16 [1,9,3,15,4,0,8,6,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step438013 : Forces 13 101 16 [1,9,3,0,4,15,8,6,0,11,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x132528122106),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step449782 : Forces 13 101 18 [1,9,3,0,4,0,8,6,15,11,5,2] [17] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step449783 : Forces 13 101 18 [1,9,3,17,4,0,8,6,15,11,5,2] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step449784 : Forces 13 101 18 [1,9,3,0,4,17,8,6,15,11,5,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step446355 : Forces 13 101 17 [1,9,3,0,4,0,8,6,15,11,5,2] [] Required := by
  refine splitGap ?_ step449782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449783⟩, True.intro⟩, step449784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438014 : Forces 13 101 16 [1,9,3,0,4,0,8,6,15,11,5,2] [] Required := by
  refine advance 9 11 ?_ step446355
  decide +kernel

theorem step417362 : Forces 13 101 15 [1,9,3,0,4,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step438011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438012⟩, True.intro⟩, step438013⟩, True.intro⟩, True.intro⟩, step438014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376000 : Forces 13 101 14 [1,9,3,0,4,0,8,6,0,11,5,2] [] Required := by
  refine advance 6 8 ?_ step417362
  decide +kernel

theorem step301370 : Forces 13 101 13 [1,9,3,0,4,0,8,6,0,11,5,2] [] Required := by
  refine advance 0 3 ?_ step376000
  decide +kernel

theorem step208926 : Forces 13 101 12 [1,9,3,0,4,0,8,6,0,11,5,2] [] Required := by
  refine advance 1 3 ?_ step301370
  decide +kernel

theorem step132460 : Forces 13 101 11 [1,9,3,0,4,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208923⟩, True.intro⟩, step208924⟩, True.intro⟩, True.intro⟩, step208925⟩, step208926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72885 : Forces 13 101 10 [1,9,3,0,4,0,8,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132460
  decide +kernel

theorem step72886 : Forces 13 101 10 [1,0,3,9,4,0,8,6,0,0,5,2] [] Required := by
  refine priced 10003 [(391,p 0x1964c4a0624e44831439881cc3162882),(625,p 0x1964a4a04a4e448314398818c3162882),(234,p 0xca64a5018c60e1882),(234,p 0xaa64a5018c60e1882)] ?_
  decide +kernel

theorem step72887 : Forces 13 101 10 [1,0,3,0,4,9,8,6,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step72888 : Forces 13 101 10 [1,0,3,0,4,0,8,6,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step72889 : Forces 13 101 10 [1,0,3,0,4,0,8,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step33846 : Forces 13 101 9 [1,0,3,0,4,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step72884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72885⟩, True.intro⟩, step72886⟩, True.intro⟩, step72887⟩, True.intro⟩, True.intro⟩, step72888⟩, step72889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33847 : Forces 13 101 9 [1,0,3,0,4,0,0,6,8,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32629231482a992628d1883162882),(1,p 0x32629231482a990628d1883162882),(1,p 0xf18c60e1882)] ?_
  decide +kernel

theorem step72890 : Forces 13 101 10 [1,0,3,0,4,0,0,6,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step72891 : Forces 13 101 10 [1,9,3,0,4,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step72892 : Forces 13 101 10 [1,0,3,9,4,0,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step72893 : Forces 13 101 10 [1,0,3,0,4,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step72894 : Forces 13 101 10 [1,0,3,0,4,0,9,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step72895 : Forces 13 101 10 [1,0,3,0,4,0,0,6,9,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step33848 : Forces 13 101 9 [1,0,3,0,4,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step72890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72891⟩, True.intro⟩, step72892⟩, True.intro⟩, step72893⟩, step72894⟩, True.intro⟩, step72895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14904 : Forces 13 101 8 [1,0,3,0,4,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step33842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33843⟩, True.intro⟩, step33844⟩, True.intro⟩, step33845⟩, step33846⟩, True.intro⟩, step33847⟩, step33848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6894 : Forces 13 101 7 [1,0,3,0,4,0,0,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step14904
  decide +kernel

end Pure13L101
