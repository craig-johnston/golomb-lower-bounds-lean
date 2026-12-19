import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4573 : Forces 13 101 7 [1,0,2,0,0,0,5,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step4574 : Forces 13 101 7 [1,6,2,0,0,0,5,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4575 : Forces 13 101 7 [1,0,2,6,0,0,5,0,0,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x6594c941c89e314814a3122082)] ?_
  decide +kernel

theorem step25043 : Forces 13 101 9 [1,0,2,0,6,0,5,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step25044 : Forces 13 101 9 [1,8,2,0,6,0,5,0,0,0,4,3] [] Required := by
  refine priced 10001 [(833,p 0x32ca64a0e44731458a41852082902),(834,p 0xca6990838f1cc5162906),(2500,p 0x154c8420318c),(833,p 0x264210)] ?_
  decide +kernel

theorem step25045 : Forces 13 101 9 [1,0,2,8,6,0,5,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step55511 : Forces 13 101 10 [1,0,2,0,6,8,5,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step55512 : Forces 13 101 10 [1,9,2,0,6,8,5,0,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x5532108122106),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step55513 : Forces 13 101 10 [1,0,2,9,6,8,5,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step55514 : Forces 13 101 10 [1,0,2,0,6,8,5,9,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step107323 : Forces 13 101 11 [1,0,2,0,6,8,5,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107324 : Forces 13 101 11 [1,10,2,0,6,8,5,0,9,0,4,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step107325 : Forces 13 101 11 [1,0,2,10,6,8,5,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107326 : Forces 13 101 11 [1,0,2,0,6,8,5,10,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step107327 : Forces 13 101 11 [1,0,2,0,6,8,5,0,9,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step55515 : Forces 13 101 10 [1,0,2,0,6,8,5,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step107323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107324⟩, True.intro⟩, step107325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107326⟩, True.intro⟩, step107327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55516 : Forces 13 101 10 [1,0,2,0,6,8,5,0,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step25046 : Forces 13 101 9 [1,0,2,0,6,8,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step55511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55512⟩, True.intro⟩, step55513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55514⟩, step55515⟩, step55516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55517 : Forces 13 101 10 [1,0,2,0,6,0,5,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step55518 : Forces 13 101 10 [1,9,2,0,6,0,5,8,0,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x195494a04a4e44731458a41842082102),(1666,p 0x5494a4318c),(1667,p 0x2a4a52)] ?_
  decide +kernel

theorem step55519 : Forces 13 101 10 [1,0,2,9,6,0,5,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step55520 : Forces 13 101 10 [1,0,2,0,6,9,5,8,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step55521 : Forces 13 101 10 [1,0,2,0,6,0,5,8,9,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55522 : Forces 13 101 10 [1,0,2,0,6,0,5,8,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step25047 : Forces 13 101 9 [1,0,2,0,6,0,5,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step55517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55518⟩, True.intro⟩, step55519⟩, True.intro⟩, step55520⟩, True.intro⟩, True.intro⟩, step55521⟩, step55522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55523 : Forces 13 101 10 [1,0,2,0,6,0,5,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step352955 : Forces 13 101 14 [1,9,2,0,6,0,5,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step352956 : Forces 13 101 14 [1,9,2,13,6,0,5,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step405855 : Forces 13 101 15 [1,9,2,0,6,13,5,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405856 : Forces 13 101 15 [1,9,2,14,6,13,5,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step405857 : Forces 13 101 15 [1,9,2,0,6,13,5,14,8,0,4,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step405858 : Forces 13 101 15 [1,9,2,0,6,13,5,0,8,14,4,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step352957 : Forces 13 101 14 [1,9,2,0,6,13,5,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step405855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405857⟩, True.intro⟩, step405858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405859 : Forces 13 101 15 [1,9,2,0,6,0,5,13,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step405860 : Forces 13 101 15 [1,9,2,14,6,0,5,13,8,0,4,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step432927 : Forces 13 101 16 [1,9,2,0,6,14,5,13,8,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432928 : Forces 13 101 16 [1,9,2,15,6,14,5,13,8,0,4,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step432929 : Forces 13 101 16 [1,9,2,0,6,14,5,13,8,15,4,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step405861 : Forces 13 101 15 [1,9,2,0,6,14,5,13,8,0,4,3] [] Required := by
  refine splitGap ?_ step432927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405862 : Forces 13 101 15 [1,9,2,0,6,0,5,13,8,14,4,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step352958 : Forces 13 101 14 [1,9,2,0,6,0,5,13,8,0,4,3] [] Required := by
  refine splitGap ?_ step405859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405860⟩, True.intro⟩, step405861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352959 : Forces 13 101 14 [1,9,2,0,6,0,5,0,8,13,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step261938 : Forces 13 101 13 [1,9,2,0,6,0,5,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step352955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352956⟩, True.intro⟩, step352957⟩, True.intro⟩, step352958⟩, True.intro⟩, step352959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173675 : Forces 13 101 12 [1,9,2,0,6,0,5,0,8,0,4,3] [] Required := by
  refine advance 0 3 ?_ step261938
  decide +kernel

theorem step107328 : Forces 13 101 11 [1,9,2,0,6,0,5,0,8,0,4,3] [] Required := by
  refine advance 1 3 ?_ step173675
  decide +kernel

theorem step55524 : Forces 13 101 10 [1,9,2,0,6,0,5,0,8,0,4,3] [] Required := by
  refine advance 0 2 ?_ step107328
  decide +kernel

theorem step55525 : Forces 13 101 10 [1,0,2,9,6,0,5,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107329 : Forces 13 101 11 [1,0,2,0,6,9,5,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step444736 : Forces 13 101 17 [1,10,2,0,6,9,5,0,8,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444737 : Forces 13 101 17 [1,10,2,16,6,9,5,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449322 : Forces 13 101 18 [1,10,2,0,6,9,5,16,8,0,4,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449323 : Forces 13 101 18 [1,10,2,17,6,9,5,16,8,0,4,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step449324 : Forces 13 101 18 [1,10,2,0,6,9,5,16,8,17,4,3] [] Required := by
  refine collision 7 9 9 12 24 ?_
  decide +kernel

theorem step444738 : Forces 13 101 17 [1,10,2,0,6,9,5,16,8,0,4,3] [] Required := by
  refine splitGap ?_ step449322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444739 : Forces 13 101 17 [1,10,2,0,6,9,5,0,8,16,4,3] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step432930 : Forces 13 101 16 [1,10,2,0,6,9,5,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step444736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444738⟩, True.intro⟩, step444739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405863 : Forces 13 101 15 [1,10,2,0,6,9,5,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step432930
  decide +kernel

theorem step352960 : Forces 13 101 14 [1,10,2,0,6,9,5,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step405863
  decide +kernel

theorem step261939 : Forces 13 101 13 [1,10,2,0,6,9,5,0,8,0,4,3] [] Required := by
  refine advance 0 3 ?_ step352960
  decide +kernel

theorem step173676 : Forces 13 101 12 [1,10,2,0,6,9,5,0,8,0,4,3] [] Required := by
  refine advance 1 3 ?_ step261939
  decide +kernel

theorem step107330 : Forces 13 101 11 [1,10,2,0,6,9,5,0,8,0,4,3] [] Required := by
  refine advance 0 2 ?_ step173676
  decide +kernel

theorem step107331 : Forces 13 101 11 [1,0,2,10,6,9,5,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107332 : Forces 13 101 11 [1,0,2,0,6,9,5,10,8,0,4,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step107333 : Forces 13 101 11 [1,0,2,0,6,9,5,0,8,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step55526 : Forces 13 101 10 [1,0,2,0,6,9,5,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step107329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107330⟩, True.intro⟩, step107331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107332⟩, True.intro⟩, step107333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55527 : Forces 13 101 10 [1,0,2,0,6,0,5,9,8,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55528 : Forces 13 101 10 [1,0,2,0,6,0,5,0,8,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step25048 : Forces 13 101 9 [1,0,2,0,6,0,5,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step55523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55524⟩, True.intro⟩, step55525⟩, True.intro⟩, step55526⟩, True.intro⟩, step55527⟩, True.intro⟩, step55528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55529 : Forces 13 101 10 [1,0,2,0,6,0,5,0,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step55530 : Forces 13 101 10 [1,9,2,0,6,0,5,0,0,8,4,3] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step55531 : Forces 13 101 10 [1,0,2,9,6,0,5,0,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step55532 : Forces 13 101 10 [1,0,2,0,6,9,5,0,0,8,4,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step107334 : Forces 13 101 11 [1,0,2,0,6,0,5,9,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step107335 : Forces 13 101 11 [1,10,2,0,6,0,5,9,0,8,4,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step107336 : Forces 13 101 11 [1,0,2,10,6,0,5,9,0,8,4,3] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step107337 : Forces 13 101 11 [1,0,2,0,6,10,5,9,0,8,4,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step107338 : Forces 13 101 11 [1,0,2,0,6,0,5,9,10,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step55533 : Forces 13 101 10 [1,0,2,0,6,0,5,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step107334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107335⟩, True.intro⟩, step107336⟩, True.intro⟩, step107337⟩, True.intro⟩, True.intro⟩, step107338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55534 : Forces 13 101 10 [1,0,2,0,6,0,5,0,9,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step25049 : Forces 13 101 9 [1,0,2,0,6,0,5,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step55529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55530⟩, True.intro⟩, step55531⟩, True.intro⟩, step55532⟩, True.intro⟩, step55533⟩, step55534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11353 : Forces 13 101 8 [1,0,2,0,6,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step25043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25044⟩, True.intro⟩, step25045⟩, True.intro⟩, step25046⟩, True.intro⟩, step25047⟩, step25048⟩, step25049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4576 : Forces 13 101 7 [1,0,2,0,6,0,5,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11353
  decide +kernel

theorem step25050 : Forces 13 101 9 [1,0,2,0,0,6,5,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step25051 : Forces 13 101 9 [1,8,2,0,0,6,5,0,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step25052 : Forces 13 101 9 [1,0,2,8,0,6,5,0,0,0,4,3] [] Required := by
  refine priced 40 [(1,p 0x32caa4a0e25062239481ca3122082),(3,p 0x32caa4a0e25061e314818a3122082),(1,p 0x32ca64a0e21061e314814a3122082),(1,p 0x65344841c420c18a5122082),(1,p 0x65344841c420c14a50e1882)] ?_
  decide +kernel

theorem step55535 : Forces 13 101 10 [1,0,2,0,8,6,5,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step55536 : Forces 13 101 10 [1,9,2,0,8,6,5,0,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step55537 : Forces 13 101 10 [1,0,2,9,8,6,5,0,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step55538 : Forces 13 101 10 [1,0,2,0,8,6,5,9,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step107339 : Forces 13 101 11 [1,0,2,0,8,6,5,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107340 : Forces 13 101 11 [1,10,2,0,8,6,5,0,9,0,4,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step107341 : Forces 13 101 11 [1,0,2,10,8,6,5,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107342 : Forces 13 101 11 [1,0,2,0,8,6,5,10,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step107343 : Forces 13 101 11 [1,0,2,0,8,6,5,0,9,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step55539 : Forces 13 101 10 [1,0,2,0,8,6,5,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step107339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107340⟩, True.intro⟩, step107341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107342⟩, True.intro⟩, step107343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55540 : Forces 13 101 10 [1,0,2,0,8,6,5,0,0,9,4,3] [] Required := by
  refine priced 16 [(3,p 0x653210710830b14830e1882),(1,p 0x4d1210710830b14830e1882)] ?_
  decide +kernel

theorem step25053 : Forces 13 101 9 [1,0,2,0,8,6,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step55535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55536⟩, True.intro⟩, step55537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55538⟩, step55539⟩, step55540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25054 : Forces 13 101 9 [1,0,2,0,0,6,5,8,0,0,4,3] [] Required := by
  refine priced 10005 [(391,p 0x32c98940c49c624c4d120831e3882),(234,p 0x195494a04a4e3c91083122082),(78,p 0x195494a04a4e3491083122082),(313,p 0x195494a04a4e34910830e1882),(312,p 0xca64a5034910830e1882),(234,p 0x324a5234910830e1882)] ?_
  decide +kernel

theorem step55541 : Forces 13 101 10 [1,0,2,0,0,6,5,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step55542 : Forces 13 101 10 [1,9,2,0,0,6,5,0,8,0,4,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step55543 : Forces 13 101 10 [1,0,2,9,0,6,5,0,8,0,4,3] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step107344 : Forces 13 101 11 [1,0,2,0,9,6,5,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107345 : Forces 13 101 11 [1,10,2,0,9,6,5,0,8,0,4,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step107346 : Forces 13 101 11 [1,0,2,10,9,6,5,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107347 : Forces 13 101 11 [1,0,2,0,9,6,5,10,8,0,4,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step107348 : Forces 13 101 11 [1,0,2,0,9,6,5,0,8,10,4,3] [] Required := by
  refine priced 10 [(1,p 0x13250710830b1483122082),(1,p 0x13250710830b14830e1882)] ?_
  decide +kernel

theorem step55544 : Forces 13 101 10 [1,0,2,0,9,6,5,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step107344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107345⟩, True.intro⟩, step107346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107347⟩, True.intro⟩, step107348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55545 : Forces 13 101 10 [1,0,2,0,0,6,5,9,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x64c5245a9044d1883122082),(1,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step55546 : Forces 13 101 10 [1,0,2,0,0,6,5,0,8,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step25055 : Forces 13 101 9 [1,0,2,0,0,6,5,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step55541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55542⟩, True.intro⟩, step55543⟩, step55544⟩, True.intro⟩, True.intro⟩, step55545⟩, True.intro⟩, step55546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25056 : Forces 13 101 9 [1,0,2,0,0,6,5,0,0,8,4,3] [] Required := by
  refine priced 10000 [(357,p 0x1964a41c4a0c44f1c83122082),(357,p 0x195c941c4a0c44f1c83122082),(1429,p 0xaa2420e34910830e1882)] ?_
  decide +kernel

theorem step11354 : Forces 13 101 8 [1,0,2,0,0,6,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step25050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25051⟩, True.intro⟩, step25052⟩, step25053⟩, True.intro⟩, True.intro⟩, step25054⟩, step25055⟩, step25056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4577 : Forces 13 101 7 [1,0,2,0,0,6,5,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11354
  decide +kernel

theorem step25057 : Forces 13 101 9 [1,0,2,0,0,0,5,6,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step25058 : Forces 13 101 9 [1,8,2,0,0,0,5,6,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step25059 : Forces 13 101 9 [1,0,2,8,0,0,5,6,0,0,4,3] [] Required := by
  refine priced 10002 [(312,p 0x32c98940c49caa2414820a3162882),(782,p 0x32b92940949c89e294814a3122082),(156,p 0x32b92940949c89a294814a3122082),(156,p 0x195494a089a294814a3122082),(157,p 0x195494a0896294814a3122082)] ?_
  decide +kernel

theorem step55547 : Forces 13 101 10 [1,0,2,0,8,0,5,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step55548 : Forces 13 101 10 [1,9,2,0,8,0,5,6,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step55549 : Forces 13 101 10 [1,0,2,9,8,0,5,6,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step55550 : Forces 13 101 10 [1,0,2,0,8,9,5,6,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step55551 : Forces 13 101 10 [1,0,2,0,8,0,5,6,9,0,4,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step55552 : Forces 13 101 10 [1,0,2,0,8,0,5,6,0,9,4,3] [] Required := by
  refine priced 10002 [(227,p 0xc98940c49c990628f1c83162882),(455,p 0xc98940c49c990628f1883162882),(909,p 0x94a478c628910830e1882),(227,p 0x25290c630910830e1882)] ?_
  decide +kernel

theorem step25060 : Forces 13 101 9 [1,0,2,0,8,0,5,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step55547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55548⟩, True.intro⟩, step55549⟩, True.intro⟩, step55550⟩, True.intro⟩, True.intro⟩, step55551⟩, step55552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25061 : Forces 13 101 9 [1,0,2,0,0,8,5,6,0,0,4,3] [] Required := by
  refine priced 10005 [(391,p 0x32c98940c49c624c4d120831e3882),(234,p 0x195494a04a4e3c91083122082),(78,p 0x195494a04a4e3491083122082),(313,p 0x195494a04a4e34910830e1882),(312,p 0xca64a5034910830e1882),(234,p 0x324a5234910830e1882)] ?_
  decide +kernel

theorem step25062 : Forces 13 101 9 [1,0,2,0,0,0,5,6,8,0,4,3] [] Required := by
  refine priced 10000 [(263,p 0x326292314818a3954cf1883162882),(526,p 0x326292314816a39344d1883162882),(395,p 0x16a51134910830e1882),(527,p 0xd2c910830e1882)] ?_
  decide +kernel

theorem step25063 : Forces 13 101 9 [1,0,2,0,0,0,5,6,0,8,4,3] [] Required := by
  refine priced 10000 [(588,p 0x19312818939344f1c83162882),(98,p 0x192d2814939144b1483122082),(294,p 0x992941134910830e1882),(883,p 0x12948f2c910830e1882)] ?_
  decide +kernel

theorem step11355 : Forces 13 101 8 [1,0,2,0,0,0,5,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step25057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25058⟩, True.intro⟩, step25059⟩, step25060⟩, step25061⟩, True.intro⟩, True.intro⟩, step25062⟩, step25063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4578 : Forces 13 101 7 [1,0,2,0,0,0,5,6,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11355
  decide +kernel

theorem step25064 : Forces 13 101 9 [1,0,2,0,0,0,5,0,6,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step25065 : Forces 13 101 9 [1,8,2,0,0,0,5,0,6,0,4,3] [] Required := by
  refine priced 10000 [(435,p 0x3262924c941c99e58a41842082102),(869,p 0x3262924c941c79e58a41842082102),(435,p 0x325a924c941c79a58841842082102),(2174,p 0x21081a294a)] ?_
  decide +kernel

theorem step25066 : Forces 13 101 9 [1,0,2,8,0,0,5,0,6,0,4,3] [] Required := by
  refine priced 10002 [(190,p 0x32629264b41c9a239481ca3162882),(245,p 0x32629254941c9a239481ca3162882),(108,p 0x3262924c941c99e314814a3122082),(544,p 0x3262924c941c99e294814a3122082),(109,p 0x3262924c941c89e294814a3122082),(217,p 0x325a924c941c796294814a3122082),(109,p 0x192d49264a0e3cb14a4122082)] ?_
  decide +kernel

theorem step55553 : Forces 13 101 10 [1,0,2,0,8,0,5,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step55554 : Forces 13 101 10 [1,9,2,0,8,0,5,0,6,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step55555 : Forces 13 101 10 [1,0,2,9,8,0,5,0,6,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step107349 : Forces 13 101 11 [1,0,2,0,8,9,5,0,6,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step432931 : Forces 13 101 16 [1,10,2,0,8,9,5,0,6,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432932 : Forces 13 101 16 [1,10,2,15,8,9,5,0,6,0,4,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step444740 : Forces 13 101 17 [1,10,2,0,8,9,5,15,6,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444741 : Forces 13 101 17 [1,10,2,16,8,9,5,15,6,0,4,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step444742 : Forces 13 101 17 [1,10,2,0,8,9,5,15,6,16,4,3] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step432933 : Forces 13 101 16 [1,10,2,0,8,9,5,15,6,0,4,3] [] Required := by
  refine splitGap ?_ step444740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432934 : Forces 13 101 16 [1,10,2,0,8,9,5,0,6,15,4,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step405864 : Forces 13 101 15 [1,10,2,0,8,9,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step432931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432933⟩, True.intro⟩, step432934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352961 : Forces 13 101 14 [1,10,2,0,8,9,5,0,6,0,4,3] [] Required := by
  refine advance 5 7 ?_ step405864
  decide +kernel

theorem step261940 : Forces 13 101 13 [1,10,2,0,8,9,5,0,6,0,4,3] [] Required := by
  refine advance 0 3 ?_ step352961
  decide +kernel

theorem step173677 : Forces 13 101 12 [1,10,2,0,8,9,5,0,6,0,4,3] [] Required := by
  refine advance 1 3 ?_ step261940
  decide +kernel

theorem step107350 : Forces 13 101 11 [1,10,2,0,8,9,5,0,6,0,4,3] [] Required := by
  refine advance 0 2 ?_ step173677
  decide +kernel

theorem step107351 : Forces 13 101 11 [1,0,2,10,8,9,5,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107352 : Forces 13 101 11 [1,0,2,0,8,9,5,10,6,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step107353 : Forces 13 101 11 [1,0,2,0,8,9,5,0,6,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step55556 : Forces 13 101 10 [1,0,2,0,8,9,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step107349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107350⟩, True.intro⟩, step107351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107352⟩, True.intro⟩, step107353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55557 : Forces 13 101 10 [1,0,2,0,8,0,5,9,6,0,4,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step55558 : Forces 13 101 10 [1,0,2,0,8,0,5,0,6,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step25067 : Forces 13 101 9 [1,0,2,0,8,0,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step55553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55554⟩, True.intro⟩, step55555⟩, True.intro⟩, step55556⟩, True.intro⟩, step55557⟩, True.intro⟩, step55558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55559 : Forces 13 101 10 [1,0,2,0,0,8,5,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step55560 : Forces 13 101 10 [1,9,2,0,0,8,5,0,6,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step55561 : Forces 13 101 10 [1,0,2,9,0,8,5,0,6,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e314818a3122082)] ?_
  decide +kernel

theorem step107354 : Forces 13 101 11 [1,0,2,0,9,8,5,0,6,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107355 : Forces 13 101 11 [1,10,2,0,9,8,5,0,6,0,4,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step107356 : Forces 13 101 11 [1,0,2,10,9,8,5,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107357 : Forces 13 101 11 [1,0,2,0,9,8,5,10,6,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step107358 : Forces 13 101 11 [1,0,2,0,9,8,5,0,6,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step55562 : Forces 13 101 10 [1,0,2,0,9,8,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step107354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107355⟩, True.intro⟩, step107356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107357⟩, True.intro⟩, step107358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55563 : Forces 13 101 10 [1,0,2,0,0,8,5,9,6,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x64c5245a9044d1883122082),(1,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step55564 : Forces 13 101 10 [1,0,2,0,0,8,5,0,6,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step25068 : Forces 13 101 9 [1,0,2,0,0,8,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step55559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55560⟩, True.intro⟩, step55561⟩, step55562⟩, True.intro⟩, True.intro⟩, step55563⟩, True.intro⟩, step55564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25069 : Forces 13 101 9 [1,0,2,0,0,0,5,8,6,0,4,3] [] Required := by
  refine priced 10004 [(192,p 0x326292314818a3934cf1c83162882),(385,p 0x326292314814a39344d1883162882),(385,p 0x326292314814a39344b1483122082),(769,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step25070 : Forces 13 101 9 [1,0,2,0,0,0,5,0,6,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step11356 : Forces 13 101 8 [1,0,2,0,0,0,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step25064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25065⟩, True.intro⟩, step25066⟩, step25067⟩, step25068⟩, True.intro⟩, step25069⟩, True.intro⟩, step25070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4579 : Forces 13 101 7 [1,0,2,0,0,0,5,0,6,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11356
  decide +kernel

theorem step4580 : Forces 13 101 7 [1,0,2,0,0,0,5,0,0,6,4,3] [] Required := by
  refine priced 10001 [(227,p 0x32c96839344f1c83162882),(455,p 0x32c96839144f1883162882),(1136,p 0x2a890838f34910830e1882)] ?_
  decide +kernel

theorem step1607 : Forces 13 101 6 [1,0,2,0,0,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step4573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4574⟩, True.intro⟩, step4575⟩, step4576⟩, step4577⟩, True.intro⟩, step4578⟩, step4579⟩, step4580⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
