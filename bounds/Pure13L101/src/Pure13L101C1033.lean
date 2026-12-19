import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33973 : Forces 13 101 9 [1,0,3,0,0,4,0,0,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step33974 : Forces 13 101 9 [1,8,3,0,0,4,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step33975 : Forces 13 101 9 [1,0,3,8,0,4,0,0,0,6,5,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step73055 : Forces 13 101 10 [1,0,3,0,8,4,0,0,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step73056 : Forces 13 101 10 [1,9,3,0,8,4,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73057 : Forces 13 101 10 [1,0,3,9,8,4,0,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step73058 : Forces 13 101 10 [1,0,3,0,8,4,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step132595 : Forces 13 101 11 [1,0,3,0,8,4,0,9,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132596 : Forces 13 101 11 [1,10,3,0,8,4,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step132597 : Forces 13 101 11 [1,0,3,10,8,4,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step132598 : Forces 13 101 11 [1,0,3,0,8,4,10,9,0,6,5,2] [] Required := by
  refine priced 10000 [(833,p 0xc94940b14830e1882),(1667,p 0xa92940b14830e1882)] ?_
  decide +kernel

theorem step132599 : Forces 13 101 11 [1,0,3,0,8,4,0,9,10,6,5,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73059 : Forces 13 101 10 [1,0,3,0,8,4,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step132595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132596⟩, True.intro⟩, step132597⟩, True.intro⟩, True.intro⟩, step132598⟩, True.intro⟩, step132599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73060 : Forces 13 101 10 [1,0,3,0,8,4,0,0,9,6,5,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step33976 : Forces 13 101 9 [1,0,3,0,8,4,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step73055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73056⟩, True.intro⟩, step73057⟩, True.intro⟩, True.intro⟩, step73058⟩, step73059⟩, step73060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33977 : Forces 13 101 9 [1,0,3,0,0,4,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(417,p 0x1964a41c4a0c44f1c83122082),(416,p 0x1954941c420c3cd1883122082),(417,p 0x1544841c420c3c910830e1882),(833,p 0xaa2420e34910830e1882)] ?_
  decide +kernel

theorem step73061 : Forces 13 101 10 [1,0,3,0,0,4,0,8,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step73062 : Forces 13 101 10 [1,9,3,0,0,4,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73063 : Forces 13 101 10 [1,0,3,9,0,4,0,8,0,6,5,2] [] Required := by
  refine priced 16 [(2,p 0xc94941320e61e314818a3122082),(1,p 0x1325282241cc18a50e1882)] ?_
  decide +kernel

theorem step73064 : Forces 13 101 10 [1,0,3,0,9,4,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step73065 : Forces 13 101 10 [1,0,3,0,0,4,9,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step73066 : Forces 13 101 10 [1,0,3,0,0,4,0,8,9,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step33978 : Forces 13 101 9 [1,0,3,0,0,4,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step73061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73062⟩, True.intro⟩, step73063⟩, step73064⟩, True.intro⟩, step73065⟩, True.intro⟩, step73066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33979 : Forces 13 101 9 [1,0,3,0,0,4,0,0,8,6,5,2] [] Required := by
  refine priced 9998 [(357,p 0xca649cc3cd1883122082),(714,p 0xaa641cc3cd18830e1882),(1250,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step15025 : Forces 13 101 8 [1,0,3,0,0,4,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step33973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33974⟩, True.intro⟩, step33975⟩, step33976⟩, True.intro⟩, step33977⟩, step33978⟩, step33979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6945 : Forces 13 101 7 [1,0,3,0,0,4,0,0,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step15025
  decide +kernel

theorem step2815 : Forces 13 101 6 [1,0,3,0,0,0,4,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f1483162882),(1,p 0x32cb299283913cd1083122082),(1,p 0xcb29a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step15026 : Forces 13 101 8 [1,5,3,0,0,0,4,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a278a41852082902),(1,p 0x196594c941c89e68841842082102),(1,p 0x196534c841c79a2908)] ?_
  decide +kernel

theorem step15027 : Forces 13 101 8 [1,5,3,7,0,0,4,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb299283913c52902946),(1,p 0x32caa99283913c52902946)] ?_
  decide +kernel

theorem step15028 : Forces 13 101 8 [1,5,3,0,7,0,4,0,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0xcb2caa4a0e44831468a41852082902),(1,p 0x6554c8420318c),(1,p 0x5d54c8420318c)] ?_
  decide +kernel

theorem step15029 : Forces 13 101 8 [1,5,3,0,0,7,4,0,0,0,0,2] [] Required := by
  refine priced 50 [(1,p 0xcb2caa520e25062278c41862083102),(4,p 0xcb2aa64a0e21061e58841842082102),(1,p 0xcb2aa6420e21061e58841842082102),(12,p 0x195532108162108),(5,p 0x154c8420294a),(5,p 0x2a4a52)] ?_
  decide +kernel

theorem step15030 : Forces 13 101 8 [1,5,3,0,0,0,4,7,0,0,0,2] [] Required := by
  refine priced 10000 [(217,p 0xcb2a94940949c89e58a41852082902),(1305,p 0xcb2a94940949c89e58841842082102),(217,p 0xcb2a92940949c89e58841842082102),(652,p 0x195494a47962108),(870,p 0x195494a4294a)] ?_
  decide +kernel

theorem step15031 : Forces 13 101 8 [1,5,3,0,0,0,4,0,7,0,0,2] [] Required := by
  refine priced 33 [(1,p 0xcb2629254a41c9a268a41852082902),(1,p 0xcb2629254941c89e58a41842082102),(3,p 0xcb25a924c941c89e58a41842082102),(2,p 0x32529421081e294a),(1,p 0x32529421081a294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step15032 : Forces 13 101 8 [1,5,3,0,0,0,4,0,0,7,0,2] [] Required := by
  refine priced 10002 [(714,p 0xc98b51954941c89e58a41842082102),(715,p 0xc98b5154c941c89e58a41842082102),(714,p 0x3262d455121071e6922106),(714,p 0x1321081a294a),(714,p 0x294a)] ?_
  decide +kernel

theorem step15033 : Forces 13 101 8 [1,5,3,0,0,0,4,0,0,0,7,2] [] Required := by
  refine collision 0 3 10 12 9 ?_
  decide +kernel

theorem step6946 : Forces 13 101 7 [1,5,3,0,0,0,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step15026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15027⟩, step15028⟩, step15029⟩, True.intro⟩, step15030⟩, step15031⟩, step15032⟩, step15033⟩, True.intro⟩
  decide +kernel

theorem step2816 : Forces 13 101 6 [1,5,3,0,0,0,4,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step6946
  decide +kernel

theorem step2817 : Forces 13 101 6 [1,0,3,5,0,0,4,0,0,0,0,2] [] Required := by
  refine priced 10004 [(96,p 0x1965964c41c9a6414820a31e3882),(85,p 0x1965964c41c9a2394818a3162882),(1053,p 0x196594c941c89e314814a3122082),(309,p 0x196554c941c896294814a3122082),(276,p 0x19294a22420e)] ?_
  decide +kernel

theorem step6947 : Forces 13 101 7 [1,0,3,0,5,0,4,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f1483162882),(1,p 0x196594c941c88e628d1083122082),(1,p 0x6594d321071e318a14840e1882)] ?_
  decide +kernel

theorem step33980 : Forces 13 101 9 [1,6,3,0,5,0,4,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step33981 : Forces 13 101 9 [1,6,3,8,5,0,4,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step33982 : Forces 13 101 9 [1,6,3,0,5,8,4,0,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x659659290714830941478e41872083902),(3,p 0x32aa64210)] ?_
  decide +kernel

theorem step33983 : Forces 13 101 9 [1,6,3,0,5,0,4,8,0,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x65964a4a0524e44831468a41852082902),(313,p 0x65954a4a04a4e44831458a41852082902),(312,p 0x65954a4a04a4e44831458a41842082102),(1875,p 0x195494a4318c)] ?_
  decide +kernel

theorem step209029 : Forces 13 101 12 [1,6,3,0,5,0,4,0,8,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step209030 : Forces 13 101 12 [1,6,3,11,5,0,4,0,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step209031 : Forces 13 101 12 [1,6,3,0,5,11,4,0,8,0,0,2] [] Required := by
  refine priced 10000 [(909,p 0x32c98a495290712830941478c41852082902),(455,p 0x19294a22420e)] ?_
  decide +kernel

theorem step209032 : Forces 13 101 12 [1,6,3,0,5,0,4,11,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step301397 : Forces 13 101 13 [1,6,3,0,5,0,4,0,8,11,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step301398 : Forces 13 101 13 [1,6,3,12,5,0,4,0,8,11,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step301399 : Forces 13 101 13 [1,6,3,0,5,12,4,0,8,11,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b495290712830841468c41852082902),(1,p 0xc5ac4210)] ?_
  decide +kernel

theorem step301400 : Forces 13 101 13 [1,6,3,0,5,0,4,12,8,11,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a862d24c831468a41852082902),(385,p 0x64c5a862d244831458a41852082902),(1538,p 0xc5ac318c)] ?_
  decide +kernel

theorem step376055 : Forces 13 101 14 [1,6,3,0,5,0,4,0,8,11,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step376056 : Forces 13 101 14 [1,6,3,13,5,0,4,0,8,11,12,2] [] Required := by
  refine collision 0 4 9 11 23 ?_
  decide +kernel

theorem step438064 : Forces 13 101 16 [1,6,3,0,5,13,4,0,8,11,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step438065 : Forces 13 101 16 [1,6,3,15,5,13,4,0,8,11,12,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step438066 : Forces 13 101 16 [1,6,3,0,5,13,4,15,8,11,12,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step417408 : Forces 13 101 15 [1,6,3,0,5,13,4,0,8,11,12,2] [] Required := by
  refine splitGap ?_ step438064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376057 : Forces 13 101 14 [1,6,3,0,5,13,4,0,8,11,12,2] [] Required := by
  refine advance 10 12 ?_ step417408
  decide +kernel

theorem step376058 : Forces 13 101 14 [1,6,3,0,5,0,4,13,8,11,12,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step301401 : Forces 13 101 13 [1,6,3,0,5,0,4,0,8,11,12,2] [] Required := by
  refine splitGap ?_ step376055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376056⟩, True.intro⟩, step376057⟩, True.intro⟩, step376058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209033 : Forces 13 101 12 [1,6,3,0,5,0,4,0,8,11,0,2] [] Required := by
  refine splitGap ?_ step301397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301398⟩, True.intro⟩, step301399⟩, True.intro⟩, step301400⟩, True.intro⟩, True.intro⟩, step301401⟩, True.intro⟩
  decide +kernel

theorem step301402 : Forces 13 101 13 [1,6,3,0,5,0,4,0,8,0,11,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step301403 : Forces 13 101 13 [1,6,3,12,5,0,4,0,8,0,11,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step301404 : Forces 13 101 13 [1,6,3,0,5,12,4,0,8,0,11,2] [] Required := by
  refine priced 11 [(1,p 0xc98a495290712830841478c41852082902),(2,p 0xa5284210),(1,p 0x5294)] ?_
  decide +kernel

theorem step301405 : Forces 13 101 13 [1,6,3,0,5,0,4,12,8,0,11,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48a520528e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step301406 : Forces 13 101 13 [1,6,3,0,5,0,4,0,8,12,11,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e44731458a41852082902),(2,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step209034 : Forces 13 101 12 [1,6,3,0,5,0,4,0,8,0,11,2] [] Required := by
  refine splitGap ?_ step301402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301403⟩, True.intro⟩, step301404⟩, True.intro⟩, step301405⟩, True.intro⟩, step301406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132600 : Forces 13 101 11 [1,6,3,0,5,0,4,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step209029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209030⟩, True.intro⟩, step209031⟩, True.intro⟩, step209032⟩, True.intro⟩, step209033⟩, step209034⟩, True.intro⟩
  decide +kernel

theorem step73067 : Forces 13 101 10 [1,6,3,0,5,0,4,0,8,0,0,2] [] Required := by
  refine advance 0 3 ?_ step132600
  decide +kernel

theorem step33984 : Forces 13 101 9 [1,6,3,0,5,0,4,0,8,0,0,2] [] Required := by
  refine advance 1 3 ?_ step73067
  decide +kernel

theorem step209035 : Forces 13 101 12 [1,6,3,0,5,0,4,0,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step209036 : Forces 13 101 12 [1,6,3,11,5,0,4,0,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step209037 : Forces 13 101 12 [1,6,3,0,5,11,4,0,0,8,0,2] [] Required := by
  refine priced 9998 [(833,p 0x3262d4655290712830841478e41852082902),(2500,p 0x316b264210)] ?_
  decide +kernel

theorem step209038 : Forces 13 101 12 [1,6,3,0,5,0,4,11,0,8,0,2] [] Required := by
  refine priced 10002 [(714,p 0x3262d464a4a0524e44831458a41852082902),(715,p 0x3262d45494a04a4e44731458a41842082102),(357,p 0x62d625291e318a),(1071,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step301407 : Forces 13 101 13 [1,6,3,0,5,0,4,0,11,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step301408 : Forces 13 101 13 [1,6,3,12,5,0,4,0,11,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step376059 : Forces 13 101 14 [1,6,3,0,5,12,4,0,11,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step376060 : Forces 13 101 14 [1,6,3,13,5,12,4,0,11,8,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step376061 : Forces 13 101 14 [1,6,3,0,5,12,4,13,11,8,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step376062 : Forces 13 101 14 [1,6,3,0,5,12,4,0,11,8,13,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step301409 : Forces 13 101 13 [1,6,3,0,5,12,4,0,11,8,0,2] [] Required := by
  refine splitGap ?_ step376059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376061⟩, True.intro⟩, True.intro⟩, step376062⟩, True.intro⟩
  decide +kernel

theorem step301410 : Forces 13 101 13 [1,6,3,0,5,0,4,12,11,8,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a862d24c831468a41852082902),(385,p 0x64c5a862d244831458a41852082902),(1538,p 0xc5ac318c)] ?_
  decide +kernel

theorem step376063 : Forces 13 101 14 [1,6,3,0,5,0,4,0,11,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step376064 : Forces 13 101 14 [1,6,3,13,5,0,4,0,11,8,12,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step376065 : Forces 13 101 14 [1,6,3,0,5,13,4,0,11,8,12,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step376066 : Forces 13 101 14 [1,6,3,0,5,0,4,13,11,8,12,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902),(3,p 0x318c)] ?_
  decide +kernel

theorem step301411 : Forces 13 101 13 [1,6,3,0,5,0,4,0,11,8,12,2] [] Required := by
  refine splitGap ?_ step376063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376064⟩, True.intro⟩, step376065⟩, True.intro⟩, step376066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209039 : Forces 13 101 12 [1,6,3,0,5,0,4,0,11,8,0,2] [] Required := by
  refine splitGap ?_ step301407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301408⟩, True.intro⟩, step301409⟩, True.intro⟩, step301410⟩, True.intro⟩, True.intro⟩, step301411⟩, True.intro⟩
  decide +kernel

theorem step209040 : Forces 13 101 12 [1,6,3,0,5,0,4,0,0,8,11,2] [] Required := by
  refine priced 10000 [(952,p 0xcaa520e44831468a41852082902),(477,p 0x2a890838f1cc5162106),(1428,p 0x4c8420318c)] ?_
  decide +kernel

theorem step132601 : Forces 13 101 11 [1,6,3,0,5,0,4,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step209035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209036⟩, True.intro⟩, step209037⟩, True.intro⟩, step209038⟩, step209039⟩, True.intro⟩, step209040⟩, True.intro⟩
  decide +kernel

theorem step73068 : Forces 13 101 10 [1,6,3,0,5,0,4,0,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step132601
  decide +kernel

theorem step33985 : Forces 13 101 9 [1,6,3,0,5,0,4,0,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step73068
  decide +kernel

theorem step33986 : Forces 13 101 9 [1,6,3,0,5,0,4,0,0,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step15034 : Forces 13 101 8 [1,6,3,0,5,0,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step33980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33981⟩, True.intro⟩, step33982⟩, True.intro⟩, step33983⟩, step33984⟩, step33985⟩, step33986⟩, True.intro⟩
  decide +kernel

theorem step6948 : Forces 13 101 7 [1,6,3,0,5,0,4,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step15034
  decide +kernel

theorem step6949 : Forces 13 101 7 [1,0,3,6,5,0,4,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659659250726418a1cc4162882),(1,p 0x659653250722398a18c4122082),(1,p 0x32ca6990838f18c50e1882)] ?_
  decide +kernel

theorem step6950 : Forces 13 101 7 [1,0,3,0,5,6,4,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step15035 : Forces 13 101 8 [1,0,3,0,5,0,4,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step15036 : Forces 13 101 8 [1,7,3,0,5,0,4,6,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step15037 : Forces 13 101 8 [1,0,3,7,5,0,4,6,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 10 ?_
  decide +kernel

theorem step15038 : Forces 13 101 8 [1,0,3,0,5,7,4,6,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step15039 : Forces 13 101 8 [1,0,3,0,5,0,4,6,7,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step33987 : Forces 13 101 9 [1,0,3,0,5,0,4,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step33988 : Forces 13 101 9 [1,8,3,0,5,0,4,6,0,7,0,2] [] Required := by
  refine priced 10001 [(625,p 0x3262d464a4a0524e44831468a41852082902),(313,p 0x3262d454a4a04a4e44831458a41852082902),(312,p 0x3262d454a4a04a4e44831458a41842082102),(1875,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step33989 : Forces 13 101 9 [1,0,3,8,5,0,4,6,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step33990 : Forces 13 101 9 [1,0,3,0,5,8,4,6,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33991 : Forces 13 101 9 [1,0,3,0,5,0,4,6,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step33992 : Forces 13 101 9 [1,0,3,0,5,0,4,6,0,7,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step15040 : Forces 13 101 8 [1,0,3,0,5,0,4,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step33987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33988⟩, True.intro⟩, step33989⟩, True.intro⟩, step33990⟩, True.intro⟩, True.intro⟩, step33991⟩, True.intro⟩, step33992⟩, True.intro⟩
  decide +kernel

theorem step33993 : Forces 13 101 9 [1,0,3,0,5,0,4,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step33994 : Forces 13 101 9 [1,8,3,0,5,0,4,6,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33995 : Forces 13 101 9 [1,0,3,8,5,0,4,6,0,0,7,2] [] Required := by
  refine priced 10002 [(175,p 0x1964c4a04a4e448314398818c3162882),(878,p 0x1964c4a04a4e448314318818c3162882),(175,p 0x194c94a04a4e448314318818c3162882)] ?_
  decide +kernel

theorem step33996 : Forces 13 101 9 [1,0,3,0,5,8,4,6,0,0,7,2] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e312612929120831a3082),(1000,p 0x653252812938b10830e1882),(334,p 0x32992940b10830e1882),(333,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step33997 : Forces 13 101 9 [1,0,3,0,5,0,4,6,8,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628d1883162882),(1,p 0x19314918a40a51c990628d1883162882),(1,p 0x18c60e1882)] ?_
  decide +kernel

theorem step209041 : Forces 13 101 12 [1,0,3,0,5,0,4,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step209042 : Forces 13 101 12 [1,11,3,0,5,0,4,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step209043 : Forces 13 101 12 [1,0,3,11,5,0,4,6,0,8,7,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e4c8314418820c3162882),(1,p 0x992940f18c50e1882),(1,p 0x25290e1882)] ?_
  decide +kernel

theorem step209044 : Forces 13 101 12 [1,0,3,0,5,11,4,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step209045 : Forces 13 101 12 [1,0,3,0,5,0,4,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step132602 : Forces 13 101 11 [1,0,3,0,5,0,4,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step209041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209042⟩, True.intro⟩, step209043⟩, True.intro⟩, step209044⟩, True.intro⟩, True.intro⟩, step209045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73069 : Forces 13 101 10 [1,0,3,0,5,0,4,6,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step132602
  decide +kernel

theorem step33998 : Forces 13 101 9 [1,0,3,0,5,0,4,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step73069
  decide +kernel

theorem step15041 : Forces 13 101 8 [1,0,3,0,5,0,4,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step33993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33994⟩, True.intro⟩, step33995⟩, True.intro⟩, step33996⟩, True.intro⟩, True.intro⟩, step33997⟩, step33998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6951 : Forces 13 101 7 [1,0,3,0,5,0,4,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step15035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15036⟩, True.intro⟩, step15037⟩, True.intro⟩, step15038⟩, True.intro⟩, True.intro⟩, step15039⟩, step15040⟩, step15041⟩, True.intro⟩
  decide +kernel

theorem step15042 : Forces 13 101 8 [1,0,3,0,5,0,4,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step73070 : Forces 13 101 10 [1,7,3,0,5,0,4,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step73071 : Forces 13 101 10 [1,7,3,9,5,0,4,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step73072 : Forces 13 101 10 [1,7,3,0,5,9,4,0,6,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x32c98a495290712830941478c41852082902),(313,p 0xcaa52924c841c2108),(1562,p 0x32a94a4884202108),(1250,p 0xc94a5084202108)] ?_
  decide +kernel

theorem step73073 : Forces 13 101 10 [1,7,3,0,5,0,4,9,6,0,0,2] [] Required := by
  refine priced 9998 [(45,p 0x32c98a48c520628e54a31478c41852082902),(319,p 0x32c98a48c520528e4c931468a41852082902),(454,p 0x32c98a48a520528e4c931468a41852082902),(318,p 0x32c98a48a520528e3c731458a41852082902),(1182,p 0xc5ac318c)] ?_
  decide +kernel

theorem step73074 : Forces 13 101 10 [1,7,3,0,5,0,4,0,6,9,0,2] [] Required := by
  refine priced 10001 [(213,p 0x3262d431692a520e4c831478c41852082902),(1276,p 0x3262d431692a4a0e44731458a41842082102),(426,p 0x62d621081e318a),(213,p 0xb5ac318c)] ?_
  decide +kernel

theorem step73075 : Forces 13 101 10 [1,7,3,0,5,0,4,0,6,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33999 : Forces 13 101 9 [1,7,3,0,5,0,4,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step73070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73071⟩, True.intro⟩, step73072⟩, True.intro⟩, step73073⟩, True.intro⟩, step73074⟩, step73075⟩, True.intro⟩
  decide +kernel

theorem step15043 : Forces 13 101 8 [1,7,3,0,5,0,4,0,6,0,0,2] [] Required := by
  refine advance 0 2 ?_ step33999
  decide +kernel

theorem step15044 : Forces 13 101 8 [1,0,3,7,5,0,4,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a499250726418a1cc4162882),(1,p 0x32c98a493250722398a18c4122082),(1,p 0x64c528990838f18c50e1882)] ?_
  decide +kernel

theorem step15045 : Forces 13 101 8 [1,0,3,0,5,7,4,0,6,0,0,2] [] Required := by
  refine priced 10001 [(429,p 0x659314932620e290614828f1c831a3082),(285,p 0x65931492e520e250612828f1c831a3082),(715,p 0x65529490e1882)] ?_
  decide +kernel

theorem step15046 : Forces 13 101 8 [1,0,3,0,5,0,4,7,6,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step15047 : Forces 13 101 8 [1,0,3,0,5,0,4,0,6,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step34000 : Forces 13 101 9 [1,0,3,0,5,0,4,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step34001 : Forces 13 101 9 [1,8,3,0,5,0,4,0,6,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34002 : Forces 13 101 9 [1,0,3,8,5,0,4,0,6,0,7,2] [] Required := by
  refine priced 10000 [(263,p 0x193149325a0e4c831439881cc3162882),(263,p 0xc98a493250726398a18c4122082),(263,p 0x64c52499283911cc5122082),(790,p 0x64b52499283911cc5122082)] ?_
  decide +kernel

theorem step34003 : Forces 13 101 9 [1,0,3,0,5,8,4,0,6,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x1931492e520e250612828f1c83162882),(1,p 0xc98a493250710830b14830e1882),(1,p 0x294a0e1882)] ?_
  decide +kernel

theorem step34004 : Forces 13 101 9 [1,0,3,0,5,0,4,8,6,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628d1883162882),(1,p 0x19314918a40a51c990628d1883162882),(1,p 0x18c60e1882)] ?_
  decide +kernel

theorem step34005 : Forces 13 101 9 [1,0,3,0,5,0,4,0,6,8,7,2] [] Required := by
  refine priced 10000 [(208,p 0x64a41c78e628d1883162882),(417,p 0x54941c78e628d14830e1882),(833,p 0x54941c78e628b14830e1882),(417,p 0x4c841c78e628b14830e1882),(417,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step15048 : Forces 13 101 8 [1,0,3,0,5,0,4,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step34000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34001⟩, True.intro⟩, step34002⟩, True.intro⟩, step34003⟩, True.intro⟩, step34004⟩, True.intro⟩, step34005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6952 : Forces 13 101 7 [1,0,3,0,5,0,4,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step15042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15043⟩, True.intro⟩, step15044⟩, True.intro⟩, step15045⟩, True.intro⟩, step15046⟩, True.intro⟩, step15047⟩, step15048⟩, True.intro⟩
  decide +kernel

theorem step15049 : Forces 13 101 8 [1,0,3,0,5,0,4,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step15050 : Forces 13 101 8 [1,7,3,0,5,0,4,0,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8caa520e44831458a41852082902),(1429,p 0x19316a2a990838f1cc5162106)] ?_
  decide +kernel

theorem step15051 : Forces 13 101 8 [1,0,3,7,5,0,4,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4659250726418a1cc4162882),(1,p 0x3262d4653250722398a18c4122082),(1,p 0x19316a26990838f18c50e1882)] ?_
  decide +kernel

theorem step15052 : Forces 13 101 8 [1,0,3,0,5,7,4,0,0,6,0,2] [] Required := by
  refine priced 10001 [(318,p 0x64c5a8cb2620e290614828f1c831e3882),(364,p 0x3262d4655250710830b14830e1882),(454,p 0x19316a2a990838b14830e1882),(182,p 0x19316a2a890838b14830e1882),(91,p 0x64c5a8aa2420e14840e1882),(364,p 0x64c5a89a2420e14840e1882),(91,p 0xc96b51321080e1882)] ?_
  decide +kernel

theorem step34006 : Forces 13 101 9 [1,0,3,0,5,0,4,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step34007 : Forces 13 101 9 [1,8,3,0,5,0,4,7,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step34008 : Forces 13 101 9 [1,0,3,8,5,0,4,7,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step34009 : Forces 13 101 9 [1,0,3,0,5,8,4,7,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34010 : Forces 13 101 9 [1,0,3,0,5,0,4,7,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step73076 : Forces 13 101 10 [1,0,3,0,5,0,4,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step73077 : Forces 13 101 10 [1,9,3,0,5,0,4,7,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73078 : Forces 13 101 10 [1,0,3,9,5,0,4,7,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step73079 : Forces 13 101 10 [1,0,3,0,5,9,4,7,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step73080 : Forces 13 101 10 [1,0,3,0,5,0,4,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step34011 : Forces 13 101 9 [1,0,3,0,5,0,4,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step73076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73077⟩, True.intro⟩, step73078⟩, True.intro⟩, step73079⟩, True.intro⟩, True.intro⟩, step73080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15053 : Forces 13 101 8 [1,0,3,0,5,0,4,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step34006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34007⟩, True.intro⟩, step34008⟩, True.intro⟩, step34009⟩, True.intro⟩, True.intro⟩, step34010⟩, True.intro⟩, step34011⟩, True.intro⟩
  decide +kernel

theorem step15054 : Forces 13 101 8 [1,0,3,0,5,0,4,0,7,6,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step34012 : Forces 13 101 9 [1,0,3,0,5,0,4,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step34013 : Forces 13 101 9 [1,8,3,0,5,0,4,0,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34014 : Forces 13 101 9 [1,0,3,8,5,0,4,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step34015 : Forces 13 101 9 [1,0,3,0,5,8,4,0,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step132603 : Forces 13 101 11 [1,0,3,0,5,0,4,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132604 : Forces 13 101 11 [1,10,3,0,5,0,4,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step132605 : Forces 13 101 11 [1,0,3,10,5,0,4,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step132606 : Forces 13 101 11 [1,0,3,0,5,10,4,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step132607 : Forces 13 101 11 [1,0,3,0,5,0,4,8,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73081 : Forces 13 101 10 [1,0,3,0,5,0,4,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step132603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132604⟩, True.intro⟩, step132605⟩, True.intro⟩, step132606⟩, True.intro⟩, True.intro⟩, step132607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34016 : Forces 13 101 9 [1,0,3,0,5,0,4,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step73081
  decide +kernel

theorem step34017 : Forces 13 101 9 [1,0,3,0,5,0,4,0,8,6,7,2] [] Required := by
  refine priced 10000 [(208,p 0x64a41c78e628d1883162882),(417,p 0x54941c78e628d14830e1882),(833,p 0x54941c78e628b14830e1882),(417,p 0x4c841c78e628b14830e1882),(417,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step15055 : Forces 13 101 8 [1,0,3,0,5,0,4,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step34012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34013⟩, True.intro⟩, step34014⟩, True.intro⟩, step34015⟩, True.intro⟩, step34016⟩, step34017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6953 : Forces 13 101 7 [1,0,3,0,5,0,4,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step15049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15050⟩, True.intro⟩, step15051⟩, True.intro⟩, step15052⟩, True.intro⟩, step15053⟩, step15054⟩, True.intro⟩, step15055⟩, True.intro⟩
  decide +kernel

end Pure13L101
