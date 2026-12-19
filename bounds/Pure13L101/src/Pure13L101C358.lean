import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2043 : Forces 13 101 6 [1,0,0,0,3,0,2,0,0,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c92839320c51e5962882),(1,p 0x32cb299283911cc51a4922082),(1,p 0x32ca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step12335 : Forces 13 101 8 [1,5,0,0,3,0,2,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step12336 : Forces 13 101 8 [1,5,7,0,3,0,2,0,0,0,0,4] [] Required := by
  refine priced 10001 [(455,p 0xcb2caa520e4c831478a41852082902),(454,p 0xcb2caa520e44831468a41852082902),(455,p 0xcb2aa64a0e3c73142908),(227,p 0xcb2aa2420e3c73142908)] ?_
  decide +kernel

theorem step12337 : Forces 13 101 8 [1,5,0,7,3,0,2,0,0,0,0,4] [] Required := by
  refine priced 10003 [(167,p 0xcb2cb2620e54931441883c718838c2),(333,p 0xcb2cb2520e4c831439882c518828c2),(167,p 0xcb2caa520e44831439882c518828c2),(333,p 0xcb2caa4a0e44831439882c518828c2),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step12338 : Forces 13 101 8 [1,5,0,0,3,7,2,0,0,0,0,4] [] Required := by
  refine priced 10002 [(494,p 0xcb2cb25a0e29061482913c718838c2),(247,p 0x32caa990838b1c318818c2),(370,p 0x32ca6990838b1c318818c2),(185,p 0xcb2990840b1c318818c2),(62,p 0x32aa642101c318818c2),(864,p 0xcaa4a52)] ?_
  decide +kernel

theorem step12339 : Forces 13 101 8 [1,5,0,0,3,0,2,7,0,0,0,4] [] Required := by
  refine priced 10001 [(714,p 0xcb2c98940b49c992629134518828c2),(143,p 0xcb2a92940949c890628d2c518828c2),(72,p 0x6594c94a0890628b1c318818c2),(1357,p 0x64a52818c6)] ?_
  decide +kernel

theorem step12340 : Forces 13 101 8 [1,5,0,0,3,0,2,0,7,0,0,4] [] Required := by
  refine priced 9998 [(769,p 0xcb2629254a41c990628f2c518828c2),(385,p 0xcb262924c941c78e628b24318818c2),(384,p 0xcb252924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step12341 : Forces 13 101 8 [1,5,0,0,3,0,2,0,0,7,0,4] [] Required := by
  refine priced 10003 [(385,p 0xc98b5195cb41c990628f2c518828c2),(384,p 0xc98b51954a41c890628f2c518828c2),(193,p 0xc98b51954a41c890628b2c418820c2),(576,p 0xc98b51544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step27004 : Forces 13 101 9 [1,5,0,0,3,0,2,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step58590 : Forces 13 101 10 [1,5,8,0,3,0,2,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step58591 : Forces 13 101 10 [1,5,8,9,3,0,2,0,0,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step58592 : Forces 13 101 10 [1,5,8,0,3,9,2,0,0,0,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58593 : Forces 13 101 10 [1,5,8,0,3,0,2,9,0,0,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step110914 : Forces 13 101 11 [1,5,8,0,3,0,2,0,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step110915 : Forces 13 101 11 [1,5,8,10,3,0,2,0,9,0,7,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step110916 : Forces 13 101 11 [1,5,8,0,3,10,2,0,9,0,7,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step110917 : Forces 13 101 11 [1,5,8,0,3,0,2,10,9,0,7,4] [] Required := by
  refine priced 9996 [(312,p 0xc98a48c520628e4c931478e41852082902),(313,p 0xc98a48c520628e4c931478a41852082902),(312,p 0xc98a48a520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step110918 : Forces 13 101 11 [1,5,8,0,3,0,2,0,9,10,7,4] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step58594 : Forces 13 101 10 [1,5,8,0,3,0,2,0,9,0,7,4] [] Required := by
  refine splitGap ?_ step110914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110915⟩, True.intro⟩, step110916⟩, True.intro⟩, step110917⟩, True.intro⟩, step110918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58595 : Forces 13 101 10 [1,5,8,0,3,0,2,0,0,9,7,4] [] Required := by
  refine priced 10 [(1,p 0xcaa520e44831458a41852082902),(1,p 0xaa2420e3c73142908)] ?_
  decide +kernel

theorem step27005 : Forces 13 101 9 [1,5,8,0,3,0,2,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step58590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58591⟩, True.intro⟩, step58592⟩, True.intro⟩, step58593⟩, step58594⟩, step58595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27006 : Forces 13 101 9 [1,5,0,8,3,0,2,0,0,0,7,4] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step27007 : Forces 13 101 9 [1,5,0,0,3,8,2,0,0,0,7,4] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step58596 : Forces 13 101 10 [1,5,0,0,3,0,2,8,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step58597 : Forces 13 101 10 [1,5,9,0,3,0,2,8,0,0,7,4] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831478a41852082902),(277,p 0x1964a4a0524e44831478a41852082902),(556,p 0x65525281293911cc5162106),(555,p 0x5294)] ?_
  decide +kernel

theorem step58598 : Forces 13 101 10 [1,5,0,9,3,0,2,8,0,0,7,4] [] Required := by
  refine priced 9999 [(476,p 0x1964b4a05a4e4c831441882c518828c2),(159,p 0x1964a4a0524e44831441882c518828c2),(317,p 0x1964a4a0524e44831439882c518828c2),(159,p 0x195ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step58599 : Forces 13 101 10 [1,5,0,0,3,9,2,8,0,0,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58600 : Forces 13 101 10 [1,5,0,0,3,0,2,8,9,0,7,4] [] Required := by
  refine priced 10001 [(79,p 0x19314918a40c51c99262912c518828c2),(768,p 0x19314916a40b51c99262912c518828c2),(79,p 0x19314916a40b51c990628b2c518828c2),(26,p 0xb52888e628b1c318818c2),(529,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step58601 : Forces 13 101 10 [1,5,0,0,3,0,2,8,0,9,7,4] [] Required := by
  refine priced 10000 [(417,p 0xc98940c49c992629134518828c2),(416,p 0xc96940a49c890628f2c518828c2),(417,p 0x94a478e628b1c318818c2),(833,p 0x18c6)] ?_
  decide +kernel

theorem step27008 : Forces 13 101 9 [1,5,0,0,3,0,2,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step58596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58597⟩, step58598⟩, True.intro⟩, step58599⟩, True.intro⟩, True.intro⟩, step58600⟩, step58601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58602 : Forces 13 101 10 [1,5,0,0,3,0,2,0,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step110919 : Forces 13 101 11 [1,5,9,0,3,0,2,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step110920 : Forces 13 101 11 [1,5,9,10,3,0,2,0,8,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step110921 : Forces 13 101 11 [1,5,9,0,3,10,2,0,8,0,7,4] [] Required := by
  refine collision 0 3 4 7 15 ?_
  decide +kernel

theorem step110922 : Forces 13 101 11 [1,5,9,0,3,0,2,10,8,0,7,4] [] Required := by
  refine priced 9996 [(312,p 0xc98a48c520628e4c931478e41852082902),(313,p 0xc98a48c520628e4c931478a41852082902),(312,p 0xc98a48a520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step110923 : Forces 13 101 11 [1,5,9,0,3,0,2,0,8,10,7,4] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step58603 : Forces 13 101 10 [1,5,9,0,3,0,2,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step110919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110920⟩, True.intro⟩, step110921⟩, True.intro⟩, step110922⟩, True.intro⟩, step110923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58604 : Forces 13 101 10 [1,5,0,9,3,0,2,0,8,0,7,4] [] Required := by
  refine priced 9996 [(121,p 0x19314932620e64a31449883c718838c2),(303,p 0x1931492e5a0e4c831439882c518828c2),(606,p 0x1931492a520e44731439882c518828c2),(182,p 0xa528398c)] ?_
  decide +kernel

theorem step58605 : Forces 13 101 10 [1,5,0,0,3,9,2,0,8,0,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58606 : Forces 13 101 10 [1,5,0,0,3,0,2,9,8,0,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step58607 : Forces 13 101 10 [1,5,0,0,3,0,2,0,8,9,7,4] [] Required := by
  refine priced 50 [(1,p 0x64c41c992628f2c518828c2),(3,p 0x54a41c890628f2c518828c2),(2,p 0x4c941c78e628b24318818c2),(2,p 0x44841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step27009 : Forces 13 101 9 [1,5,0,0,3,0,2,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step58602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58603⟩, step58604⟩, True.intro⟩, step58605⟩, True.intro⟩, step58606⟩, True.intro⟩, step58607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27010 : Forces 13 101 9 [1,5,0,0,3,0,2,0,0,8,7,4] [] Required := by
  refine priced 10000 [(833,p 0x195cb41c890628f2c518828c2),(834,p 0x1544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step12342 : Forces 13 101 8 [1,5,0,0,3,0,2,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step27004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27005⟩, step27006⟩, True.intro⟩, step27007⟩, True.intro⟩, step27008⟩, step27009⟩, step27010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5456 : Forces 13 101 7 [1,5,0,0,3,0,2,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step12335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12336⟩, step12337⟩, True.intro⟩, step12338⟩, True.intro⟩, step12339⟩, step12340⟩, step12341⟩, step12342⟩, True.intro⟩
  decide +kernel

theorem step2044 : Forces 13 101 6 [1,5,0,0,3,0,2,0,0,0,0,4] [] Required := by
  refine advance 0 2 ?_ step5456
  decide +kernel

theorem step2045 : Forces 13 101 6 [1,0,5,0,3,0,2,0,0,0,0,4] [] Required := by
  refine priced 4 [(1,p 0x196554c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step2046 : Forces 13 101 6 [1,0,0,5,3,0,2,0,0,0,0,4] [] Required := by
  refine priced 9999 [(329,p 0x1965964a41c89062883106962882),(66,p 0x1965964941c89062883105962882),(263,p 0x1965964941c89062873105962882),(66,p 0x1965954941c89062873105962882),(197,p 0x1965954941c88e62873105962882),(197,p 0x196594c941c88e62873105922082),(724,p 0x32aa6421018c60a1082)] ?_
  decide +kernel

theorem step2047 : Forces 13 101 6 [1,0,0,0,3,5,2,0,0,0,0,4] [] Required := by
  refine priced 4998 [(128,p 0x1965964c41c5a0c29052279e3882),(385,p 0xcb2ca64a0e21061a4922082),(256,p 0x6594d321071638e1882)] ?_
  decide +kernel

theorem step2048 : Forces 13 101 6 [1,0,0,0,3,0,2,5,0,0,0,4] [] Required := by
  refine priced 9998 [(238,p 0x19659312818939324c52289e3882),(476,p 0x19659312818939324c5226962882),(1429,p 0x64a52838a1082)] ?_
  decide +kernel

theorem step2049 : Forces 13 101 6 [1,0,0,0,3,0,2,0,5,0,0,4] [] Required := by
  refine priced 9996 [(169,p 0x1964c524c98839528c52279e3882),(113,p 0x1964c524c98839324c51e6962882),(339,p 0x1964c524b94839320c51e6962882),(537,p 0x1964c524992838f1cc51658e1882),(254,p 0xb5ac38a1082),(848,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step2050 : Forces 13 101 6 [1,0,0,0,3,0,2,0,0,5,0,4] [] Required := by
  refine priced 10001 [(278,p 0x19316a32c98839120c51e5962882),(555,p 0x19316a32b94839120c51e5962882),(834,p 0x19316a2a890838f1cc51638e1882)] ?_
  decide +kernel

theorem step5457 : Forces 13 101 7 [1,0,0,0,3,0,2,0,0,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step27011 : Forces 13 101 9 [1,6,0,0,3,0,2,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step110924 : Forces 13 101 11 [1,6,8,0,3,0,2,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step110925 : Forces 13 101 11 [1,6,8,10,3,0,2,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step110926 : Forces 13 101 11 [1,6,8,0,3,10,2,0,0,0,5,4] [] Required := by
  refine collision 0 3 4 7 15 ?_
  decide +kernel

theorem step178131 : Forces 13 101 12 [1,6,8,0,3,0,2,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step178132 : Forces 13 101 12 [1,6,8,11,3,0,2,10,0,0,5,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step178133 : Forces 13 101 12 [1,6,8,0,3,11,2,10,0,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step355822 : Forces 13 101 14 [1,6,8,0,3,0,2,10,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step355823 : Forces 13 101 14 [1,6,8,13,3,0,2,10,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step355824 : Forces 13 101 14 [1,6,8,0,3,13,2,10,11,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step355825 : Forces 13 101 14 [1,6,8,0,3,0,2,10,11,13,5,4] [] Required := by
  refine priced 10 [(1,p 0x4c931478a41852082902)] ?_
  decide +kernel

theorem step266076 : Forces 13 101 13 [1,6,8,0,3,0,2,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step355822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355823⟩, True.intro⟩, step355824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178134 : Forces 13 101 12 [1,6,8,0,3,0,2,10,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step266076
  decide +kernel

theorem step355826 : Forces 13 101 14 [1,6,8,0,3,0,2,10,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step355827 : Forces 13 101 14 [1,6,8,13,3,0,2,10,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step355828 : Forces 13 101 14 [1,6,8,0,3,13,2,10,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step449361 : Forces 13 101 18 [1,6,8,0,3,0,2,10,13,11,5,4] [17] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step449362 : Forces 13 101 18 [1,6,8,17,3,0,2,10,13,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step449363 : Forces 13 101 18 [1,6,8,0,3,17,2,10,13,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step444978 : Forces 13 101 17 [1,6,8,0,3,0,2,10,13,11,5,4] [] Required := by
  refine splitGap ?_ step449361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449362⟩, True.intro⟩, step449363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433572 : Forces 13 101 16 [1,6,8,0,3,0,2,10,13,11,5,4] [] Required := by
  refine advance 9 11 ?_ step444978
  decide +kernel

theorem step407313 : Forces 13 101 15 [1,6,8,0,3,0,2,10,13,11,5,4] [] Required := by
  refine advance 0 3 ?_ step433572
  decide +kernel

theorem step355829 : Forces 13 101 14 [1,6,8,0,3,0,2,10,13,11,5,4] [] Required := by
  refine advance 1 3 ?_ step407313
  decide +kernel

theorem step266077 : Forces 13 101 13 [1,6,8,0,3,0,2,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step355826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355827⟩, True.intro⟩, step355828⟩, True.intro⟩, True.intro⟩, step355829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178135 : Forces 13 101 12 [1,6,8,0,3,0,2,10,0,11,5,4] [] Required := by
  refine advance 6 8 ?_ step266077
  decide +kernel

theorem step110927 : Forces 13 101 11 [1,6,8,0,3,0,2,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step178131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178132⟩, True.intro⟩, step178133⟩, True.intro⟩, True.intro⟩, step178134⟩, step178135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178136 : Forces 13 101 12 [1,6,8,0,3,0,2,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178137 : Forces 13 101 12 [1,6,8,11,3,0,2,0,10,0,5,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step178138 : Forces 13 101 12 [1,6,8,0,3,11,2,0,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step266078 : Forces 13 101 13 [1,6,8,0,3,0,2,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step266079 : Forces 13 101 13 [1,6,8,12,3,0,2,11,10,0,5,4] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step266080 : Forces 13 101 13 [1,6,8,0,3,12,2,11,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step266081 : Forces 13 101 13 [1,6,8,0,3,0,2,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step178139 : Forces 13 101 12 [1,6,8,0,3,0,2,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step266078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266079⟩, True.intro⟩, step266080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178140 : Forces 13 101 12 [1,6,8,0,3,0,2,0,10,11,5,4] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step110928 : Forces 13 101 11 [1,6,8,0,3,0,2,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step178136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178137⟩, True.intro⟩, step178138⟩, True.intro⟩, step178139⟩, True.intro⟩, step178140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110929 : Forces 13 101 11 [1,6,8,0,3,0,2,0,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step58608 : Forces 13 101 10 [1,6,8,0,3,0,2,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step110924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110925⟩, True.intro⟩, step110926⟩, True.intro⟩, step110927⟩, step110928⟩, step110929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27012 : Forces 13 101 9 [1,6,8,0,3,0,2,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step58608
  decide +kernel

theorem step27013 : Forces 13 101 9 [1,6,0,8,3,0,2,0,0,0,5,4] [] Required := by
  refine priced 33 [(1,p 0x32caa520e4c831439882c518828c2),(2,p 0x32caa520e44831439882c518828c2),(1,p 0x32caa520e448314398824418820c2)] ?_
  decide +kernel

theorem step27014 : Forces 13 101 9 [1,6,0,0,3,8,2,0,0,0,5,4] [] Required := by
  refine priced 9995 [(481,p 0x32cb2620e29061282913c718838c2),(149,p 0x195d3250710830b1c318818c2),(740,p 0xcaa890838b1c318818c2),(37,p 0xaa689083891c318818c2)] ?_
  decide +kernel

theorem step27015 : Forces 13 101 9 [1,6,0,0,3,0,2,8,0,0,5,4] [] Required := by
  refine priced 9997 [(588,p 0x32c98940c49c99262913c518828c2),(196,p 0x32c94940a49c890628f2c518828c2),(196,p 0x6494a478e628b1c318818c2),(785,p 0xa52818c6),(392,p 0x18c6)] ?_
  decide +kernel

theorem step110930 : Forces 13 101 11 [1,6,0,0,3,0,2,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178141 : Forces 13 101 12 [1,6,10,0,3,0,2,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178142 : Forces 13 101 12 [1,6,10,11,3,0,2,0,8,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step178143 : Forces 13 101 12 [1,6,10,0,3,11,2,0,8,0,5,4] [] Required := by
  refine collision 1 3 4 7 16 ?_
  decide +kernel

theorem step178144 : Forces 13 101 12 [1,6,10,0,3,0,2,11,8,0,5,4] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e4c931478e41852082902),(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step178145 : Forces 13 101 12 [1,6,10,0,3,0,2,0,8,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step110931 : Forces 13 101 11 [1,6,10,0,3,0,2,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step178141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178142⟩, True.intro⟩, step178143⟩, True.intro⟩, step178144⟩, True.intro⟩, step178145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110932 : Forces 13 101 11 [1,6,0,10,3,0,2,0,8,0,5,4] [] Required := by
  refine priced 9998 [(115,p 0x19314932620e4c931441883c618830c2),(230,p 0x19314932620e4c9314418834518828c2),(689,p 0x1931492a4a0e44831439882c518828c2),(1035,p 0x5294)] ?_
  decide +kernel

theorem step110933 : Forces 13 101 11 [1,6,0,0,3,10,2,0,8,0,5,4] [] Required := by
  refine priced 10001 [(93,p 0x19314932620e2d061482933c718838c2),(370,p 0x19314932620e29061282913c718838c2),(278,p 0x64a524990838b1c318818c2),(463,p 0x64a524890838b1c318818c2),(277,p 0xc528890838b1c318818c2)] ?_
  decide +kernel

theorem step110934 : Forces 13 101 11 [1,6,0,0,3,0,2,10,8,0,5,4] [] Required := by
  refine priced 164 [(2,p 0x19314918a40c51c992629134518828c2),(10,p 0x19314918a40b51c992629134518828c2),(2,p 0x19314918a40b51c890628d2c518828c2),(1,p 0xc98a48b520890628b1c318818c2)] ?_
  decide +kernel

theorem step110935 : Forces 13 101 11 [1,6,0,0,3,0,2,0,8,10,5,4] [] Required := by
  refine priced 10000 [(588,p 0x5ca41c890628f2c518828c2),(588,p 0x4c941c78e628d24318818c2),(589,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step58609 : Forces 13 101 10 [1,6,0,0,3,0,2,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step110930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110931⟩, step110932⟩, True.intro⟩, step110933⟩, True.intro⟩, step110934⟩, True.intro⟩, step110935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27016 : Forces 13 101 9 [1,6,0,0,3,0,2,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step58609
  decide +kernel

theorem step27017 : Forces 13 101 9 [1,6,0,0,3,0,2,0,0,8,5,4] [] Required := by
  refine priced 10000 [(833,p 0x195cb41c890628f2c518828c2),(834,p 0x1544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step12343 : Forces 13 101 8 [1,6,0,0,3,0,2,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step27011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27012⟩, step27013⟩, True.intro⟩, step27014⟩, True.intro⟩, step27015⟩, step27016⟩, step27017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5458 : Forces 13 101 7 [1,6,0,0,3,0,2,0,0,0,5,4] [] Required := by
  refine advance 0 2 ?_ step12343
  decide +kernel

theorem step12344 : Forces 13 101 8 [1,0,6,0,3,0,2,0,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step110936 : Forces 13 101 11 [1,7,6,0,3,0,2,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step110937 : Forces 13 101 11 [1,7,6,10,3,0,2,0,0,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step110938 : Forces 13 101 11 [1,7,6,0,3,10,2,0,0,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step178146 : Forces 13 101 12 [1,7,6,0,3,0,2,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step178147 : Forces 13 101 12 [1,7,6,11,3,0,2,10,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step178148 : Forces 13 101 12 [1,7,6,0,3,11,2,10,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step178149 : Forces 13 101 12 [1,7,6,0,3,0,2,10,11,0,5,4] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e4c931478e41852082902),(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step433573 : Forces 13 101 16 [1,7,6,0,3,0,2,10,0,11,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step433574 : Forces 13 101 16 [1,7,6,15,3,0,2,10,0,11,5,4] [] Required := by
  refine priced 10 [(1,p 0x324a50252722398a),(1,p 0x2a4a50252722398a)] ?_
  decide +kernel

theorem step433575 : Forces 13 101 16 [1,7,6,0,3,15,2,10,0,11,5,4] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step449364 : Forces 13 101 18 [1,7,6,0,3,0,2,10,15,11,5,4] [17] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step449365 : Forces 13 101 18 [1,7,6,17,3,0,2,10,15,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step449366 : Forces 13 101 18 [1,7,6,0,3,17,2,10,15,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step444979 : Forces 13 101 17 [1,7,6,0,3,0,2,10,15,11,5,4] [] Required := by
  refine splitGap ?_ step449364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449365⟩, True.intro⟩, step449366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433576 : Forces 13 101 16 [1,7,6,0,3,0,2,10,15,11,5,4] [] Required := by
  refine advance 9 11 ?_ step444979
  decide +kernel

theorem step407314 : Forces 13 101 15 [1,7,6,0,3,0,2,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step433573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433574⟩, True.intro⟩, step433575⟩, True.intro⟩, True.intro⟩, step433576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355830 : Forces 13 101 14 [1,7,6,0,3,0,2,10,0,11,5,4] [] Required := by
  refine advance 0 3 ?_ step407314
  decide +kernel

theorem step266082 : Forces 13 101 13 [1,7,6,0,3,0,2,10,0,11,5,4] [] Required := by
  refine advance 1 3 ?_ step355830
  decide +kernel

theorem step178150 : Forces 13 101 12 [1,7,6,0,3,0,2,10,0,11,5,4] [] Required := by
  refine advance 6 8 ?_ step266082
  decide +kernel

theorem step110939 : Forces 13 101 11 [1,7,6,0,3,0,2,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step178146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178147⟩, True.intro⟩, step178148⟩, True.intro⟩, True.intro⟩, step178149⟩, step178150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178151 : Forces 13 101 12 [1,7,6,0,3,0,2,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178152 : Forces 13 101 12 [1,7,6,11,3,0,2,0,10,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step178153 : Forces 13 101 12 [1,7,6,0,3,11,2,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step178154 : Forces 13 101 12 [1,7,6,0,3,0,2,11,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step178155 : Forces 13 101 12 [1,7,6,0,3,0,2,0,10,11,5,4] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step110940 : Forces 13 101 11 [1,7,6,0,3,0,2,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step178151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178152⟩, True.intro⟩, step178153⟩, True.intro⟩, step178154⟩, True.intro⟩, step178155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178156 : Forces 13 101 12 [1,7,6,0,3,0,2,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step178157 : Forces 13 101 12 [1,7,6,11,3,0,2,0,0,10,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step178158 : Forces 13 101 12 [1,7,6,0,3,11,2,0,0,10,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step178159 : Forces 13 101 12 [1,7,6,0,3,0,2,11,0,10,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step178160 : Forces 13 101 12 [1,7,6,0,3,0,2,0,11,10,5,4] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step110941 : Forces 13 101 11 [1,7,6,0,3,0,2,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step178156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178157⟩, True.intro⟩, step178158⟩, True.intro⟩, step178159⟩, step178160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58610 : Forces 13 101 10 [1,7,6,0,3,0,2,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step110936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110937⟩, True.intro⟩, step110938⟩, True.intro⟩, step110939⟩, step110940⟩, step110941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27018 : Forces 13 101 9 [1,7,6,0,3,0,2,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step58610
  decide +kernel

theorem step12345 : Forces 13 101 8 [1,7,6,0,3,0,2,0,0,0,5,4] [] Required := by
  refine advance 0 2 ?_ step27018
  decide +kernel

theorem step12346 : Forces 13 101 8 [1,0,6,7,3,0,2,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step12347 : Forces 13 101 8 [1,0,6,0,3,7,2,0,0,0,5,4] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12348 : Forces 13 101 8 [1,0,6,0,3,0,2,7,0,0,5,4] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12349 : Forces 13 101 8 [1,0,6,0,3,0,2,0,7,0,5,4] [] Required := by
  refine priced 10000 [(312,p 0x32629264b41c992628f1c83162882),(313,p 0x3262925ca41c992628f1c83162882),(625,p 0x3262924c941c78e628b14830e1882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step12350 : Forces 13 101 8 [1,0,6,0,3,0,2,0,0,7,5,4] [] Required := by
  refine priced 10000 [(714,p 0x1964b41c890628f1483162882),(715,p 0x1544841c78e628b10830e1882),(357,p 0x55121071e398a14840e1882)] ?_
  decide +kernel

theorem step5459 : Forces 13 101 7 [1,0,6,0,3,0,2,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step12344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12345⟩, True.intro⟩, step12346⟩, True.intro⟩, step12347⟩, True.intro⟩, step12348⟩, step12349⟩, step12350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5460 : Forces 13 101 7 [1,0,0,6,3,0,2,0,0,0,5,4] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step5461 : Forces 13 101 7 [1,0,0,0,3,6,2,0,0,0,5,4] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step5462 : Forces 13 101 7 [1,0,0,0,3,0,2,6,0,0,5,4] [] Required := by
  refine priced 10004 [(667,p 0x659312818939324c5226962882),(333,p 0x32992940f1cc51658e1882),(333,p 0x18a50d18c51638a1082),(1334,p 0x38a1082)] ?_
  decide +kernel

theorem step5463 : Forces 13 101 7 [1,0,0,0,3,0,2,0,6,0,5,4] [] Required := by
  refine priced 10000 [(208,p 0x64c524c98839324c51e7962882),(417,p 0x64c524b94839324c51e7962882),(625,p 0x64c524992838f1cc51658e1882)] ?_
  decide +kernel

theorem step5464 : Forces 13 101 7 [1,0,0,0,3,0,2,0,0,6,5,4] [] Required := by
  refine priced 10000 [(833,p 0x32c94839120c51e5962882),(834,p 0x2a890838f1cc51638e1882)] ?_
  decide +kernel

theorem step2051 : Forces 13 101 6 [1,0,0,0,3,0,2,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step5457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5458⟩, step5459⟩, step5460⟩, True.intro⟩, step5461⟩, True.intro⟩, step5462⟩, step5463⟩, step5464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step633 : Forces 13 101 5 [1,0,0,0,3,0,2,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step2043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2044⟩, step2045⟩, step2046⟩, True.intro⟩, step2047⟩, True.intro⟩, step2048⟩, step2049⟩, step2050⟩, step2051⟩, True.intro⟩
  decide +kernel

theorem step130 : Forces 13 101 4 [1,0,0,0,0,3,2,0,0,0,0,0] [] Required := by
  refine priced 10002 [(247,p 0xcb2cb2c98838c4189a279e3882),(103,p 0xcb2cb2992838841879e4922082),(761,p 0xcb2cb2992838841879a4922082),(103,p 0xcb2caa990838841879a38e1882),(21,p 0xcb2caa990838841879238e1882),(61,p 0xcb2caa890838841879238e1882),(124,p 0xcb2ba6890838841879238e1882),(123,p 0x32c94a50842038a1082),(62,p 0xc98b58842038a1082),(123,p 0x19316b0a1082)] ?_
  decide +kernel

theorem step131 : Forces 13 101 4 [1,0,0,0,0,0,2,3,0,0,0,0] [] Required := by
  refine priced 10002 [(246,p 0xcb2cb262503127269a25962882),(529,p 0xcb2cb25a502d27268a25962882),(17,p 0xcb2ca64a502527227964922082),(106,p 0xcb2ca64a5025272279648e1882),(17,p 0xcb2ca64a5025272259648e1882),(317,p 0x1965925292259248e1882),(388,p 0x659294a1a59238e1882),(193,p 0x19316b0a1082)] ?_
  decide +kernel

end Pure13L101
