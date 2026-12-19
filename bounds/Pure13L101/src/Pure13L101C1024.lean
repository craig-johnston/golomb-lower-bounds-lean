import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6873 : Forces 13 101 7 [1,0,3,0,4,0,0,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f1483162882),(1,p 0x1964c5249a688e628d1083122082),(1,p 0x19314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step6874 : Forces 13 101 7 [1,6,3,0,4,0,0,0,5,0,0,2] [] Required := by
  refine priced 10003 [(260,p 0xcb262926554c931478e41862083102),(209,p 0xcb262926554c831468c41852082902),(104,p 0xcb262925554c831468a41852082902),(417,p 0xcb2629255344731458a41852082902),(1145,p 0x64a52889e318c),(417,p 0x19294a1e318c)] ?_
  decide +kernel

theorem step6875 : Forces 13 101 7 [1,0,3,6,4,0,0,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149329a6418a1cc4162882),(1,p 0x6593149269a2398a18c4122082),(1,p 0xc98a51344f18c50e1882)] ?_
  decide +kernel

theorem step14853 : Forces 13 101 8 [1,0,3,0,4,6,0,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step14854 : Forces 13 101 8 [1,7,3,0,4,6,0,0,5,0,0,2] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step14855 : Forces 13 101 8 [1,0,3,7,4,6,0,0,5,0,0,2] [] Required := by
  refine collision 2 4 4 6 10 ?_
  decide +kernel

theorem step14856 : Forces 13 101 8 [1,0,3,0,4,6,7,0,5,0,0,2] [] Required := by
  refine priced 5001 [(274,p 0x659314932620e290614828f1c831e3882),(21,p 0x659314932520e250612828f1c831e3882),(56,p 0x659314910840d14830e1882),(309,p 0xcaa529221080e1882)] ?_
  decide +kernel

theorem step14857 : Forces 13 101 8 [1,0,3,0,4,6,0,7,5,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step14858 : Forces 13 101 8 [1,0,3,0,4,6,0,0,5,7,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step33774 : Forces 13 101 9 [1,0,3,0,4,6,0,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step33775 : Forces 13 101 9 [1,8,3,0,4,6,0,0,5,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33776 : Forces 13 101 9 [1,0,3,8,4,6,0,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step33777 : Forces 13 101 9 [1,0,3,0,4,6,8,0,5,0,7,2] [] Required := by
  refine priced 10003 [(472,p 0x19314932520e250612828f1c831a3082),(566,p 0xc98a493250710830b14830e1882),(377,p 0x64a524990838b10830e1882),(377,p 0x529421080e1882)] ?_
  decide +kernel

theorem step33778 : Forces 13 101 9 [1,0,3,0,4,6,0,8,5,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a41724e612728d1883162882),(1,p 0x19314918a41324e610728d1883162882),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step33779 : Forces 13 101 9 [1,0,3,0,4,6,0,0,5,8,7,2] [] Required := by
  refine priced 10006 [(556,p 0x65524e612728f1c831a3082),(1111,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step14859 : Forces 13 101 8 [1,0,3,0,4,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step33774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33775⟩, True.intro⟩, step33776⟩, True.intro⟩, True.intro⟩, step33777⟩, step33778⟩, True.intro⟩, step33779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6876 : Forces 13 101 7 [1,0,3,0,4,6,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step14853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14854⟩, True.intro⟩, step14855⟩, True.intro⟩, True.intro⟩, step14856⟩, step14857⟩, True.intro⟩, step14858⟩, step14859⟩, True.intro⟩
  decide +kernel

theorem step14860 : Forces 13 101 8 [1,0,3,0,4,0,6,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step72785 : Forces 13 101 10 [1,7,3,0,4,0,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step72786 : Forces 13 101 10 [1,7,3,9,4,0,6,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step72787 : Forces 13 101 10 [1,7,3,0,4,9,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x32c98a495290712830941478c41852082902),(313,p 0xcaa52924c841c2108),(1562,p 0x32a94a4884202108),(1250,p 0xc94a5084202108)] ?_
  decide +kernel

theorem step72788 : Forces 13 101 10 [1,7,3,0,4,0,6,9,5,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a48c520528e4c931478a41852082902),(1667,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step72789 : Forces 13 101 10 [1,7,3,0,4,0,6,0,5,9,0,2] [] Required := by
  refine priced 10002 [(147,p 0x3262d431692a520e4c831478c41852082902),(441,p 0x3262d431692a520e4c831468a41852082902),(736,p 0x3262d431692a4a0e3c731458a41842082102),(1029,p 0x62d621081a318a)] ?_
  decide +kernel

theorem step72790 : Forces 13 101 10 [1,7,3,0,4,0,6,0,5,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33780 : Forces 13 101 9 [1,7,3,0,4,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step72785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72786⟩, True.intro⟩, step72787⟩, True.intro⟩, step72788⟩, True.intro⟩, step72789⟩, step72790⟩, True.intro⟩
  decide +kernel

theorem step14861 : Forces 13 101 8 [1,7,3,0,4,0,6,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step33780
  decide +kernel

theorem step14862 : Forces 13 101 8 [1,0,3,7,4,0,6,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a499250726418a1cc4162882),(1,p 0x32c98a493250722398a18c4122082),(1,p 0x64c528990838f18c50e1882)] ?_
  decide +kernel

theorem step14863 : Forces 13 101 8 [1,0,3,0,4,7,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(429,p 0x659314932620e290614828f1c831a3082),(285,p 0x65931492e520e250612828f1c831a3082),(715,p 0x65529490e1882)] ?_
  decide +kernel

theorem step14864 : Forces 13 101 8 [1,0,3,0,4,0,6,7,5,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step14865 : Forces 13 101 8 [1,0,3,0,4,0,6,0,5,7,0,2] [] Required := by
  refine priced 10002 [(357,p 0x64c5a862d264c41ca94628f1c831a3082),(179,p 0x64c5a862d254941c78e628b1483162882),(357,p 0x64c5a862d254941c78e628b14830e1882),(536,p 0x64c5a862d24c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step33781 : Forces 13 101 9 [1,0,3,0,4,0,6,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step33782 : Forces 13 101 9 [1,8,3,0,4,0,6,0,5,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33783 : Forces 13 101 9 [1,0,3,8,4,0,6,0,5,0,7,2] [] Required := by
  refine priced 10000 [(263,p 0x193149325a0e4c831439881cc3162882),(263,p 0xc98a493250726398a18c4122082),(263,p 0x64c52499283911cc5122082),(790,p 0x64b52499283911cc5122082)] ?_
  decide +kernel

theorem step33784 : Forces 13 101 9 [1,0,3,0,4,8,6,0,5,0,7,2] [] Required := by
  refine priced 10000 [(714,p 0x19314932520e250612828f1c83162882),(357,p 0x64c524992838b14830e1882),(715,p 0x294a0e1882)] ?_
  decide +kernel

theorem step33785 : Forces 13 101 9 [1,0,3,0,4,0,6,8,5,0,7,2] [] Required := by
  refine priced 10002 [(658,p 0x19314918a40c51c992628f1883162882),(263,p 0xc98a48b52098e628b1483122082),(395,p 0xe630910830e1882),(395,p 0x318c10840e1882)] ?_
  decide +kernel

theorem step33786 : Forces 13 101 9 [1,0,3,0,4,0,6,0,5,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step14866 : Forces 13 101 8 [1,0,3,0,4,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step33781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33782⟩, True.intro⟩, step33783⟩, True.intro⟩, step33784⟩, True.intro⟩, step33785⟩, True.intro⟩, step33786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6877 : Forces 13 101 7 [1,0,3,0,4,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step14860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14861⟩, True.intro⟩, step14862⟩, True.intro⟩, step14863⟩, True.intro⟩, step14864⟩, True.intro⟩, step14865⟩, step14866⟩, True.intro⟩
  decide +kernel

theorem step6878 : Forces 13 101 7 [1,0,3,0,4,0,0,6,5,0,0,2] [] Required := by
  refine priced 10002 [(645,p 0xcb2629231482a992628f1883162882),(323,p 0xcb2629231482a990628d1483162882),(322,p 0x32529418c60e1882)] ?_
  decide +kernel

theorem step6879 : Forces 13 101 7 [1,0,3,0,4,0,0,0,5,6,0,2] [] Required := by
  refine priced 10002 [(131,p 0xc98b50c5a4caea94628f1c831a3082),(185,p 0xc98b50c5a4caaa92628f1c831a3082),(703,p 0xc98b50c5a4aa678e628b1483122082),(453,p 0xc98b50c5a4aa278e628b10830e1882),(101,p 0x18b5933cf18c50e1882),(102,p 0x18b5913cd18c50e1882)] ?_
  decide +kernel

theorem step14867 : Forces 13 101 8 [1,0,3,0,4,0,0,0,5,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step14868 : Forces 13 101 8 [1,7,3,0,4,0,0,0,5,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step14869 : Forces 13 101 8 [1,0,3,7,4,0,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step72791 : Forces 13 101 10 [1,0,3,0,4,7,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step72792 : Forces 13 101 10 [1,9,3,0,4,7,0,0,5,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x19314932a92730939478e41862083102),(416,p 0x1931492e990730739468c41852082902),(2084,p 0x294a2239ce),(416,p 0xa52839ce)] ?_
  decide +kernel

theorem step72793 : Forces 13 101 10 [1,0,3,9,4,7,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step132383 : Forces 13 101 11 [1,0,3,0,4,7,9,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132384 : Forces 13 101 11 [1,10,3,0,4,7,9,0,5,0,6,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step132385 : Forces 13 101 11 [1,0,3,10,4,7,9,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132386 : Forces 13 101 11 [1,0,3,0,4,7,9,10,5,0,6,2] [] Required := by
  refine priced 40 [(4,p 0x19314918a40d1883162882),(1,p 0x1929490e1882)] ?_
  decide +kernel

theorem step132387 : Forces 13 101 11 [1,0,3,0,4,7,9,0,5,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step72794 : Forces 13 101 10 [1,0,3,0,4,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step132383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132384⟩, True.intro⟩, step132385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132386⟩, True.intro⟩, step132387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72795 : Forces 13 101 10 [1,0,3,0,4,7,0,9,5,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x19314918a41524e612728d1883162882),(526,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(263,p 0x52941ce70e1882),(263,p 0xe1882)] ?_
  decide +kernel

theorem step72796 : Forces 13 101 10 [1,0,3,0,4,7,0,0,5,9,6,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step33787 : Forces 13 101 9 [1,0,3,0,4,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step72791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72792⟩, True.intro⟩, step72793⟩, True.intro⟩, True.intro⟩, step72794⟩, step72795⟩, True.intro⟩, step72796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14870 : Forces 13 101 8 [1,0,3,0,4,7,0,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33787
  decide +kernel

theorem step72797 : Forces 13 101 10 [1,0,3,0,4,0,7,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step208871 : Forces 13 101 12 [1,9,3,0,4,0,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step208872 : Forces 13 101 12 [1,9,3,11,4,0,7,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417302 : Forces 13 101 15 [1,9,3,0,4,11,7,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417303 : Forces 13 101 15 [1,9,3,14,4,11,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step446337 : Forces 13 101 17 [1,9,3,0,4,11,7,14,5,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446338 : Forces 13 101 17 [1,9,3,16,4,11,7,14,5,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step446339 : Forces 13 101 17 [1,9,3,0,4,11,7,14,5,16,6,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step437963 : Forces 13 101 16 [1,9,3,0,4,11,7,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step446337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417304 : Forces 13 101 15 [1,9,3,0,4,11,7,14,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step437963
  decide +kernel

theorem step417305 : Forces 13 101 15 [1,9,3,0,4,11,7,0,5,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step375964 : Forces 13 101 14 [1,9,3,0,4,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step417302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417304⟩, True.intro⟩, step417305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301350 : Forces 13 101 13 [1,9,3,0,4,11,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step375964
  decide +kernel

theorem step208873 : Forces 13 101 12 [1,9,3,0,4,11,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301350
  decide +kernel

theorem step417306 : Forces 13 101 15 [1,9,3,0,4,0,7,11,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417307 : Forces 13 101 15 [1,9,3,14,4,0,7,11,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step417308 : Forces 13 101 15 [1,9,3,0,4,14,7,11,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step417309 : Forces 13 101 15 [1,9,3,0,4,0,7,11,5,14,6,2] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step375965 : Forces 13 101 14 [1,9,3,0,4,0,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step417306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417307⟩, True.intro⟩, step417308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301351 : Forces 13 101 13 [1,9,3,0,4,0,7,11,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step375965
  decide +kernel

theorem step208874 : Forces 13 101 12 [1,9,3,0,4,0,7,11,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301351
  decide +kernel

theorem step208875 : Forces 13 101 12 [1,9,3,0,4,0,7,0,5,11,6,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458841842082102),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step132388 : Forces 13 101 11 [1,9,3,0,4,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step208871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208872⟩, True.intro⟩, step208873⟩, True.intro⟩, step208874⟩, True.intro⟩, step208875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72798 : Forces 13 101 10 [1,9,3,0,4,0,7,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step132388
  decide +kernel

theorem step72799 : Forces 13 101 10 [1,0,3,9,4,0,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(682,p 0xc98a499250726418a1cc4162882),(227,p 0xc98a493250722398a18c4162882),(227,p 0xc98a493250722398a18c4122082),(228,p 0x64b524992838f1cc5122082)] ?_
  decide +kernel

theorem step132389 : Forces 13 101 11 [1,0,3,0,4,9,7,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132390 : Forces 13 101 11 [1,10,3,0,4,9,7,0,5,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step132391 : Forces 13 101 11 [1,0,3,10,4,9,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step132392 : Forces 13 101 11 [1,0,3,0,4,9,7,10,5,0,6,2] [] Required := by
  refine priced 40 [(4,p 0x19314918a40d1883162882),(1,p 0x1929490e1882)] ?_
  decide +kernel

theorem step132393 : Forces 13 101 11 [1,0,3,0,4,9,7,0,5,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step72800 : Forces 13 101 10 [1,0,3,0,4,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step132389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132390⟩, True.intro⟩, step132391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132392⟩, True.intro⟩, step132393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72801 : Forces 13 101 10 [1,0,3,0,4,0,7,9,5,0,6,2] [] Required := by
  refine priced 10002 [(811,p 0x19314918a40c51c992628f1883162882),(270,p 0xa52878e628b14830e1882)] ?_
  decide +kernel

theorem step72802 : Forces 13 101 10 [1,0,3,0,4,0,7,0,5,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step33788 : Forces 13 101 9 [1,0,3,0,4,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step72797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72798⟩, True.intro⟩, step72799⟩, True.intro⟩, step72800⟩, True.intro⟩, step72801⟩, True.intro⟩, step72802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14871 : Forces 13 101 8 [1,0,3,0,4,0,7,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33788
  decide +kernel

theorem step14872 : Forces 13 101 8 [1,0,3,0,4,0,0,7,5,0,6,2] [] Required := by
  refine priced 10000 [(588,p 0x32629231482e992628d1883162882),(392,p 0x326292314826990628d1883162882),(196,p 0x79a318a10840e1882),(197,p 0xf18c60e1882),(294,p 0xa1082)] ?_
  decide +kernel

theorem step14873 : Forces 13 101 8 [1,0,3,0,4,0,0,0,5,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x9a278c628b14830e1882),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step6880 : Forces 13 101 7 [1,0,3,0,4,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step14867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14868⟩, True.intro⟩, step14869⟩, True.intro⟩, step14870⟩, step14871⟩, step14872⟩, True.intro⟩, step14873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2803 : Forces 13 101 6 [1,0,3,0,4,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step6873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6874⟩, True.intro⟩, step6875⟩, True.intro⟩, step6876⟩, step6877⟩, step6878⟩, True.intro⟩, step6879⟩, step6880⟩, True.intro⟩
  decide +kernel

end Pure13L101
