import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6971 : Forces 13 101 7 [1,0,3,0,0,0,4,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f1483162882),(1,p 0x1964c52499283913cd1083122082),(1,p 0x19314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step34035 : Forces 13 101 9 [1,6,3,0,0,0,4,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step34036 : Forces 13 101 9 [1,6,3,8,0,0,4,0,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step209074 : Forces 13 101 12 [1,6,3,0,8,0,4,0,5,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step209075 : Forces 13 101 12 [1,6,3,11,8,0,4,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step301426 : Forces 13 101 13 [1,6,3,0,8,11,4,0,5,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step301427 : Forces 13 101 13 [1,6,3,12,8,11,4,0,5,0,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step301428 : Forces 13 101 13 [1,6,3,0,8,11,4,12,5,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x6552949122106)] ?_
  decide +kernel

theorem step301429 : Forces 13 101 13 [1,6,3,0,8,11,4,0,5,12,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b495290712830841468c41852082902),(1,p 0xc5ac4210)] ?_
  decide +kernel

theorem step376076 : Forces 13 101 14 [1,6,3,0,8,11,4,0,5,0,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step376077 : Forces 13 101 14 [1,6,3,13,8,11,4,0,5,0,12,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step376078 : Forces 13 101 14 [1,6,3,0,8,11,4,13,5,0,12,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0x54a5242108)] ?_
  decide +kernel

theorem step446385 : Forces 13 101 17 [1,6,3,0,8,11,4,0,5,13,12,2] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step446386 : Forces 13 101 17 [1,6,3,16,8,11,4,0,5,13,12,2] [] Required := by
  refine collision 2 5 9 12 27 ?_
  decide +kernel

theorem step446387 : Forces 13 101 17 [1,6,3,0,8,11,4,16,5,13,12,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step438084 : Forces 13 101 16 [1,6,3,0,8,11,4,0,5,13,12,2] [] Required := by
  refine splitGap ?_ step446385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417424 : Forces 13 101 15 [1,6,3,0,8,11,4,0,5,13,12,2] [] Required := by
  refine advance 5 7 ?_ step438084
  decide +kernel

theorem step376079 : Forces 13 101 14 [1,6,3,0,8,11,4,0,5,13,12,2] [] Required := by
  refine advance 10 12 ?_ step417424
  decide +kernel

theorem step301430 : Forces 13 101 13 [1,6,3,0,8,11,4,0,5,0,12,2] [] Required := by
  refine splitGap ?_ step376076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376078⟩, True.intro⟩, step376079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209076 : Forces 13 101 12 [1,6,3,0,8,11,4,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step301426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301428⟩, True.intro⟩, step301429⟩, step301430⟩, True.intro⟩
  decide +kernel

theorem step209077 : Forces 13 101 12 [1,6,3,0,8,0,4,11,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step209078 : Forces 13 101 12 [1,6,3,0,8,0,4,0,5,11,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step301431 : Forces 13 101 13 [1,6,3,0,8,0,4,0,5,0,11,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step301432 : Forces 13 101 13 [1,6,3,12,8,0,4,0,5,0,11,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417425 : Forces 13 101 15 [1,6,3,0,8,12,4,0,5,0,11,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417426 : Forces 13 101 15 [1,6,3,14,8,12,4,0,5,0,11,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step438085 : Forces 13 101 16 [1,6,3,0,8,12,4,14,5,0,11,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438086 : Forces 13 101 16 [1,6,3,15,8,12,4,14,5,0,11,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step438087 : Forces 13 101 16 [1,6,3,0,8,12,4,14,5,15,11,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step417427 : Forces 13 101 15 [1,6,3,0,8,12,4,14,5,0,11,2] [] Required := by
  refine splitGap ?_ step438085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438088 : Forces 13 101 16 [1,6,3,0,8,12,4,0,5,14,11,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step438089 : Forces 13 101 16 [1,6,3,15,8,12,4,0,5,14,11,2] [] Required := by
  refine collision 0 4 9 11 25 ?_
  decide +kernel

theorem step438090 : Forces 13 101 16 [1,6,3,0,8,12,4,15,5,14,11,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step417428 : Forces 13 101 15 [1,6,3,0,8,12,4,0,5,14,11,2] [] Required := by
  refine splitGap ?_ step438088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376080 : Forces 13 101 14 [1,6,3,0,8,12,4,0,5,0,11,2] [] Required := by
  refine splitGap ?_ step417425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417427⟩, True.intro⟩, step417428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301433 : Forces 13 101 13 [1,6,3,0,8,12,4,0,5,0,11,2] [] Required := by
  refine advance 10 12 ?_ step376080
  decide +kernel

theorem step301434 : Forces 13 101 13 [1,6,3,0,8,0,4,12,5,0,11,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48a520528e4c831458a41852082902)] ?_
  decide +kernel

theorem step301435 : Forces 13 101 13 [1,6,3,0,8,0,4,0,5,12,11,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e44731458a41852082902),(2,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step209079 : Forces 13 101 12 [1,6,3,0,8,0,4,0,5,0,11,2] [] Required := by
  refine splitGap ?_ step301431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301432⟩, True.intro⟩, step301433⟩, True.intro⟩, step301434⟩, True.intro⟩, step301435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132634 : Forces 13 101 11 [1,6,3,0,8,0,4,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step209074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209075⟩, True.intro⟩, step209076⟩, True.intro⟩, step209077⟩, True.intro⟩, step209078⟩, step209079⟩, True.intro⟩
  decide +kernel

theorem step73104 : Forces 13 101 10 [1,6,3,0,8,0,4,0,5,0,0,2] [] Required := by
  refine advance 0 3 ?_ step132634
  decide +kernel

theorem step34037 : Forces 13 101 9 [1,6,3,0,8,0,4,0,5,0,0,2] [] Required := by
  refine advance 1 3 ?_ step73104
  decide +kernel

theorem step34038 : Forces 13 101 9 [1,6,3,0,0,8,4,0,5,0,0,2] [] Required := by
  refine priced 10000 [(185,p 0x659314932520e29062678e41862083102),(741,p 0x65931492a4a0e25061e68a41842082102),(185,p 0xcaa52924c841c6922106),(556,p 0xcaa529221081a2108),(1296,p 0x3252942108162108)] ?_
  decide +kernel

theorem step34039 : Forces 13 101 9 [1,6,3,0,0,0,4,8,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314914a40a51c99e58a41852082902),(1,p 0x64a52879a2108)] ?_
  decide +kernel

theorem step34040 : Forces 13 101 9 [1,6,3,0,0,0,4,0,5,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d254a41c89e68a41852082902),(833,p 0x64c5a862d254941c89e58841842082102),(417,p 0x64c5a862d254941c79e58841842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step34041 : Forces 13 101 9 [1,6,3,0,0,0,4,0,5,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step15098 : Forces 13 101 8 [1,6,3,0,0,0,4,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step34035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34036⟩, step34037⟩, step34038⟩, True.intro⟩, step34039⟩, True.intro⟩, step34040⟩, step34041⟩, True.intro⟩
  decide +kernel

theorem step6972 : Forces 13 101 7 [1,6,3,0,0,0,4,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step15098
  decide +kernel

theorem step6973 : Forces 13 101 7 [1,0,3,6,0,0,4,0,5,0,0,2] [] Required := by
  refine priced 10003 [(152,p 0xcb2629264a41c99e39481ca3162882),(303,p 0xcb2629254941c99e314814a3162882),(606,p 0xcb2629254941c99e314814a3122082),(303,p 0xcb262924c941c89e314814a3122082),(151,p 0xcaa52924c941c796294814a3122082)] ?_
  decide +kernel

theorem step15099 : Forces 13 101 8 [1,0,3,0,6,0,4,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step73105 : Forces 13 101 10 [1,7,3,0,6,0,4,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step73106 : Forces 13 101 10 [1,7,3,9,6,0,4,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step73107 : Forces 13 101 10 [1,7,3,0,6,9,4,0,5,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x32c98a495290712830941478c41852082902),(313,p 0xcaa52924c841c2108),(1562,p 0x32a94a4884202108),(1250,p 0xc94a5084202108)] ?_
  decide +kernel

theorem step73108 : Forces 13 101 10 [1,7,3,0,6,0,4,9,5,0,0,2] [] Required := by
  refine priced 9998 [(45,p 0x32c98a48c520628e54a31478c41852082902),(319,p 0x32c98a48c520528e4c931468a41852082902),(454,p 0x32c98a48a520528e4c931468a41852082902),(318,p 0x32c98a48a520528e3c731458a41852082902),(1182,p 0xc5ac318c)] ?_
  decide +kernel

theorem step73109 : Forces 13 101 10 [1,7,3,0,6,0,4,0,5,9,0,2] [] Required := by
  refine priced 10001 [(213,p 0x3262d431692a520e4c831478c41852082902),(1276,p 0x3262d431692a4a0e44731458a41842082102),(426,p 0x62d621081e318a),(213,p 0xb5ac318c)] ?_
  decide +kernel

theorem step73110 : Forces 13 101 10 [1,7,3,0,6,0,4,0,5,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step34042 : Forces 13 101 9 [1,7,3,0,6,0,4,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step73105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73106⟩, True.intro⟩, step73107⟩, True.intro⟩, step73108⟩, True.intro⟩, step73109⟩, step73110⟩, True.intro⟩
  decide +kernel

theorem step15100 : Forces 13 101 8 [1,7,3,0,6,0,4,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step34042
  decide +kernel

theorem step15101 : Forces 13 101 8 [1,0,3,7,6,0,4,0,5,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step15102 : Forces 13 101 8 [1,0,3,0,6,7,4,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step15103 : Forces 13 101 8 [1,0,3,0,6,0,4,7,5,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step15104 : Forces 13 101 8 [1,0,3,0,6,0,4,0,5,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step34043 : Forces 13 101 9 [1,0,3,0,6,0,4,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step34044 : Forces 13 101 9 [1,8,3,0,6,0,4,0,5,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34045 : Forces 13 101 9 [1,0,3,8,6,0,4,0,5,0,7,2] [] Required := by
  refine priced 10000 [(263,p 0x193149325a0e4c831439881cc3162882),(263,p 0xc98a493250726398a18c4122082),(263,p 0x64c52499283911cc5122082),(790,p 0x64b52499283911cc5122082)] ?_
  decide +kernel

theorem step132635 : Forces 13 101 11 [1,0,3,0,6,8,4,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132636 : Forces 13 101 11 [1,10,3,0,6,8,4,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step132637 : Forces 13 101 11 [1,0,3,10,6,8,4,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132638 : Forces 13 101 11 [1,0,3,0,6,8,4,10,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step132639 : Forces 13 101 11 [1,0,3,0,6,8,4,0,5,10,7,2] [] Required := by
  refine priced 10001 [(366,p 0x324a0e250610828d1883122082),(732,p 0xa90838d14830e1882),(243,p 0x990838d14830e1882),(732,p 0x990838b10830e1882),(244,p 0x25080e1882)] ?_
  decide +kernel

theorem step73111 : Forces 13 101 10 [1,0,3,0,6,8,4,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step132635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132636⟩, True.intro⟩, step132637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132638⟩, True.intro⟩, step132639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34046 : Forces 13 101 9 [1,0,3,0,6,8,4,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step73111
  decide +kernel

theorem step34047 : Forces 13 101 9 [1,0,3,0,6,0,4,8,5,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628d1883162882),(1,p 0x19314918a40a51c990628d1883162882),(1,p 0x18c60e1882)] ?_
  decide +kernel

theorem step34048 : Forces 13 101 9 [1,0,3,0,6,0,4,0,5,8,7,2] [] Required := by
  refine priced 10000 [(208,p 0x64a41c78e628d1883162882),(417,p 0x54941c78e628d14830e1882),(833,p 0x54941c78e628b14830e1882),(417,p 0x4c841c78e628b14830e1882),(417,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step15105 : Forces 13 101 8 [1,0,3,0,6,0,4,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step34043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34044⟩, True.intro⟩, step34045⟩, True.intro⟩, step34046⟩, True.intro⟩, step34047⟩, True.intro⟩, step34048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6974 : Forces 13 101 7 [1,0,3,0,6,0,4,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step15099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15100⟩, True.intro⟩, step15101⟩, True.intro⟩, step15102⟩, True.intro⟩, step15103⟩, True.intro⟩, step15104⟩, step15105⟩, True.intro⟩
  decide +kernel

theorem step15106 : Forces 13 101 8 [1,0,3,0,0,6,4,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step15107 : Forces 13 101 8 [1,7,3,0,0,6,4,0,5,0,0,2] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step15108 : Forces 13 101 8 [1,0,3,7,0,6,4,0,5,0,0,2] [] Required := by
  refine collision 2 4 5 7 10 ?_
  decide +kernel

theorem step15109 : Forces 13 101 8 [1,0,3,0,7,6,4,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step15110 : Forces 13 101 8 [1,0,3,0,0,6,4,7,5,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32c98a48c520528e44d1883162882),(222,p 0x1964c524629044d1883162882),(126,p 0x1964c5245a9044d1483162882),(159,p 0x1964b524529044b1483162882),(601,p 0x32629434910830e1882),(32,p 0x3262942c910830e1882),(31,p 0x32529414a50e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step15111 : Forces 13 101 8 [1,0,3,0,0,6,4,0,5,7,0,2] [] Required := by
  refine priced 100 [(4,p 0x64c5a862d254a41c4a0c44d1883122082),(7,p 0x64c5a862d254941c4a0c3cd1883122082),(5,p 0x3262d4316926420e3c910830e1882),(2,p 0x18b58d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34049 : Forces 13 101 9 [1,0,3,0,0,6,4,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step34050 : Forces 13 101 9 [1,8,3,0,0,6,4,0,5,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34051 : Forces 13 101 9 [1,0,3,8,0,6,4,0,5,0,7,2] [] Required := by
  refine priced 10001 [(278,p 0x1931492a4a0e25062239481ca3122082),(555,p 0x1931492a4a0e25061e314818a3122082),(445,p 0x193149264a0e21061e314814a3122082),(166,p 0x62944c841c420c18a5122082),(334,p 0x629444841c420c14a50e1882)] ?_
  decide +kernel

theorem step209080 : Forces 13 101 12 [1,0,3,0,8,6,4,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step209081 : Forces 13 101 12 [1,11,3,0,8,6,4,0,5,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step209082 : Forces 13 101 12 [1,0,3,11,8,6,4,0,5,0,7,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step209083 : Forces 13 101 12 [1,0,3,0,8,6,4,11,5,0,7,2] [] Required := by
  refine priced 10001 [(417,p 0x326292314814a38d1883122082),(833,p 0x19314914a40d1883122082)] ?_
  decide +kernel

theorem step209084 : Forces 13 101 12 [1,0,3,0,8,6,4,0,5,11,7,2] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step132640 : Forces 13 101 11 [1,0,3,0,8,6,4,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step209080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209081⟩, True.intro⟩, step209082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209083⟩, True.intro⟩, step209084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73112 : Forces 13 101 10 [1,0,3,0,8,6,4,0,5,0,7,2] [] Required := by
  refine advance 5 7 ?_ step132640
  decide +kernel

theorem step34052 : Forces 13 101 9 [1,0,3,0,8,6,4,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step73112
  decide +kernel

theorem step34053 : Forces 13 101 9 [1,0,3,0,0,6,4,8,5,0,7,2] [] Required := by
  refine priced 10002 [(658,p 0xc98a48c520628e4cf1883162882),(263,p 0x64c5245a903cb1483122082),(395,p 0x2c910830e1882),(395,p 0xb10840e1882)] ?_
  decide +kernel

theorem step34054 : Forces 13 101 9 [1,0,3,0,0,6,4,0,5,8,7,2] [] Required := by
  refine priced 10000 [(417,p 0x64a41c4a0c44f1c83122082),(416,p 0x54941c420c3cd1883122082),(417,p 0x44841c420c3c910830e1882),(833,p 0x22420e34910830e1882)] ?_
  decide +kernel

theorem step15112 : Forces 13 101 8 [1,0,3,0,0,6,4,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step34049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34050⟩, True.intro⟩, step34051⟩, step34052⟩, True.intro⟩, True.intro⟩, step34053⟩, True.intro⟩, step34054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6975 : Forces 13 101 7 [1,0,3,0,0,6,4,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step15106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15107⟩, True.intro⟩, step15108⟩, step15109⟩, True.intro⟩, True.intro⟩, step15110⟩, True.intro⟩, step15111⟩, step15112⟩, True.intro⟩
  decide +kernel

theorem step6976 : Forces 13 101 7 [1,0,3,0,0,0,4,6,5,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0xcb26292314818a3934cf1483162882),(139,p 0x659314918a41344f1483162882),(416,p 0x659314918a41344b1483162882),(556,p 0x18b5912c910830e1882)] ?_
  decide +kernel

theorem step6977 : Forces 13 101 7 [1,0,3,0,0,0,4,0,5,6,0,2] [] Required := by
  refine priced 10007 [(216,p 0xc98b50c5a4c98839554f1c831e3882),(603,p 0xc98b50c5a4a9483913cb1483122082),(345,p 0xc98b50c5a4990838f3cb1483122082),(431,p 0xc98b50b5a4990838f3c910830e1882)] ?_
  decide +kernel

theorem step15113 : Forces 13 101 8 [1,0,3,0,0,0,4,0,5,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step15114 : Forces 13 101 8 [1,7,3,0,0,0,4,0,5,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15115 : Forces 13 101 8 [1,0,3,7,0,0,4,0,5,0,6,2] [] Required := by
  refine priced 10002 [(231,p 0x32629264941c99e394818a3162882),(77,p 0x32629264941c99e314818a3162882),(230,p 0x3262925c941c99e314818a3162882),(308,p 0x32629254941c99e314814a3122082),(231,p 0x3262924c941c99e314814a3122082),(308,p 0x3262924c941c89a314814a3122082),(153,p 0x12840d14a50e1882)] ?_
  decide +kernel

theorem step73113 : Forces 13 101 10 [1,0,3,0,7,0,4,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209085 : Forces 13 101 12 [1,9,3,0,7,0,4,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209086 : Forces 13 101 12 [1,9,3,11,7,0,4,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417429 : Forces 13 101 15 [1,9,3,0,7,11,4,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417430 : Forces 13 101 15 [1,9,3,14,7,11,4,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step417431 : Forces 13 101 15 [1,9,3,0,7,11,4,14,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step417432 : Forces 13 101 15 [1,9,3,0,7,11,4,0,5,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step376081 : Forces 13 101 14 [1,9,3,0,7,11,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step417429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417431⟩, True.intro⟩, step417432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301436 : Forces 13 101 13 [1,9,3,0,7,11,4,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step376081
  decide +kernel

theorem step209087 : Forces 13 101 12 [1,9,3,0,7,11,4,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301436
  decide +kernel

theorem step417433 : Forces 13 101 15 [1,9,3,0,7,0,4,11,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417434 : Forces 13 101 15 [1,9,3,14,7,0,4,11,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19314922398a),(1,p 0x19294922398a)] ?_
  decide +kernel

theorem step449808 : Forces 13 101 18 [1,9,3,0,7,14,4,11,5,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449809 : Forces 13 101 18 [1,9,3,17,7,14,4,11,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step449810 : Forces 13 101 18 [1,9,3,0,7,14,4,11,5,17,6,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step446388 : Forces 13 101 17 [1,9,3,0,7,14,4,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step449808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438091 : Forces 13 101 16 [1,9,3,0,7,14,4,11,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step446388
  decide +kernel

theorem step417435 : Forces 13 101 15 [1,9,3,0,7,14,4,11,5,0,6,2] [] Required := by
  refine advance 6 8 ?_ step438091
  decide +kernel

theorem step417436 : Forces 13 101 15 [1,9,3,0,7,0,4,11,5,14,6,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step376082 : Forces 13 101 14 [1,9,3,0,7,0,4,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step417433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417434⟩, True.intro⟩, step417435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301437 : Forces 13 101 13 [1,9,3,0,7,0,4,11,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step376082
  decide +kernel

theorem step209088 : Forces 13 101 12 [1,9,3,0,7,0,4,11,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301437
  decide +kernel

theorem step209089 : Forces 13 101 12 [1,9,3,0,7,0,4,0,5,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step132641 : Forces 13 101 11 [1,9,3,0,7,0,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step209085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209086⟩, True.intro⟩, step209087⟩, True.intro⟩, step209088⟩, True.intro⟩, step209089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73114 : Forces 13 101 10 [1,9,3,0,7,0,4,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step132641
  decide +kernel

theorem step73115 : Forces 13 101 10 [1,0,3,9,7,0,4,0,5,0,6,2] [] Required := by
  refine priced 10002 [(682,p 0xc98a499250726418a1cc4162882),(227,p 0xc98a493250722398a18c4162882),(227,p 0xc98a493250722398a18c4122082),(228,p 0x64b524992838f1cc5122082)] ?_
  decide +kernel

theorem step132642 : Forces 13 101 11 [1,0,3,0,7,9,4,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132643 : Forces 13 101 11 [1,10,3,0,7,9,4,0,5,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step132644 : Forces 13 101 11 [1,0,3,10,7,9,4,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step132645 : Forces 13 101 11 [1,0,3,0,7,9,4,10,5,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d1883122082)] ?_
  decide +kernel

theorem step132646 : Forces 13 101 11 [1,0,3,0,7,9,4,0,5,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step73116 : Forces 13 101 10 [1,0,3,0,7,9,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step132642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132643⟩, True.intro⟩, step132644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132645⟩, True.intro⟩, step132646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73117 : Forces 13 101 10 [1,0,3,0,7,0,4,9,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step73118 : Forces 13 101 10 [1,0,3,0,7,0,4,0,5,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34055 : Forces 13 101 9 [1,0,3,0,7,0,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step73113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73114⟩, True.intro⟩, step73115⟩, True.intro⟩, step73116⟩, True.intro⟩, step73117⟩, True.intro⟩, step73118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15116 : Forces 13 101 8 [1,0,3,0,7,0,4,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34055
  decide +kernel

theorem step73119 : Forces 13 101 10 [1,0,3,0,0,7,4,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step73120 : Forces 13 101 10 [1,9,3,0,0,7,4,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step73121 : Forces 13 101 10 [1,0,3,9,0,7,4,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step132647 : Forces 13 101 11 [1,0,3,0,9,7,4,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132648 : Forces 13 101 11 [1,10,3,0,9,7,4,0,5,0,6,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step132649 : Forces 13 101 11 [1,0,3,10,9,7,4,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132650 : Forces 13 101 11 [1,0,3,0,9,7,4,10,5,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d1883122082)] ?_
  decide +kernel

theorem step132651 : Forces 13 101 11 [1,0,3,0,9,7,4,0,5,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step73122 : Forces 13 101 10 [1,0,3,0,9,7,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step132647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132648⟩, True.intro⟩, step132649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132650⟩, True.intro⟩, step132651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73123 : Forces 13 101 10 [1,0,3,0,0,7,4,9,5,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x64c524529044d1883122082),(476,p 0x3262923cd1083122082),(477,p 0x3252923c910830e1882),(238,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step73124 : Forces 13 101 10 [1,0,3,0,0,7,4,0,5,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step34056 : Forces 13 101 9 [1,0,3,0,0,7,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step73119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73120⟩, True.intro⟩, step73121⟩, step73122⟩, True.intro⟩, True.intro⟩, step73123⟩, True.intro⟩, step73124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15117 : Forces 13 101 8 [1,0,3,0,0,7,4,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34056
  decide +kernel

theorem step15118 : Forces 13 101 8 [1,0,3,0,0,0,4,7,5,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x326292314818a3934cf1483162882),(166,p 0x326292314818a3934cf1483122082),(334,p 0x112c910830e1882),(333,p 0x3cb10840e1882),(500,p 0xb10840a1082)] ?_
  decide +kernel

theorem step15119 : Forces 13 101 8 [1,0,3,0,0,0,4,0,5,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step6978 : Forces 13 101 7 [1,0,3,0,0,0,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step15113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15114⟩, True.intro⟩, step15115⟩, step15116⟩, step15117⟩, True.intro⟩, step15118⟩, True.intro⟩, step15119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2821 : Forces 13 101 6 [1,0,3,0,0,0,4,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step6971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6972⟩, True.intro⟩, step6973⟩, step6974⟩, step6975⟩, True.intro⟩, step6976⟩, True.intro⟩, step6977⟩, step6978⟩, True.intro⟩
  decide +kernel

end Pure13L101
