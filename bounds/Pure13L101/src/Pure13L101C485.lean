import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6184 : Forces 13 101 7 [1,0,5,0,0,0,4,0,2,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f1483162882),(1,p 0x1964c52499283913cd1083122082),(1,p 0x19314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step28830 : Forces 13 101 9 [1,6,5,0,0,0,4,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step28831 : Forces 13 101 9 [1,6,5,8,0,0,4,0,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step61438 : Forces 13 101 10 [1,6,5,0,8,0,4,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step61439 : Forces 13 101 10 [1,6,5,9,8,0,4,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step61440 : Forces 13 101 10 [1,6,5,0,8,9,4,0,2,0,0,3] [] Required := by
  refine priced 9999 [(256,p 0x32c98a499310714830941478e41872083902),(513,p 0x32c98a495290712830941478c41852082902),(257,p 0xcae52924c941c2108),(1795,p 0x325294)] ?_
  decide +kernel

theorem step61441 : Forces 13 101 10 [1,6,5,0,8,0,4,9,2,0,0,3] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step61442 : Forces 13 101 10 [1,6,5,0,8,0,4,0,2,9,0,3] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step61443 : Forces 13 101 10 [1,6,5,0,8,0,4,0,2,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step28832 : Forces 13 101 9 [1,6,5,0,8,0,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61439⟩, True.intro⟩, step61440⟩, True.intro⟩, step61441⟩, True.intro⟩, step61442⟩, step61443⟩, True.intro⟩
  decide +kernel

theorem step28833 : Forces 13 101 9 [1,6,5,0,0,8,4,0,2,0,0,3] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step28834 : Forces 13 101 9 [1,6,5,0,0,0,4,8,2,0,0,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step28835 : Forces 13 101 9 [1,6,5,0,0,0,4,0,2,8,0,3] [] Required := by
  refine priced 10003 [(556,p 0x64c5a862d254a41c99e58a41842082102),(555,p 0x64c5a862d254941c79e58a41842082102),(556,p 0x64c5a862d254941c79e58841842082102),(555,p 0x6962108)] ?_
  decide +kernel

theorem step28836 : Forces 13 101 9 [1,6,5,0,0,0,4,0,2,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step13239 : Forces 13 101 8 [1,6,5,0,0,0,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28831⟩, step28832⟩, step28833⟩, True.intro⟩, step28834⟩, True.intro⟩, step28835⟩, step28836⟩, True.intro⟩
  decide +kernel

theorem step6185 : Forces 13 101 7 [1,6,5,0,0,0,4,0,2,0,0,3] [] Required := by
  refine advance 0 2 ?_ step13239
  decide +kernel

theorem step6186 : Forces 13 101 7 [1,0,5,6,0,0,4,0,2,0,0,3] [] Required := by
  refine priced 5003 [(46,p 0xcb2629264c41caa6494820a31e3882),(61,p 0xcb2629254a41c9a239481ca3162882),(252,p 0xcb2629254a41c99e314814a3162882),(61,p 0x6593149264a0e44f18a4122082),(252,p 0x6593149264a0e44f14a4122082),(11,p 0x6552949264a0e3cb14a4122082)] ?_
  decide +kernel

theorem step6187 : Forces 13 101 7 [1,0,5,0,6,0,4,0,2,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2629264a41c992628f1c83162882),(1,p 0xcb262924c941c78e628b14830e1882),(2,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step6188 : Forces 13 101 7 [1,0,5,0,0,6,4,0,2,0,0,3] [] Required := by
  refine priced 10005 [(164,p 0xcb2629264b41c520c4cf1c831a3082),(1018,p 0xcb262924c941c4a0c3cd1483122082),(36,p 0xcb262924c941c4a0c3cb10830e1882),(200,p 0xcb262924c941c4a0c3c910830e1882),(37,p 0xcb262924c941c420c3c910830e1882),(290,p 0x32529418a50e1882)] ?_
  decide +kernel

theorem step6189 : Forces 13 101 7 [1,0,5,0,0,0,4,6,2,0,0,3] [] Required := by
  refine priced 10000 [(153,p 0xcb26292314818a39955324831e3882),(204,p 0xcb26292314818a39344f1483162882),(204,p 0xcb26292314818a39344b1483162882),(204,p 0x659314918a41344b1483162882),(817,p 0xc94a50f2c910830e1882)] ?_
  decide +kernel

theorem step6190 : Forces 13 101 7 [1,0,5,0,0,0,4,0,2,6,0,3] [] Required := by
  refine priced 10002 [(196,p 0xc98b50c5a4c98839754f1c831e3882),(420,p 0xc98b50c5a4a9483913cd1483122082),(266,p 0xc98b50c5a4a94838f3cb1483122082),(421,p 0xc98b50c5a4992838f3cb1083122082),(224,p 0x3262d42d6922420e3cf10840e1882),(28,p 0xc96b50f1ca50e1882)] ?_
  decide +kernel

theorem step13240 : Forces 13 101 8 [1,0,5,0,0,0,4,0,2,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step13241 : Forces 13 101 8 [1,7,5,0,0,0,4,0,2,0,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c99e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step13242 : Forces 13 101 8 [1,0,5,7,0,0,4,0,2,0,6,3] [] Required := by
  refine priced 10000 [(169,p 0x32629264c41c9a639481ca31e3882),(170,p 0x32629264b41c9a239481ca3162882),(1017,p 0x3262924c941c89e294814a3122082),(127,p 0x264a0e18c60e1882)] ?_
  decide +kernel

theorem step28837 : Forces 13 101 9 [1,0,5,0,7,0,4,0,2,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step28838 : Forces 13 101 9 [1,8,5,0,7,0,4,0,2,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step28839 : Forces 13 101 9 [1,0,5,8,7,0,4,0,2,0,6,3] [] Required := by
  refine priced 10001 [(155,p 0x19314932620e54931439881cc3162882),(260,p 0x193149325a0e4c931439881cc3162882),(155,p 0x193149325a0e4c9314398818c3162882),(259,p 0xc98a49325071e398a1cc4162882),(52,p 0xc98a49325071e398a1cc40e1882),(259,p 0xc98a49325071e398a18c40e1882)] ?_
  decide +kernel

theorem step28840 : Forces 13 101 9 [1,0,5,0,7,8,4,0,2,0,6,3] [] Required := by
  refine priced 10004 [(556,p 0x193149325a0e290612828f1c831a3082),(69,p 0x64c524992838f1883162882),(486,p 0x64c524992838b10830e1882),(972,p 0xa1082)] ?_
  decide +kernel

theorem step28841 : Forces 13 101 9 [1,0,5,0,7,0,4,8,2,0,6,3] [] Required := by
  refine priced 10001 [(625,p 0x19314918a40a51c992628f1883162882),(417,p 0x64c52478e628b1483122082),(208,p 0x64c52478e628b10830e1882),(625,p 0x18c60a1082)] ?_
  decide +kernel

theorem step28842 : Forces 13 101 9 [1,0,5,0,7,0,4,0,2,8,6,3] [] Required := by
  refine priced 10001 [(625,p 0x64a41c992628f1883162882),(417,p 0x4c941c78e628b1483122082),(208,p 0x4c941c78e628b10830e1882),(625,p 0x18c60a1082)] ?_
  decide +kernel

theorem step13243 : Forces 13 101 8 [1,0,5,0,7,0,4,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step28837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28838⟩, True.intro⟩, step28839⟩, True.intro⟩, step28840⟩, True.intro⟩, step28841⟩, True.intro⟩, step28842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13244 : Forces 13 101 8 [1,0,5,0,0,7,4,0,2,0,6,3] [] Required := by
  refine priced 10000 [(174,p 0x32629264b41c520c4cf1c831a3082),(896,p 0x3262924c941c4a0c3cd1483122082),(398,p 0x3262924c941c420c3cb10830e1882),(49,p 0x172949264a0e3c910830e1882),(274,p 0x14a50e1882)] ?_
  decide +kernel

theorem step13245 : Forces 13 101 8 [1,0,5,0,0,0,4,7,2,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step13246 : Forces 13 101 8 [1,0,5,0,0,0,4,0,2,7,6,3] [] Required := by
  refine collision 8 10 10 12 9 ?_
  decide +kernel

theorem step6191 : Forces 13 101 7 [1,0,5,0,0,0,4,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step13240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13241⟩, True.intro⟩, step13242⟩, step13243⟩, step13244⟩, True.intro⟩, step13245⟩, True.intro⟩, step13246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2386 : Forces 13 101 6 [1,0,5,0,0,0,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step6184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6185⟩, True.intro⟩, step6186⟩, step6187⟩, step6188⟩, True.intro⟩, step6189⟩, True.intro⟩, step6190⟩, step6191⟩, True.intro⟩
  decide +kernel

theorem step2387 : Forces 13 101 6 [1,0,0,5,0,0,4,0,2,0,0,3] [] Required := by
  refine priced 16 [(1,p 0x1964c524a9483933c72905962882),(1,p 0x1964c524a9483933c72905922082),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step6192 : Forces 13 101 7 [1,0,0,0,5,0,4,0,2,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839320c51e5962882),(1,p 0x1964c52499283911cc51a4922082),(1,p 0x64c528990838f18c51638e1882)] ?_
  decide +kernel

theorem step28843 : Forces 13 101 9 [1,6,0,0,5,0,4,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step28844 : Forces 13 101 9 [1,6,8,0,5,0,4,0,2,0,0,3] [] Required := by
  refine priced 10001 [(667,p 0x65931492e520e4c931478c41852082902),(222,p 0x6593149264a0e3c731458a41842082102),(444,p 0x1964c524992838f1cc5162106)] ?_
  decide +kernel

theorem step28845 : Forces 13 101 9 [1,6,0,8,5,0,4,0,2,0,0,3] [] Required := by
  refine priced 10001 [(106,p 0x659314932620e54931441883c618830c2),(320,p 0x659314932520e4c831439882c518828c2),(319,p 0x65931492a520e4c731439882c518828c2),(319,p 0x65931492a4a0e4c731439882c518828c2),(319,p 0x1954a524318c)] ?_
  decide +kernel

theorem step28846 : Forces 13 101 9 [1,6,0,0,5,8,4,0,2,0,0,3] [] Required := by
  refine priced 9997 [(217,p 0x659314932620e31061482933c718838c2),(435,p 0x659314932520e290612828f3c618830c2),(652,p 0x1954a52418c6),(435,p 0x64a52818c6)] ?_
  decide +kernel

theorem step28847 : Forces 13 101 9 [1,6,0,0,5,0,4,8,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x659314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step28848 : Forces 13 101 9 [1,6,0,0,5,0,4,0,2,8,0,3] [] Required := by
  refine priced 10003 [(556,p 0x64c5a862d254a41c98e628f2c518828c2),(185,p 0x64c5a862d254941c78e628d24418820c2),(370,p 0x64c5a862d254941c78e628d24418818c2),(185,p 0x64c5a862d254941c78e628b24418818c2),(371,p 0x64c5a862d254941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step61444 : Forces 13 101 10 [1,6,0,0,5,0,4,0,2,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step114144 : Forces 13 101 11 [1,6,9,0,5,0,4,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step114145 : Forces 13 101 11 [1,6,9,10,5,0,4,0,2,0,8,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step114146 : Forces 13 101 11 [1,6,9,0,5,10,4,0,2,0,8,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step114147 : Forces 13 101 11 [1,6,9,0,5,0,4,10,2,0,8,3] [] Required := by
  refine collision 0 3 6 9 16 ?_
  decide +kernel

theorem step114148 : Forces 13 101 11 [1,6,9,0,5,0,4,0,2,10,8,3] [] Required := by
  refine priced 5 [(1,p 0xa92838f1cc5162906),(1,p 0x63182108)] ?_
  decide +kernel

theorem step61445 : Forces 13 101 10 [1,6,9,0,5,0,4,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step114144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114145⟩, True.intro⟩, step114146⟩, True.intro⟩, step114147⟩, True.intro⟩, step114148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61446 : Forces 13 101 10 [1,6,0,9,5,0,4,0,2,0,8,3] [] Required := by
  refine priced 16 [(1,p 0x1931492a520e4c731439882c518828c2),(1,p 0x1931492a520e4c731439882c418820c2)] ?_
  decide +kernel

theorem step61447 : Forces 13 101 10 [1,6,0,0,5,9,4,0,2,0,8,3] [] Required := by
  refine priced 10000 [(169,p 0x1931492e520e250612828f3c618830c2),(339,p 0x1931492e520e250612828f34518828c2),(170,p 0x1931492a520e250612828f34518828c2),(678,p 0x64c524992838b24318818c2)] ?_
  decide +kernel

theorem step61448 : Forces 13 101 10 [1,6,0,0,5,0,4,9,2,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step61449 : Forces 13 101 10 [1,6,0,0,5,0,4,0,2,9,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28849 : Forces 13 101 9 [1,6,0,0,5,0,4,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step61444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61445⟩, step61446⟩, True.intro⟩, step61447⟩, True.intro⟩, step61448⟩, True.intro⟩, step61449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13247 : Forces 13 101 8 [1,6,0,0,5,0,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28844⟩, step28845⟩, True.intro⟩, step28846⟩, True.intro⟩, step28847⟩, True.intro⟩, step28848⟩, step28849⟩, True.intro⟩
  decide +kernel

theorem step6193 : Forces 13 101 7 [1,6,0,0,5,0,4,0,2,0,0,3] [] Required := by
  refine advance 0 2 ?_ step13247
  decide +kernel

theorem step6194 : Forces 13 101 7 [1,0,6,0,5,0,4,0,2,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2629264a41c992628f1c83162882),(1,p 0xcb262924c941c78e628b14830e1882),(2,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step6195 : Forces 13 101 7 [1,0,0,6,5,0,4,0,2,0,0,3] [] Required := by
  refine priced 10004 [(755,p 0xcb2629264b41c99062873107962882),(236,p 0xcb262924c941c78e62873105922082),(47,p 0xcb262923c731438a1082)] ?_
  decide +kernel

theorem step6196 : Forces 13 101 7 [1,0,0,0,5,6,4,0,2,0,0,3] [] Required := by
  refine priced 10001 [(463,p 0xcb2629264c41c5a0c29052679e3882),(247,p 0x32c98a49325071a48e1882),(31,p 0x32c96a49325071648e1882),(92,p 0xcb25a9221081638e1882),(155,p 0x6592d491638e1882),(92,p 0x65529491238e1882),(926,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step6197 : Forces 13 101 7 [1,0,0,0,5,0,4,6,2,0,0,3] [] Required := by
  refine priced 10001 [(85,p 0xcb26292314818a39528c51e6962882),(257,p 0xcb26292314814a39324c51e6962882),(85,p 0xcb26292314814a39324c51e5962882),(513,p 0x659314918a41320c51e5962882),(86,p 0x659314918a41320c51648e1882)] ?_
  decide +kernel

theorem step6198 : Forces 13 101 7 [1,0,0,0,5,0,4,0,2,6,0,3] [] Required := by
  refine priced 10004 [(158,p 0xc98b50c5a4c98839528c51e79a3082),(17,p 0xc98b50c5a4c98839528c51e6962882),(158,p 0xc98b50c5a4c96839524c51e6962882),(403,p 0xc98b50c5a4a94838f1cc51e5962882),(367,p 0xc98b50c5a4a92838f1cc51648e1882),(368,p 0x3262d4316912840f1cc51638e1882),(429,p 0xa1082)] ?_
  decide +kernel

theorem step13248 : Forces 13 101 8 [1,0,0,0,5,0,4,0,2,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step114149 : Forces 13 101 11 [1,7,0,0,5,0,4,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step182130 : Forces 13 101 12 [1,7,10,0,5,0,4,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182131 : Forces 13 101 12 [1,7,10,11,5,0,4,0,2,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269839 : Forces 13 101 13 [1,7,10,0,5,11,4,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269840 : Forces 13 101 13 [1,7,10,12,5,11,4,0,2,0,6,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step269841 : Forces 13 101 13 [1,7,10,0,5,11,4,12,2,0,6,3] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step269842 : Forces 13 101 13 [1,7,10,0,5,11,4,0,2,12,6,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step182132 : Forces 13 101 12 [1,7,10,0,5,11,4,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269841⟩, True.intro⟩, step269842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182133 : Forces 13 101 12 [1,7,10,0,5,0,4,11,2,0,6,3] [] Required := by
  refine collision 1 3 6 9 17 ?_
  decide +kernel

theorem step182134 : Forces 13 101 12 [1,7,10,0,5,0,4,0,2,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step114150 : Forces 13 101 11 [1,7,10,0,5,0,4,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step182130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182131⟩, True.intro⟩, step182132⟩, True.intro⟩, step182133⟩, True.intro⟩, step182134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114151 : Forces 13 101 11 [1,7,0,10,5,0,4,0,2,0,6,3] [] Required := by
  refine priced 17 [(1,p 0x193149325a0e4c9314398834518828c2),(1,p 0x193149264a0e3c731439882c418820c2)] ?_
  decide +kernel

theorem step182135 : Forces 13 101 12 [1,7,0,0,5,10,4,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step182136 : Forces 13 101 12 [1,7,11,0,5,10,4,0,2,0,6,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step182137 : Forces 13 101 12 [1,7,0,11,5,10,4,0,2,0,6,3] [] Required := by
  refine priced 9997 [(270,p 0xc98a49931071483094144a083c718838c2),(541,p 0x3262924c941c420c2c418820c2),(540,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step182138 : Forces 13 101 12 [1,7,0,0,5,10,4,11,2,0,6,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step182139 : Forces 13 101 12 [1,7,0,0,5,10,4,0,2,11,6,3] [] Required := by
  refine collision 4 7 8 11 19 ?_
  decide +kernel

theorem step114152 : Forces 13 101 11 [1,7,0,0,5,10,4,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step182135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182136⟩, step182137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182138⟩, True.intro⟩, step182139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114153 : Forces 13 101 11 [1,7,0,0,5,0,4,10,2,0,6,3] [] Required := by
  refine priced 21 [(1,p 0x19314918a40b51c992628f34518828c2),(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step114154 : Forces 13 101 11 [1,7,0,0,5,0,4,0,2,10,6,3] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628b2c318818c2),(1,p 0x63182108)] ?_
  decide +kernel

theorem step61450 : Forces 13 101 10 [1,7,0,0,5,0,4,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step114149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114150⟩, step114151⟩, True.intro⟩, step114152⟩, True.intro⟩, step114153⟩, True.intro⟩, step114154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28850 : Forces 13 101 9 [1,7,0,0,5,0,4,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61450
  decide +kernel

theorem step13249 : Forces 13 101 8 [1,7,0,0,5,0,4,0,2,0,6,3] [] Required := by
  refine advance 0 2 ?_ step28850
  decide +kernel

theorem step13250 : Forces 13 101 8 [1,0,7,0,5,0,4,0,2,0,6,3] [] Required := by
  refine priced 10000 [(208,p 0x32629264a41c992628f1c831a3082),(417,p 0x32629264a41c992628f1883162882),(625,p 0x3262924c941c78e628b14830e1882),(1042,p 0xa1082)] ?_
  decide +kernel

theorem step13251 : Forces 13 101 8 [1,0,0,7,5,0,4,0,2,0,6,3] [] Required := by
  refine priced 10003 [(37,p 0x32629264c41ca92628931079e3882),(406,p 0x32629264c41c99262883105962882),(184,p 0x3262924c941c88e62873105962882),(591,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step13252 : Forces 13 101 8 [1,0,0,0,5,7,4,0,2,0,6,3] [] Required := by
  refine priced 4998 [(128,p 0x32629264c41c5a0c29052679e3882),(513,p 0x193149264a0e21061a58e1882),(513,p 0x38a1082)] ?_
  decide +kernel

theorem step13253 : Forces 13 101 8 [1,0,0,0,5,0,4,7,2,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step13254 : Forces 13 101 8 [1,0,0,0,5,0,4,0,2,7,6,3] [] Required := by
  refine collision 8 10 10 12 9 ?_
  decide +kernel

theorem step6199 : Forces 13 101 7 [1,0,0,0,5,0,4,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step13248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13249⟩, step13250⟩, step13251⟩, True.intro⟩, step13252⟩, True.intro⟩, step13253⟩, True.intro⟩, step13254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2388 : Forces 13 101 6 [1,0,0,0,5,0,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step6192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6193⟩, step6194⟩, step6195⟩, True.intro⟩, step6196⟩, True.intro⟩, step6197⟩, True.intro⟩, step6198⟩, step6199⟩, True.intro⟩
  decide +kernel

theorem step2389 : Forces 13 101 6 [1,0,0,0,0,5,4,0,2,0,0,3] [] Required := by
  refine priced 10002 [(588,p 0x1964c524a92838941889e5922082),(883,p 0x1964c524992838941879a4922082),(294,p 0x32a94a48729438a1082),(294,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step2390 : Forces 13 101 6 [1,0,0,0,0,0,4,5,2,0,0,3] [] Required := by
  refine priced 10004 [(415,p 0x1964c524629031472e99e6962882),(466,p 0xcb2629231482689e5962882),(103,p 0x316b2659248e1882),(234,p 0x316b1248e1882),(103,p 0x316b1238e1882)] ?_
  decide +kernel

theorem step2391 : Forces 13 101 6 [1,0,0,0,0,0,4,0,2,5,0,3] [] Required := by
  refine priced 10002 [(254,p 0x19316a18b49931072a99e7962882),(355,p 0x19316a18b49529072279e5922082),(76,p 0x19316a18b49529071e79e5922082),(356,p 0x19316a18b49325071e79a4922082),(456,p 0x19316a18b49325071e79648e1882),(77,p 0x3c529438e1882)] ?_
  decide +kernel

end Pure13L101
