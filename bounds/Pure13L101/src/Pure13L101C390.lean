import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12541 : Forces 13 101 8 [1,0,6,0,4,0,2,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step12542 : Forces 13 101 8 [1,7,6,0,4,0,2,0,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12543 : Forces 13 101 8 [1,0,6,7,4,0,2,0,0,0,5,3] [] Required := by
  refine priced 40 [(1,p 0x19659310726498a1cc4162882),(2,p 0x19655250722418a1cc4162882),(1,p 0xcb2992839120c5161882),(1,p 0xcaa992838f1cc50e1882),(1,p 0xcaa890838f1cc50e1882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step12544 : Forces 13 101 8 [1,0,6,0,4,7,2,0,0,0,5,3] [] Required := by
  refine priced 10000 [(357,p 0x32cb2620e29061282911c831e3882),(714,p 0x195d3250710830b14830e1882),(358,p 0xcaa890838b10830e1882),(357,p 0x1525290e1882)] ?_
  decide +kernel

theorem step12545 : Forces 13 101 8 [1,0,6,0,4,0,2,7,0,0,5,3] [] Required := by
  refine priced 10000 [(678,p 0x32c98940c49c99262911c83162882),(85,p 0x32a92940949c890628f1483162882),(84,p 0x194c94a0890628b14830e1882),(1272,p 0x294a0a1082),(508,p 0xa1082)] ?_
  decide +kernel

theorem step59245 : Forces 13 101 10 [1,0,6,0,4,0,2,0,7,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step179188 : Forces 13 101 12 [1,9,6,0,4,0,2,0,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179189 : Forces 13 101 12 [1,9,6,11,4,0,2,0,7,0,5,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step179190 : Forces 13 101 12 [1,9,6,0,4,11,2,0,7,0,5,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step179191 : Forces 13 101 12 [1,9,6,0,4,0,2,11,7,0,5,3] [] Required := by
  refine priced 10004 [(312,p 0xc98a48c520628e4c931478e41852082902),(313,p 0xc98a48c520628e4c931478a41852082902),(313,p 0xc98a48a520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step179192 : Forces 13 101 12 [1,9,6,0,4,0,2,0,7,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step111681 : Forces 13 101 11 [1,9,6,0,4,0,2,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step179188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179189⟩, True.intro⟩, step179190⟩, True.intro⟩, step179191⟩, True.intro⟩, step179192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59246 : Forces 13 101 10 [1,9,6,0,4,0,2,0,7,0,5,3] [] Required := by
  refine advance 0 2 ?_ step111681
  decide +kernel

theorem step59247 : Forces 13 101 10 [1,0,6,9,4,0,2,0,7,0,5,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step59248 : Forces 13 101 10 [1,0,6,0,4,9,2,0,7,0,5,3] [] Required := by
  refine priced 10002 [(313,p 0x193149325a0e250612828f1c83162882),(234,p 0x193149264a0e250610828f1c83162882),(859,p 0xc98a493250710830b14830e1882),(1094,p 0xa1082)] ?_
  decide +kernel

theorem step59249 : Forces 13 101 10 [1,0,6,0,4,0,2,9,7,0,5,3] [] Required := by
  refine priced 196 [(13,p 0x19314918a40c51c99262911c83162882),(3,p 0x19314918a40c51c990628b1483162882),(1,p 0x64a524890628b10830e1882)] ?_
  decide +kernel

theorem step59250 : Forces 13 101 10 [1,0,6,0,4,0,2,0,7,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27461 : Forces 13 101 9 [1,0,6,0,4,0,2,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step59245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59246⟩, True.intro⟩, step59247⟩, True.intro⟩, step59248⟩, True.intro⟩, step59249⟩, True.intro⟩, step59250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12546 : Forces 13 101 8 [1,0,6,0,4,0,2,0,7,0,5,3] [] Required := by
  refine advance 10 12 ?_ step27461
  decide +kernel

theorem step59251 : Forces 13 101 10 [1,0,6,0,4,0,2,0,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step59252 : Forces 13 101 10 [1,9,6,0,4,0,2,0,0,7,5,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step59253 : Forces 13 101 10 [1,0,6,9,4,0,2,0,0,7,5,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step59254 : Forces 13 101 10 [1,0,6,0,4,9,2,0,0,7,5,3] [] Required := by
  refine collision 4 7 9 12 15 ?_
  decide +kernel

theorem step59255 : Forces 13 101 10 [1,0,6,0,4,0,2,9,0,7,5,3] [] Required := by
  refine priced 10003 [(667,p 0xc98940c49c990628f1c83162882),(666,p 0xa4a478e628b10830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step59256 : Forces 13 101 10 [1,0,6,0,4,0,2,0,9,7,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27462 : Forces 13 101 9 [1,0,6,0,4,0,2,0,0,7,5,3] [] Required := by
  refine splitGap ?_ step59251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59252⟩, True.intro⟩, step59253⟩, True.intro⟩, step59254⟩, True.intro⟩, step59255⟩, step59256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12547 : Forces 13 101 8 [1,0,6,0,4,0,2,0,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step27462
  decide +kernel

theorem step5626 : Forces 13 101 7 [1,0,6,0,4,0,2,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step12541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12542⟩, True.intro⟩, step12543⟩, True.intro⟩, step12544⟩, True.intro⟩, step12545⟩, step12546⟩, step12547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5627 : Forces 13 101 7 [1,0,0,6,4,0,2,0,0,0,5,3] [] Required := by
  refine priced 10004 [(426,p 0x65964c41c99062883107962882),(425,p 0x65954941c89062873105962882),(213,p 0x6594c941c88e62873105922082),(319,p 0x2d4a0a1082)] ?_
  decide +kernel

theorem step5628 : Forces 13 101 7 [1,0,0,0,4,6,2,0,0,0,5,3] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step5629 : Forces 13 101 7 [1,0,0,0,4,0,2,6,0,0,5,3] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step12548 : Forces 13 101 8 [1,0,0,0,4,0,2,0,6,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step12549 : Forces 13 101 8 [1,7,0,0,4,0,2,0,6,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step59257 : Forces 13 101 10 [1,0,7,0,4,0,2,0,6,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step179193 : Forces 13 101 12 [1,9,7,0,4,0,2,0,6,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179194 : Forces 13 101 12 [1,9,7,11,4,0,2,0,6,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step179195 : Forces 13 101 12 [1,9,7,0,4,11,2,0,6,0,5,3] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step179196 : Forces 13 101 12 [1,9,7,0,4,0,2,11,6,0,5,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step179197 : Forces 13 101 12 [1,9,7,0,4,0,2,0,6,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step111682 : Forces 13 101 11 [1,9,7,0,4,0,2,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step179193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179194⟩, True.intro⟩, step179195⟩, True.intro⟩, step179196⟩, True.intro⟩, step179197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59258 : Forces 13 101 10 [1,9,7,0,4,0,2,0,6,0,5,3] [] Required := by
  refine advance 0 2 ?_ step111682
  decide +kernel

theorem step59259 : Forces 13 101 10 [1,0,7,9,4,0,2,0,6,0,5,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step59260 : Forces 13 101 10 [1,0,7,0,4,9,2,0,6,0,5,3] [] Required := by
  refine priced 10002 [(313,p 0x193149325a0e250612828f1c83162882),(234,p 0x193149264a0e250610828f1c83162882),(859,p 0xc98a493250710830b14830e1882),(1094,p 0xa1082)] ?_
  decide +kernel

theorem step59261 : Forces 13 101 10 [1,0,7,0,4,0,2,9,6,0,5,3] [] Required := by
  refine priced 196 [(13,p 0x19314918a40c51c99262911c83162882),(3,p 0x19314918a40c51c990628b1483162882),(1,p 0x64a524890628b10830e1882)] ?_
  decide +kernel

theorem step59262 : Forces 13 101 10 [1,0,7,0,4,0,2,0,6,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27463 : Forces 13 101 9 [1,0,7,0,4,0,2,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step59257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59258⟩, True.intro⟩, step59259⟩, True.intro⟩, step59260⟩, True.intro⟩, step59261⟩, True.intro⟩, step59262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12550 : Forces 13 101 8 [1,0,7,0,4,0,2,0,6,0,5,3] [] Required := by
  refine advance 10 12 ?_ step27463
  decide +kernel

theorem step12551 : Forces 13 101 8 [1,0,0,7,4,0,2,0,6,0,5,3] [] Required := by
  refine priced 10003 [(37,p 0x32629264c41ca92628931079e3882),(406,p 0x32629264c41c99262883105962882),(184,p 0x3262924c941c88e62873105962882),(591,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step12552 : Forces 13 101 8 [1,0,0,0,4,7,2,0,6,0,5,3] [] Required := by
  refine priced 10002 [(335,p 0x32629264c41c620c31052679e3882),(117,p 0x32629254941c4a0c25051e79e3882),(525,p 0xc98a49321071e38e1882),(1239,p 0x38a1082)] ?_
  decide +kernel

theorem step12553 : Forces 13 101 8 [1,0,0,0,4,0,2,7,6,0,5,3] [] Required := by
  refine priced 9999 [(667,p 0x326292314818a39324c5227962882),(166,p 0x326292314818a39324c5165962882),(1167,p 0x38a1082)] ?_
  decide +kernel

theorem step12554 : Forces 13 101 8 [1,0,0,0,4,0,2,0,6,7,5,3] [] Required := by
  refine priced 10002 [(387,p 0xc98839320c51e7962882),(331,p 0xa92838f1cc51e5922082),(111,p 0x990838f1cc51638e1882),(994,p 0x990838f18c51638e1882),(111,p 0xf18c51638a1082),(138,p 0x14840a1082)] ?_
  decide +kernel

theorem step5630 : Forces 13 101 7 [1,0,0,0,4,0,2,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step12548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12549⟩, step12550⟩, step12551⟩, True.intro⟩, step12552⟩, True.intro⟩, step12553⟩, True.intro⟩, step12554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12555 : Forces 13 101 8 [1,0,0,0,4,0,2,0,0,6,5,3] [7] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step12556 : Forces 13 101 8 [1,7,0,0,4,0,2,0,0,6,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12557 : Forces 13 101 8 [1,0,7,0,4,0,2,0,0,6,5,3] [] Required := by
  refine priced 10000 [(714,p 0x1964b41c890628f1483162882),(715,p 0x1544841c78e628b10830e1882),(357,p 0x55121071e398a14840e1882)] ?_
  decide +kernel

theorem step12558 : Forces 13 101 8 [1,0,0,7,4,0,2,0,0,6,5,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step12559 : Forces 13 101 8 [1,0,0,0,4,7,2,0,0,6,5,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step12560 : Forces 13 101 8 [1,0,0,0,4,0,2,7,0,6,5,3] [] Required := by
  refine priced 9998 [(714,p 0x19312818939324c5227962882),(238,p 0xf18c51638a1082),(1905,p 0x38a1082)] ?_
  decide +kernel

theorem step12561 : Forces 13 101 8 [1,0,0,0,4,0,2,0,7,6,5,3] [] Required := by
  refine priced 10002 [(387,p 0xc98839320c51e7962882),(331,p 0xa92838f1cc51e5922082),(111,p 0x990838f1cc51638e1882),(994,p 0x990838f18c51638e1882),(111,p 0xf18c51638a1082),(138,p 0x14840a1082)] ?_
  decide +kernel

theorem step5631 : Forces 13 101 7 [1,0,0,0,4,0,2,0,0,6,5,3] [] Required := by
  refine splitGap ?_ step12555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12556⟩, step12557⟩, step12558⟩, True.intro⟩, step12559⟩, True.intro⟩, step12560⟩, step12561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step669 : Forces 13 101 5 [1,0,0,0,0,4,2,0,0,0,0,3] [] Required := by
  refine priced 10001 [(741,p 0x32cb2992838941889e4922082),(463,p 0x32cb2992838841879a4922082),(92,p 0x32cae990838841879a4922082),(93,p 0x32cae990838841879a48e1882),(92,p 0x32caa990838841879a48e1882),(278,p 0x32caa990838841879248e1882),(93,p 0x32caa890838841879248e1882)] ?_
  decide +kernel

theorem step670 : Forces 13 101 5 [1,0,0,0,0,0,2,4,0,0,0,3] [] Required := by
  refine priced 20 [(1,p 0x32cb262503127268a25962882),(1,p 0x32caa4a502527227964922082),(1,p 0x32ca64a5025272279648e1882),(1,p 0x64a52859238a1082)] ?_
  decide +kernel

theorem step2135 : Forces 13 101 6 [1,0,0,0,0,0,2,0,4,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32c98a49925072689e5962882),(1,p 0x32c98a49325072279a4922082),(1,p 0xc98a51321071e69638e1882)] ?_
  decide +kernel

theorem step12562 : Forces 13 101 8 [1,5,0,0,0,0,2,0,4,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27464 : Forces 13 101 9 [1,5,7,0,0,0,2,0,4,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step27465 : Forces 13 101 9 [1,5,7,8,0,0,2,0,4,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step59263 : Forces 13 101 10 [1,5,7,0,8,0,2,0,4,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step59264 : Forces 13 101 10 [1,5,7,9,8,0,2,0,4,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step59265 : Forces 13 101 10 [1,5,7,0,8,9,2,0,4,0,0,3] [] Required := by
  refine priced 10000 [(435,p 0x32c98a499310716830a41488e41872083902),(217,p 0x32c98a495290712830941478e41852082902),(1087,p 0x325294),(652,p 0x2e5294)] ?_
  decide +kernel

theorem step59266 : Forces 13 101 10 [1,5,7,0,8,0,2,9,4,0,0,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step59267 : Forces 13 101 10 [1,5,7,0,8,0,2,0,4,9,0,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step59268 : Forces 13 101 10 [1,5,7,0,8,0,2,0,4,0,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step27466 : Forces 13 101 9 [1,5,7,0,8,0,2,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step59263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59264⟩, True.intro⟩, step59265⟩, True.intro⟩, step59266⟩, True.intro⟩, step59267⟩, step59268⟩, True.intro⟩
  decide +kernel

theorem step27467 : Forces 13 101 9 [1,5,7,0,0,8,2,0,4,0,0,3] [] Required := by
  refine priced 40 [(2,p 0x65931492a520e25062278a41852082902),(1,p 0x6593149264a0e25061e58841842082102),(1,p 0x6592d49264a0e25061e58841842082102),(1,p 0x6592d49264a0e21061e58841842082102),(1,p 0x6592949264a0e21061e58841842082102),(4,p 0x64a528294a)] ?_
  decide +kernel

theorem step27468 : Forces 13 101 9 [1,5,7,0,0,0,2,8,4,0,0,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step27469 : Forces 13 101 9 [1,5,7,0,0,0,2,0,4,8,0,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step59269 : Forces 13 101 10 [1,5,7,0,0,0,2,0,4,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step59270 : Forces 13 101 10 [1,5,7,9,0,0,2,0,4,0,8,3] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step111683 : Forces 13 101 11 [1,5,7,0,9,0,2,0,4,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step111684 : Forces 13 101 11 [1,5,7,10,9,0,2,0,4,0,8,3] [] Required := by
  refine priced 9999 [(117,p 0x19314932620e4c83143988),(156,p 0x1931492e520e4c83143988),(508,p 0x1931492a520e4c83143988),(156,p 0x1931492a520e4473143988),(313,p 0x193149264a0e3c73143988)] ?_
  decide +kernel

theorem step111685 : Forces 13 101 11 [1,5,7,0,9,10,2,0,4,0,8,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step111686 : Forces 13 101 11 [1,5,7,0,9,0,2,10,4,0,8,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step111687 : Forces 13 101 11 [1,5,7,0,9,0,2,0,4,10,8,3] [] Required := by
  refine priced 10001 [(769,p 0x2a520e44731458a41852082902),(769,p 0x992838f1cc5162106),(770,p 0x22420e3c73142908)] ?_
  decide +kernel

theorem step59271 : Forces 13 101 10 [1,5,7,0,9,0,2,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step111683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111684⟩, True.intro⟩, step111685⟩, True.intro⟩, step111686⟩, True.intro⟩, step111687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59272 : Forces 13 101 10 [1,5,7,0,0,9,2,0,4,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step59273 : Forces 13 101 10 [1,5,7,0,0,0,2,9,4,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59274 : Forces 13 101 10 [1,5,7,0,0,0,2,0,4,9,8,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step27470 : Forces 13 101 9 [1,5,7,0,0,0,2,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step59269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59270⟩, step59271⟩, step59272⟩, True.intro⟩, step59273⟩, True.intro⟩, step59274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12563 : Forces 13 101 8 [1,5,7,0,0,0,2,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step27464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27465⟩, step27466⟩, step27467⟩, True.intro⟩, step27468⟩, True.intro⟩, step27469⟩, step27470⟩, True.intro⟩
  decide +kernel

theorem step12564 : Forces 13 101 8 [1,5,0,7,0,0,2,0,4,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2629254a41c99e39482c518828c2),(1,p 0xcb2629254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step27471 : Forces 13 101 9 [1,5,0,0,7,0,2,0,4,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59275 : Forces 13 101 10 [1,5,8,0,7,0,2,0,4,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step59276 : Forces 13 101 10 [1,5,8,9,7,0,2,0,4,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step59277 : Forces 13 101 10 [1,5,8,0,7,9,2,0,4,0,0,3] [] Required := by
  refine priced 10000 [(435,p 0x32c98a499310716830a41488e41872083902),(217,p 0x32c98a495290712830941478e41852082902),(1087,p 0x325294),(652,p 0x2e5294)] ?_
  decide +kernel

theorem step59278 : Forces 13 101 10 [1,5,8,0,7,0,2,9,4,0,0,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step59279 : Forces 13 101 10 [1,5,8,0,7,0,2,0,4,9,0,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step111688 : Forces 13 101 11 [1,5,8,0,7,0,2,0,4,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step111689 : Forces 13 101 11 [1,5,8,10,7,0,2,0,4,0,9,3] [] Required := by
  refine priced 9999 [(117,p 0x19314932620e4c83143988),(156,p 0x1931492e520e4c83143988),(508,p 0x1931492a520e4c83143988),(156,p 0x1931492a520e4473143988),(313,p 0x193149264a0e3c73143988)] ?_
  decide +kernel

theorem step111690 : Forces 13 101 11 [1,5,8,0,7,10,2,0,4,0,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step111691 : Forces 13 101 11 [1,5,8,0,7,0,2,10,4,0,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step111692 : Forces 13 101 11 [1,5,8,0,7,0,2,0,4,10,9,3] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step59280 : Forces 13 101 10 [1,5,8,0,7,0,2,0,4,0,9,3] [] Required := by
  refine splitGap ?_ step111688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111689⟩, True.intro⟩, step111690⟩, True.intro⟩, step111691⟩, True.intro⟩, step111692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27472 : Forces 13 101 9 [1,5,8,0,7,0,2,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step59275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59276⟩, True.intro⟩, step59277⟩, True.intro⟩, step59278⟩, True.intro⟩, step59279⟩, step59280⟩, True.intro⟩
  decide +kernel

theorem step27473 : Forces 13 101 9 [1,5,0,8,7,0,2,0,4,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step27474 : Forces 13 101 9 [1,5,0,0,7,8,2,0,4,0,0,3] [] Required := by
  refine priced 9995 [(526,p 0x659314932620e29061482913c718838c2),(263,p 0x1964c524992838d24318818c2),(1053,p 0x64a52818c6)] ?_
  decide +kernel

theorem step27475 : Forces 13 101 9 [1,5,0,0,7,0,2,8,4,0,0,3] [] Required := by
  refine priced 10007 [(313,p 0x659314918a40c51ca94628f2c518828c2),(625,p 0x659314916a40a51c992628f2c518828c2),(1562,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step27476 : Forces 13 101 9 [1,5,0,0,7,0,2,0,4,8,0,3] [] Required := by
  refine priced 10002 [(417,p 0x64c5a862d254a41c990628f2c518828c2),(416,p 0x64c5a862d254a41c88e628f2c418820c2),(834,p 0x64c5a862d24c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59281 : Forces 13 101 10 [1,5,0,0,7,0,2,0,4,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111693 : Forces 13 101 11 [1,5,9,0,7,0,2,0,4,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step111694 : Forces 13 101 11 [1,5,9,10,7,0,2,0,4,0,8,3] [] Required := by
  refine priced 9999 [(117,p 0x19314932620e4c83143988),(156,p 0x1931492e520e4c83143988),(508,p 0x1931492a520e4c83143988),(156,p 0x1931492a520e4473143988),(313,p 0x193149264a0e3c73143988)] ?_
  decide +kernel

theorem step356730 : Forces 13 101 14 [1,5,9,0,7,10,2,0,4,0,8,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step356731 : Forces 13 101 14 [1,5,9,13,7,10,2,0,4,0,8,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step356732 : Forces 13 101 14 [1,5,9,0,7,10,2,13,4,0,8,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step356733 : Forces 13 101 14 [1,5,9,0,7,10,2,0,4,13,8,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step267080 : Forces 13 101 13 [1,5,9,0,7,10,2,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step356730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356732⟩, True.intro⟩, step356733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179198 : Forces 13 101 12 [1,5,9,0,7,10,2,0,4,0,8,3] [] Required := by
  refine advance 5 7 ?_ step267080
  decide +kernel

theorem step111695 : Forces 13 101 11 [1,5,9,0,7,10,2,0,4,0,8,3] [] Required := by
  refine advance 10 12 ?_ step179198
  decide +kernel

theorem step111696 : Forces 13 101 11 [1,5,9,0,7,0,2,10,4,0,8,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step111697 : Forces 13 101 11 [1,5,9,0,7,0,2,0,4,10,8,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step59282 : Forces 13 101 10 [1,5,9,0,7,0,2,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step111693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111694⟩, True.intro⟩, step111695⟩, True.intro⟩, step111696⟩, True.intro⟩, step111697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59283 : Forces 13 101 10 [1,5,0,9,7,0,2,0,4,0,8,3] [] Required := by
  refine priced 16 [(1,p 0x1931492a520e4c831439882c518828c2),(1,p 0x1931492a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step59284 : Forces 13 101 10 [1,5,0,0,7,9,2,0,4,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step59285 : Forces 13 101 10 [1,5,0,0,7,0,2,9,4,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59286 : Forces 13 101 10 [1,5,0,0,7,0,2,0,4,9,8,3] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c418820c2),(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step27477 : Forces 13 101 9 [1,5,0,0,7,0,2,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step59281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59282⟩, step59283⟩, True.intro⟩, step59284⟩, True.intro⟩, step59285⟩, True.intro⟩, step59286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12565 : Forces 13 101 8 [1,5,0,0,7,0,2,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step27471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27472⟩, step27473⟩, True.intro⟩, step27474⟩, True.intro⟩, step27475⟩, True.intro⟩, step27476⟩, step27477⟩, True.intro⟩
  decide +kernel

theorem step27478 : Forces 13 101 9 [1,5,0,0,0,7,2,0,4,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step27479 : Forces 13 101 9 [1,5,8,0,0,7,2,0,4,0,0,3] [] Required := by
  refine priced 9999 [(254,p 0x659314932620e29062678e41872083902),(424,p 0x6593149264a0e25061e68841842082102),(254,p 0x6593149264a0e25061e58841842082102),(424,p 0x6593149264a0e21061e58841842082102),(847,p 0xb5ac294a)] ?_
  decide +kernel

theorem step27480 : Forces 13 101 9 [1,5,0,8,0,7,2,0,4,0,0,3] [] Required := by
  refine priced 9997 [(270,p 0x6593149325a0e29062641483c618830c2),(271,p 0x65931492a4a0e25061e394824418820c2),(810,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step27481 : Forces 13 101 9 [1,5,0,0,8,7,2,0,4,0,0,3] [] Required := by
  refine priced 9995 [(526,p 0x659314932620e29061482913c718838c2),(263,p 0x1964c524992838d24318818c2),(1053,p 0x64a52818c6)] ?_
  decide +kernel

theorem step27482 : Forces 13 101 9 [1,5,0,0,0,7,2,8,4,0,0,3] [] Required := by
  refine priced 9999 [(86,p 0x659314918a40c51c628c65344818840c2),(29,p 0x659314918a40c51c628c4d344818840c2),(86,p 0x659314918a40c51c628c4cf3c718838c2),(891,p 0xcb262923cd24418820c2),(431,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step27483 : Forces 13 101 9 [1,5,0,0,0,7,2,0,4,8,0,3] [] Required := by
  refine priced 10000 [(870,p 0x64c5a862d254a41c4a0c3cf2c418820c2),(434,p 0x64c5a862d24c941c420c3cd24418820c2),(435,p 0x19316a22420e3c91c318818c2),(435,p 0xb5ac294a)] ?_
  decide +kernel

theorem step27484 : Forces 13 101 9 [1,5,0,0,0,7,2,0,4,0,8,3] [] Required := by
  refine priced 10001 [(263,p 0x32629254a41c4a0c44f2c418820c2),(790,p 0x3262924c941c4a0c3cf24418820c2),(263,p 0x3262924c941c4a0c3cd24418820c2),(263,p 0x3262924c941c420c3cb24318818c2),(789,p 0x529418c6)] ?_
  decide +kernel

theorem step12566 : Forces 13 101 8 [1,5,0,0,0,7,2,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step27478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27479⟩, step27480⟩, step27481⟩, True.intro⟩, True.intro⟩, step27482⟩, True.intro⟩, step27483⟩, step27484⟩, True.intro⟩
  decide +kernel

theorem step12567 : Forces 13 101 8 [1,5,0,0,0,0,2,7,4,0,0,3] [] Required := by
  refine priced 10003 [(194,p 0xcb26292314818a3954d13c518828c2),(583,p 0xcb26292314818a3934cf2c518828c2),(485,p 0xc94a5112c91c318818c2),(388,p 0x62d62c91c318818c2)] ?_
  decide +kernel

theorem step12568 : Forces 13 101 8 [1,5,0,0,0,0,2,0,4,7,0,3] [] Required := by
  refine priced 10002 [(417,p 0xc98b50c5a4a9483933cf2c518828c2),(139,p 0xc98b50c5a4a9483933cf2c418820c2),(277,p 0xc98b50c5a4a9483913cd2c418820c2),(278,p 0xc98b50c5a499283913cd24418820c2),(556,p 0xc98b50c5a4992838f3cb1c318818c2)] ?_
  decide +kernel

theorem step27485 : Forces 13 101 9 [1,5,0,0,0,0,2,0,4,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step59287 : Forces 13 101 10 [1,5,8,0,0,0,2,0,4,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step59288 : Forces 13 101 10 [1,5,8,9,0,0,2,0,4,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step179199 : Forces 13 101 12 [1,5,8,0,9,0,2,0,4,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179200 : Forces 13 101 12 [1,5,8,11,9,0,2,0,4,0,7,3] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step179201 : Forces 13 101 12 [1,5,8,0,9,11,2,0,4,0,7,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step179202 : Forces 13 101 12 [1,5,8,0,9,0,2,11,4,0,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step179203 : Forces 13 101 12 [1,5,8,0,9,0,2,0,4,11,7,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111698 : Forces 13 101 11 [1,5,8,0,9,0,2,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step179199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179200⟩, True.intro⟩, step179201⟩, True.intro⟩, step179202⟩, True.intro⟩, step179203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59289 : Forces 13 101 10 [1,5,8,0,9,0,2,0,4,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111698
  decide +kernel

theorem step59290 : Forces 13 101 10 [1,5,8,0,0,9,2,0,4,0,7,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e58841842082102),(1666,p 0x162108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step59291 : Forces 13 101 10 [1,5,8,0,0,0,2,9,4,0,7,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step59292 : Forces 13 101 10 [1,5,8,0,0,0,2,0,4,9,7,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step27486 : Forces 13 101 9 [1,5,8,0,0,0,2,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step59287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59288⟩, step59289⟩, step59290⟩, True.intro⟩, step59291⟩, True.intro⟩, step59292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27487 : Forces 13 101 9 [1,5,0,8,0,0,2,0,4,0,7,3] [] Required := by
  refine priced 16 [(1,p 0x32629254a41c99e39482c518828c2),(1,p 0x32629254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step59293 : Forces 13 101 10 [1,5,0,0,8,0,2,0,4,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179204 : Forces 13 101 12 [1,5,9,0,8,0,2,0,4,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179205 : Forces 13 101 12 [1,5,9,11,8,0,2,0,4,0,7,3] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step267081 : Forces 13 101 13 [1,5,9,0,8,11,2,0,4,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step267082 : Forces 13 101 13 [1,5,9,12,8,11,2,0,4,0,7,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step267083 : Forces 13 101 13 [1,5,9,0,8,11,2,12,4,0,7,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step267084 : Forces 13 101 13 [1,5,9,0,8,11,2,0,4,12,7,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step179206 : Forces 13 101 12 [1,5,9,0,8,11,2,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step267081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267083⟩, True.intro⟩, step267084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179207 : Forces 13 101 12 [1,5,9,0,8,0,2,11,4,0,7,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step179208 : Forces 13 101 12 [1,5,9,0,8,0,2,0,4,11,7,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step111699 : Forces 13 101 11 [1,5,9,0,8,0,2,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step179204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179205⟩, True.intro⟩, step179206⟩, True.intro⟩, step179207⟩, True.intro⟩, step179208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59294 : Forces 13 101 10 [1,5,9,0,8,0,2,0,4,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111699
  decide +kernel

theorem step179209 : Forces 13 101 12 [1,5,0,9,8,0,2,0,4,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179210 : Forces 13 101 12 [1,5,11,9,8,0,2,0,4,0,7,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step179211 : Forces 13 101 12 [1,5,0,9,8,11,2,0,4,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step179212 : Forces 13 101 12 [1,5,0,9,8,0,2,11,4,0,7,3] [] Required := by
  refine collision 3 5 6 9 17 ?_
  decide +kernel

theorem step179213 : Forces 13 101 12 [1,5,0,9,8,0,2,0,4,11,7,3] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step111700 : Forces 13 101 11 [1,5,0,9,8,0,2,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step179209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179210⟩, True.intro⟩, True.intro⟩, step179211⟩, True.intro⟩, step179212⟩, True.intro⟩, step179213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59295 : Forces 13 101 10 [1,5,0,9,8,0,2,0,4,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111700
  decide +kernel

theorem step267085 : Forces 13 101 13 [1,5,0,0,8,9,2,0,4,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step267086 : Forces 13 101 13 [1,5,12,0,8,9,2,0,4,0,7,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step356734 : Forces 13 101 14 [1,5,0,12,8,9,2,0,4,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356735 : Forces 13 101 14 [1,5,13,12,8,9,2,0,4,0,7,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step356736 : Forces 13 101 14 [1,5,0,12,8,9,2,13,4,0,7,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step356737 : Forces 13 101 14 [1,5,0,12,8,9,2,0,4,13,7,3] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step267087 : Forces 13 101 13 [1,5,0,12,8,9,2,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step356734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356736⟩, True.intro⟩, step356737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267088 : Forces 13 101 13 [1,5,0,0,8,9,2,12,4,0,7,3] [] Required := by
  refine priced 10005 [(556,p 0x326292314818a39134518828c2),(1111,p 0x18a50b1c318818c2),(1111,p 0x1218c6)] ?_
  decide +kernel

theorem step267089 : Forces 13 101 13 [1,5,0,0,8,9,2,0,4,12,7,3] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step179214 : Forces 13 101 12 [1,5,0,0,8,9,2,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step267085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267086⟩, step267087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267088⟩, True.intro⟩, step267089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111701 : Forces 13 101 11 [1,5,0,0,8,9,2,0,4,0,7,3] [] Required := by
  refine advance 5 7 ?_ step179214
  decide +kernel

theorem step59296 : Forces 13 101 10 [1,5,0,0,8,9,2,0,4,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111701
  decide +kernel

theorem step59297 : Forces 13 101 10 [1,5,0,0,8,0,2,9,4,0,7,3] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40c51ca9262912c518828c2),(476,p 0x294a1063091c318818c2),(239,p 0x14a5091c318818c2),(1428,p 0x1218c6)] ?_
  decide +kernel

theorem step59298 : Forces 13 101 10 [1,5,0,0,8,0,2,0,4,9,7,3] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c418820c2),(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step27488 : Forces 13 101 9 [1,5,0,0,8,0,2,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step59293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59294⟩, step59295⟩, True.intro⟩, step59296⟩, True.intro⟩, step59297⟩, True.intro⟩, step59298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27489 : Forces 13 101 9 [1,5,0,0,0,8,2,0,4,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step27490 : Forces 13 101 9 [1,5,0,0,0,0,2,8,4,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step27491 : Forces 13 101 9 [1,5,0,0,0,0,2,0,4,8,7,3] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step12569 : Forces 13 101 8 [1,5,0,0,0,0,2,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step27485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27486⟩, step27487⟩, step27488⟩, step27489⟩, True.intro⟩, step27490⟩, True.intro⟩, step27491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5632 : Forces 13 101 7 [1,5,0,0,0,0,2,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step12562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12563⟩, step12564⟩, step12565⟩, step12566⟩, True.intro⟩, step12567⟩, True.intro⟩, step12568⟩, step12569⟩, True.intro⟩
  decide +kernel

theorem step2136 : Forces 13 101 6 [1,5,0,0,0,0,2,0,4,0,0,3] [] Required := by
  refine advance 0 2 ?_ step5632
  decide +kernel

end Pure13L101
