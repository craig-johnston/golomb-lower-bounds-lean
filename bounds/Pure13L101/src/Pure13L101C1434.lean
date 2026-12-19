import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40168 : Forces 13 101 9 [1,0,4,0,6,0,0,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step144566 : Forces 13 101 11 [1,8,4,0,6,0,0,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step144567 : Forces 13 101 11 [1,8,4,10,6,0,0,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step222981 : Forces 13 101 12 [1,8,4,0,6,10,0,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step222982 : Forces 13 101 12 [1,8,4,11,6,10,0,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step423305 : Forces 13 101 15 [1,8,4,0,6,10,11,0,3,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423306 : Forces 13 101 15 [1,8,4,14,6,10,11,0,3,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step440671 : Forces 13 101 16 [1,8,4,0,6,10,11,14,3,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440672 : Forces 13 101 16 [1,8,4,15,6,10,11,14,3,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step440673 : Forces 13 101 16 [1,8,4,0,6,10,11,14,3,15,5,2] [] Required := by
  refine collision 6 8 8 12 25 ?_
  decide +kernel

theorem step423307 : Forces 13 101 15 [1,8,4,0,6,10,11,14,3,0,5,2] [] Required := by
  refine splitGap ?_ step440671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423308 : Forces 13 101 15 [1,8,4,0,6,10,11,0,3,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step386119 : Forces 13 101 14 [1,8,4,0,6,10,11,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step423305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423307⟩, True.intro⟩, step423308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316528 : Forces 13 101 13 [1,8,4,0,6,10,11,0,3,0,5,2] [] Required := by
  refine advance 0 3 ?_ step386119
  decide +kernel

theorem step222983 : Forces 13 101 12 [1,8,4,0,6,10,11,0,3,0,5,2] [] Required := by
  refine advance 1 3 ?_ step316528
  decide +kernel

theorem step222984 : Forces 13 101 12 [1,8,4,0,6,10,0,11,3,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730739468c41852082902),(1,p 0xa52839ce),(2,p 0x39ce)] ?_
  decide +kernel

theorem step222985 : Forces 13 101 12 [1,8,4,0,6,10,0,0,3,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step144568 : Forces 13 101 11 [1,8,4,0,6,10,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step222981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222982⟩, True.intro⟩, True.intro⟩, step222983⟩, step222984⟩, True.intro⟩, step222985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222986 : Forces 13 101 12 [1,8,4,0,6,0,10,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step222987 : Forces 13 101 12 [1,8,4,11,6,0,10,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step423309 : Forces 13 101 15 [1,8,4,0,6,11,10,0,3,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423310 : Forces 13 101 15 [1,8,4,14,6,11,10,0,3,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step423311 : Forces 13 101 15 [1,8,4,0,6,11,10,14,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step423312 : Forces 13 101 15 [1,8,4,0,6,11,10,0,3,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step386120 : Forces 13 101 14 [1,8,4,0,6,11,10,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step423309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423311⟩, True.intro⟩, step423312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316529 : Forces 13 101 13 [1,8,4,0,6,11,10,0,3,0,5,2] [] Required := by
  refine advance 0 3 ?_ step386120
  decide +kernel

theorem step222988 : Forces 13 101 12 [1,8,4,0,6,11,10,0,3,0,5,2] [] Required := by
  refine advance 1 3 ?_ step316529
  decide +kernel

theorem step440674 : Forces 13 101 16 [1,8,4,0,6,0,10,11,3,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step440675 : Forces 13 101 16 [1,8,4,15,6,0,10,11,3,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step440676 : Forces 13 101 16 [1,8,4,0,6,15,10,11,3,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step440677 : Forces 13 101 16 [1,8,4,0,6,0,10,11,3,15,5,2] [] Required := by
  refine priced 8 [(1,p 0x3c731458a41852082902)] ?_
  decide +kernel

theorem step423313 : Forces 13 101 15 [1,8,4,0,6,0,10,11,3,0,5,2] [] Required := by
  refine splitGap ?_ step440674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440675⟩, True.intro⟩, step440676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386121 : Forces 13 101 14 [1,8,4,0,6,0,10,11,3,0,5,2] [] Required := by
  refine advance 7 9 ?_ step423313
  decide +kernel

theorem step316530 : Forces 13 101 13 [1,8,4,0,6,0,10,11,3,0,5,2] [] Required := by
  refine advance 0 3 ?_ step386121
  decide +kernel

theorem step222989 : Forces 13 101 12 [1,8,4,0,6,0,10,11,3,0,5,2] [] Required := by
  refine advance 1 3 ?_ step316530
  decide +kernel

theorem step222990 : Forces 13 101 12 [1,8,4,0,6,0,10,0,3,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step144569 : Forces 13 101 11 [1,8,4,0,6,0,10,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step222986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222987⟩, True.intro⟩, step222988⟩, True.intro⟩, step222989⟩, True.intro⟩, step222990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144570 : Forces 13 101 11 [1,8,4,0,6,0,0,10,3,0,5,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144571 : Forces 13 101 11 [1,8,4,0,6,0,0,0,3,10,5,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step83589 : Forces 13 101 10 [1,8,4,0,6,0,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144567⟩, True.intro⟩, step144568⟩, step144569⟩, step144570⟩, True.intro⟩, step144571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40169 : Forces 13 101 9 [1,8,4,0,6,0,0,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step83589
  decide +kernel

theorem step40170 : Forces 13 101 9 [1,0,4,8,6,0,0,0,3,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x193149329a6418a1cc4162882),(666,p 0x193149269a2398a18c4122082)] ?_
  decide +kernel

theorem step83590 : Forces 13 101 10 [1,0,4,0,6,8,0,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step83591 : Forces 13 101 10 [1,9,4,0,6,8,0,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step83592 : Forces 13 101 10 [1,0,4,9,6,8,0,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step144572 : Forces 13 101 11 [1,0,4,0,6,8,9,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144573 : Forces 13 101 11 [1,10,4,0,6,8,9,0,3,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step144574 : Forces 13 101 11 [1,0,4,10,6,8,9,0,3,0,5,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step144575 : Forces 13 101 11 [1,0,4,0,6,8,9,10,3,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step144576 : Forces 13 101 11 [1,0,4,0,6,8,9,0,3,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step83593 : Forces 13 101 10 [1,0,4,0,6,8,9,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144573⟩, True.intro⟩, step144574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144575⟩, True.intro⟩, step144576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83594 : Forces 13 101 10 [1,0,4,0,6,8,0,9,3,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step83595 : Forces 13 101 10 [1,0,4,0,6,8,0,0,3,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step40171 : Forces 13 101 9 [1,0,4,0,6,8,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83591⟩, True.intro⟩, step83592⟩, True.intro⟩, True.intro⟩, step83593⟩, step83594⟩, True.intro⟩, step83595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83596 : Forces 13 101 10 [1,0,4,0,6,0,8,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step222991 : Forces 13 101 12 [1,9,4,0,6,0,8,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step222992 : Forces 13 101 12 [1,9,4,11,6,0,8,0,3,0,5,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step316531 : Forces 13 101 13 [1,9,4,0,6,11,8,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316532 : Forces 13 101 13 [1,9,4,12,6,11,8,0,3,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step447951 : Forces 13 101 17 [1,9,4,0,6,11,8,12,3,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447952 : Forces 13 101 17 [1,9,4,16,6,11,8,12,3,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step447953 : Forces 13 101 17 [1,9,4,0,6,11,8,12,3,16,5,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step440678 : Forces 13 101 16 [1,9,4,0,6,11,8,12,3,0,5,2] [] Required := by
  refine splitGap ?_ step447951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423314 : Forces 13 101 15 [1,9,4,0,6,11,8,12,3,0,5,2] [] Required := by
  refine advance 7 9 ?_ step440678
  decide +kernel

theorem step386122 : Forces 13 101 14 [1,9,4,0,6,11,8,12,3,0,5,2] [] Required := by
  refine advance 0 3 ?_ step423314
  decide +kernel

theorem step316533 : Forces 13 101 13 [1,9,4,0,6,11,8,12,3,0,5,2] [] Required := by
  refine advance 1 3 ?_ step386122
  decide +kernel

theorem step316534 : Forces 13 101 13 [1,9,4,0,6,11,8,0,3,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step222993 : Forces 13 101 12 [1,9,4,0,6,11,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316533⟩, True.intro⟩, step316534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222994 : Forces 13 101 12 [1,9,4,0,6,0,8,11,3,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222995 : Forces 13 101 12 [1,9,4,0,6,0,8,0,3,11,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144577 : Forces 13 101 11 [1,9,4,0,6,0,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step222991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222992⟩, True.intro⟩, step222993⟩, True.intro⟩, step222994⟩, True.intro⟩, step222995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83597 : Forces 13 101 10 [1,9,4,0,6,0,8,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step144577
  decide +kernel

theorem step83598 : Forces 13 101 10 [1,0,4,9,6,0,8,0,3,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x19314932620e4c931439881cc3162882),(833,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step144578 : Forces 13 101 11 [1,0,4,0,6,9,8,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144579 : Forces 13 101 11 [1,10,4,0,6,9,8,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step144580 : Forces 13 101 11 [1,0,4,10,6,9,8,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144581 : Forces 13 101 11 [1,0,4,0,6,9,8,10,3,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step144582 : Forces 13 101 11 [1,0,4,0,6,9,8,0,3,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step83599 : Forces 13 101 10 [1,0,4,0,6,9,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144579⟩, True.intro⟩, step144580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144581⟩, True.intro⟩, step144582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83600 : Forces 13 101 10 [1,0,4,0,6,0,8,9,3,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step83601 : Forces 13 101 10 [1,0,4,0,6,0,8,0,3,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40172 : Forces 13 101 9 [1,0,4,0,6,0,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83597⟩, True.intro⟩, step83598⟩, True.intro⟩, step83599⟩, True.intro⟩, step83600⟩, True.intro⟩, step83601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40173 : Forces 13 101 9 [1,0,4,0,6,0,0,8,3,0,5,2] [] Required := by
  refine priced 40 [(2,p 0x32629231482e992628d1883162882),(2,p 0x326292314826990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step40174 : Forces 13 101 9 [1,0,4,0,6,0,0,0,3,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0xca6990628d1883162882),(555,p 0x9a688e628b1483122082),(556,p 0x9a278e628910830e1882)] ?_
  decide +kernel

theorem step18125 : Forces 13 101 8 [1,0,4,0,6,0,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40169⟩, True.intro⟩, step40170⟩, True.intro⟩, step40171⟩, step40172⟩, step40173⟩, True.intro⟩, step40174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8352 : Forces 13 101 7 [1,0,4,0,6,0,0,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18125
  decide +kernel

theorem step40175 : Forces 13 101 9 [1,0,4,0,0,6,0,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step144583 : Forces 13 101 11 [1,8,4,0,0,6,0,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step144584 : Forces 13 101 11 [1,8,4,10,0,6,0,0,3,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1931492a992730f18a40c51852882942),(2,p 0x64c524aa649cc3c62903146),(2,p 0x64c5249a649cc3462902946)] ?_
  decide +kernel

theorem step222996 : Forces 13 101 12 [1,8,4,0,10,6,0,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step222997 : Forces 13 101 12 [1,8,4,11,10,6,0,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step423315 : Forces 13 101 15 [1,8,4,0,10,6,11,0,3,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423316 : Forces 13 101 15 [1,8,4,14,10,6,11,0,3,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step423317 : Forces 13 101 15 [1,8,4,0,10,6,11,14,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step423318 : Forces 13 101 15 [1,8,4,0,10,6,11,0,3,14,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step386123 : Forces 13 101 14 [1,8,4,0,10,6,11,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step423315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423317⟩, True.intro⟩, step423318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316535 : Forces 13 101 13 [1,8,4,0,10,6,11,0,3,0,5,2] [] Required := by
  refine advance 0 3 ?_ step386123
  decide +kernel

theorem step222998 : Forces 13 101 12 [1,8,4,0,10,6,11,0,3,0,5,2] [] Required := by
  refine advance 1 3 ?_ step316535
  decide +kernel

theorem step440679 : Forces 13 101 16 [1,8,4,0,10,6,0,11,3,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step440680 : Forces 13 101 16 [1,8,4,15,10,6,0,11,3,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step450158 : Forces 13 101 18 [1,8,4,0,10,6,15,11,3,0,5,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450159 : Forces 13 101 18 [1,8,4,17,10,6,15,11,3,0,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step450160 : Forces 13 101 18 [1,8,4,0,10,6,15,11,3,17,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step447954 : Forces 13 101 17 [1,8,4,0,10,6,15,11,3,0,5,2] [] Required := by
  refine splitGap ?_ step450158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440681 : Forces 13 101 16 [1,8,4,0,10,6,15,11,3,0,5,2] [] Required := by
  refine advance 4 6 ?_ step447954
  decide +kernel

theorem step440682 : Forces 13 101 16 [1,8,4,0,10,6,0,11,3,15,5,2] [] Required := by
  refine priced 2 [(1,p 0xf1ce6122106)] ?_
  decide +kernel

theorem step423319 : Forces 13 101 15 [1,8,4,0,10,6,0,11,3,0,5,2] [] Required := by
  refine splitGap ?_ step440679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440680⟩, True.intro⟩, True.intro⟩, step440681⟩, True.intro⟩, True.intro⟩, step440682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386124 : Forces 13 101 14 [1,8,4,0,10,6,0,11,3,0,5,2] [] Required := by
  refine advance 7 9 ?_ step423319
  decide +kernel

theorem step316536 : Forces 13 101 13 [1,8,4,0,10,6,0,11,3,0,5,2] [] Required := by
  refine advance 0 3 ?_ step386124
  decide +kernel

theorem step222999 : Forces 13 101 12 [1,8,4,0,10,6,0,11,3,0,5,2] [] Required := by
  refine advance 1 3 ?_ step316536
  decide +kernel

theorem step223000 : Forces 13 101 12 [1,8,4,0,10,6,0,0,3,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step144585 : Forces 13 101 11 [1,8,4,0,10,6,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step222996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222997⟩, True.intro⟩, True.intro⟩, step222998⟩, step222999⟩, True.intro⟩, step223000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223001 : Forces 13 101 12 [1,8,4,0,0,6,10,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step223002 : Forces 13 101 12 [1,8,4,11,0,6,10,0,3,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step423320 : Forces 13 101 15 [1,8,4,0,11,6,10,0,3,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423321 : Forces 13 101 15 [1,8,4,14,11,6,10,0,3,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step423322 : Forces 13 101 15 [1,8,4,0,11,6,10,14,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step423323 : Forces 13 101 15 [1,8,4,0,11,6,10,0,3,14,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step386125 : Forces 13 101 14 [1,8,4,0,11,6,10,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step423320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423322⟩, True.intro⟩, step423323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316537 : Forces 13 101 13 [1,8,4,0,11,6,10,0,3,0,5,2] [] Required := by
  refine advance 0 3 ?_ step386125
  decide +kernel

theorem step223003 : Forces 13 101 12 [1,8,4,0,11,6,10,0,3,0,5,2] [] Required := by
  refine advance 1 3 ?_ step316537
  decide +kernel

theorem step223004 : Forces 13 101 12 [1,8,4,0,0,6,10,11,3,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e58841842082102),(2857,p 0x162108),(1428,p 0x294a)] ?_
  decide +kernel

theorem step223005 : Forces 13 101 12 [1,8,4,0,0,6,10,0,3,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step144586 : Forces 13 101 11 [1,8,4,0,0,6,10,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223002⟩, step223003⟩, True.intro⟩, True.intro⟩, step223004⟩, True.intro⟩, step223005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144587 : Forces 13 101 11 [1,8,4,0,0,6,0,10,3,0,5,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144588 : Forces 13 101 11 [1,8,4,0,0,6,0,0,3,10,5,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step83602 : Forces 13 101 10 [1,8,4,0,0,6,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144584⟩, step144585⟩, True.intro⟩, step144586⟩, step144587⟩, True.intro⟩, step144588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40176 : Forces 13 101 9 [1,8,4,0,0,6,0,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step83602
  decide +kernel

theorem step40177 : Forces 13 101 9 [1,0,4,8,0,6,0,0,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629255324e61e314818a3122082)] ?_
  decide +kernel

theorem step83603 : Forces 13 101 10 [1,0,4,0,8,6,0,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step83604 : Forces 13 101 10 [1,9,4,0,8,6,0,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step83605 : Forces 13 101 10 [1,0,4,9,8,6,0,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step144589 : Forces 13 101 11 [1,0,4,0,8,6,9,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144590 : Forces 13 101 11 [1,10,4,0,8,6,9,0,3,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step144591 : Forces 13 101 11 [1,0,4,10,8,6,9,0,3,0,5,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step144592 : Forces 13 101 11 [1,0,4,0,8,6,9,10,3,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step144593 : Forces 13 101 11 [1,0,4,0,8,6,9,0,3,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step83606 : Forces 13 101 10 [1,0,4,0,8,6,9,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144590⟩, True.intro⟩, step144591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144592⟩, True.intro⟩, step144593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83607 : Forces 13 101 10 [1,0,4,0,8,6,0,9,3,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step83608 : Forces 13 101 10 [1,0,4,0,8,6,0,0,3,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step40178 : Forces 13 101 9 [1,0,4,0,8,6,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83604⟩, True.intro⟩, step83605⟩, True.intro⟩, True.intro⟩, step83606⟩, step83607⟩, True.intro⟩, step83608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83609 : Forces 13 101 10 [1,0,4,0,0,6,8,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step83610 : Forces 13 101 10 [1,9,4,0,0,6,8,0,3,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step83611 : Forces 13 101 10 [1,0,4,9,0,6,8,0,3,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step144594 : Forces 13 101 11 [1,0,4,0,9,6,8,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144595 : Forces 13 101 11 [1,10,4,0,9,6,8,0,3,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step144596 : Forces 13 101 11 [1,0,4,10,9,6,8,0,3,0,5,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step144597 : Forces 13 101 11 [1,0,4,0,9,6,8,10,3,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step144598 : Forces 13 101 11 [1,0,4,0,9,6,8,0,3,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step83612 : Forces 13 101 10 [1,0,4,0,9,6,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144595⟩, True.intro⟩, step144596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144597⟩, True.intro⟩, step144598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83613 : Forces 13 101 10 [1,0,4,0,0,6,8,9,3,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520528e4cd1883122082),(555,p 0x64c52452903cd1483122082),(556,p 0x529434910830e1882),(277,p 0x34910830e1882)] ?_
  decide +kernel

theorem step83614 : Forces 13 101 10 [1,0,4,0,0,6,8,0,3,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step40179 : Forces 13 101 9 [1,0,4,0,0,6,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83610⟩, True.intro⟩, step83611⟩, step83612⟩, True.intro⟩, True.intro⟩, step83613⟩, True.intro⟩, step83614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83615 : Forces 13 101 10 [1,0,4,0,0,6,0,8,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step83616 : Forces 13 101 10 [1,9,4,0,0,6,0,8,3,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61e68c41842082102),(1,p 0x1ce7162108),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step83617 : Forces 13 101 10 [1,0,4,9,0,6,0,8,3,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e622394818a3162882),(555,p 0x19314918a41324e61e314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step83618 : Forces 13 101 10 [1,0,4,0,9,6,0,8,3,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step83619 : Forces 13 101 10 [1,0,4,0,0,6,9,8,3,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520528e4cd1883122082),(555,p 0x64c52452903cd1483122082),(556,p 0x529434910830e1882),(277,p 0x34910830e1882)] ?_
  decide +kernel

theorem step83620 : Forces 13 101 10 [1,0,4,0,0,6,0,8,3,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step40180 : Forces 13 101 9 [1,0,4,0,0,6,0,8,3,0,5,2] [] Required := by
  refine splitGap ?_ step83615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83616⟩, True.intro⟩, step83617⟩, step83618⟩, True.intro⟩, step83619⟩, True.intro⟩, True.intro⟩, step83620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40181 : Forces 13 101 9 [1,0,4,0,0,6,0,0,3,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0xca649cc44d1883162882),(555,p 0x9a641cc3cb1483122082),(556,p 0x9a239cc3c910830e1882)] ?_
  decide +kernel

theorem step18126 : Forces 13 101 8 [1,0,4,0,0,6,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40176⟩, True.intro⟩, step40177⟩, step40178⟩, True.intro⟩, step40179⟩, step40180⟩, True.intro⟩, step40181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8353 : Forces 13 101 7 [1,0,4,0,0,6,0,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18126
  decide +kernel

end Pure13L101
