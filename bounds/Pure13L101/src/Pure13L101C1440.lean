import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8367 : Forces 13 101 7 [1,0,5,0,4,0,0,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f1483162882),(1,p 0x1964c5249a688e628d1083122082),(1,p 0x19314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step40259 : Forces 13 101 9 [1,6,5,0,4,0,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step40260 : Forces 13 101 9 [1,6,5,8,4,0,0,0,3,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step40261 : Forces 13 101 9 [1,6,5,0,4,8,0,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step83716 : Forces 13 101 10 [1,6,5,0,4,0,8,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83717 : Forces 13 101 10 [1,6,5,9,4,0,8,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step83718 : Forces 13 101 10 [1,6,5,0,4,9,8,0,3,0,0,2] [] Required := by
  refine priced 10000 [(385,p 0x32c98a499290714830941478e41862083102),(384,p 0x32c98a495290712830941478c41852082902),(385,p 0xcaa52924c841c2108),(1923,p 0x325294)] ?_
  decide +kernel

theorem step83719 : Forces 13 101 10 [1,6,5,0,4,0,8,9,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step83720 : Forces 13 101 10 [1,6,5,0,4,0,8,0,3,9,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step83721 : Forces 13 101 10 [1,6,5,0,4,0,8,0,3,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40262 : Forces 13 101 9 [1,6,5,0,4,0,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83717⟩, True.intro⟩, step83718⟩, True.intro⟩, step83719⟩, True.intro⟩, step83720⟩, step83721⟩, True.intro⟩
  decide +kernel

theorem step40263 : Forces 13 101 9 [1,6,5,0,4,0,0,8,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step40264 : Forces 13 101 9 [1,6,5,0,4,0,0,0,3,8,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step83722 : Forces 13 101 10 [1,6,5,0,4,0,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step83723 : Forces 13 101 10 [1,6,5,9,4,0,0,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step83724 : Forces 13 101 10 [1,6,5,0,4,9,0,0,3,0,8,2] [] Required := by
  refine priced 50 [(1,p 0x19314932a92730939468c41852082902),(2,p 0x1931492a992730839468c41852082902),(2,p 0x1931492698e730739468c41852082902),(14,p 0x294a2239ce)] ?_
  decide +kernel

theorem step386197 : Forces 13 101 14 [1,6,5,0,4,0,9,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step386198 : Forces 13 101 14 [1,6,5,13,4,0,9,0,3,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step423345 : Forces 13 101 15 [1,6,5,0,4,13,9,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423346 : Forces 13 101 15 [1,6,5,14,4,13,9,0,3,0,8,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step423347 : Forces 13 101 15 [1,6,5,0,4,13,9,14,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step423348 : Forces 13 101 15 [1,6,5,0,4,13,9,0,3,14,8,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step386199 : Forces 13 101 14 [1,6,5,0,4,13,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step423345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423347⟩, True.intro⟩, step423348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423349 : Forces 13 101 15 [1,6,5,0,4,0,9,13,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step423350 : Forces 13 101 15 [1,6,5,14,4,0,9,13,3,0,8,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step440704 : Forces 13 101 16 [1,6,5,0,4,14,9,13,3,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440705 : Forces 13 101 16 [1,6,5,15,4,14,9,13,3,0,8,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step440706 : Forces 13 101 16 [1,6,5,0,4,14,9,13,3,15,8,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step423351 : Forces 13 101 15 [1,6,5,0,4,14,9,13,3,0,8,2] [] Required := by
  refine splitGap ?_ step440704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423352 : Forces 13 101 15 [1,6,5,0,4,0,9,13,3,14,8,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step386200 : Forces 13 101 14 [1,6,5,0,4,0,9,13,3,0,8,2] [] Required := by
  refine splitGap ?_ step423349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423350⟩, True.intro⟩, step423351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386201 : Forces 13 101 14 [1,6,5,0,4,0,9,0,3,13,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e3c731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step316660 : Forces 13 101 13 [1,6,5,0,4,0,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386198⟩, True.intro⟩, step386199⟩, True.intro⟩, step386200⟩, True.intro⟩, step386201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223181 : Forces 13 101 12 [1,6,5,0,4,0,9,0,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step316660
  decide +kernel

theorem step144715 : Forces 13 101 11 [1,6,5,0,4,0,9,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step223181
  decide +kernel

theorem step83725 : Forces 13 101 10 [1,6,5,0,4,0,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144715
  decide +kernel

theorem step83726 : Forces 13 101 10 [1,6,5,0,4,0,0,9,3,0,8,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step83727 : Forces 13 101 10 [1,6,5,0,4,0,0,0,3,9,8,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step40265 : Forces 13 101 9 [1,6,5,0,4,0,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83723⟩, True.intro⟩, step83724⟩, step83725⟩, step83726⟩, True.intro⟩, step83727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18146 : Forces 13 101 8 [1,6,5,0,4,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40260⟩, True.intro⟩, step40261⟩, step40262⟩, step40263⟩, True.intro⟩, step40264⟩, step40265⟩, True.intro⟩
  decide +kernel

theorem step8368 : Forces 13 101 7 [1,6,5,0,4,0,0,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step18146
  decide +kernel

theorem step8369 : Forces 13 101 7 [1,0,5,6,4,0,0,0,3,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x6593149329a6418a1cc4162882),(666,p 0x6593149269a2398a18c4122082)] ?_
  decide +kernel

theorem step18147 : Forces 13 101 8 [1,0,5,0,4,6,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step18148 : Forces 13 101 8 [1,7,5,0,4,6,0,0,3,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x659314932a92730939478e41862083102),(1429,p 0x65529492239ce)] ?_
  decide +kernel

theorem step18149 : Forces 13 101 8 [1,0,5,7,4,6,0,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939841ca1ce4162882),(1,p 0x1964c5249a641cc1ce5122082),(1,p 0x3262944d11ce60e1882)] ?_
  decide +kernel

theorem step18150 : Forces 13 101 8 [1,0,5,0,4,6,7,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18151 : Forces 13 101 8 [1,0,5,0,4,6,0,7,3,0,0,2] [] Required := by
  refine collision 4 6 7 9 10 ?_
  decide +kernel

theorem step18152 : Forces 13 101 8 [1,0,5,0,4,6,0,0,3,7,0,2] [] Required := by
  refine collision 4 6 8 10 10 ?_
  decide +kernel

theorem step40266 : Forces 13 101 9 [1,0,5,0,4,6,0,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step40267 : Forces 13 101 9 [1,8,5,0,4,6,0,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40268 : Forces 13 101 9 [1,0,5,8,4,6,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step40269 : Forces 13 101 9 [1,0,5,0,4,6,8,0,3,0,7,2] [] Required := by
  refine priced 10005 [(663,p 0x193149325a0e290612828f1c831a3082),(241,p 0x64c524990838b10830e1882),(602,p 0x294a0e1882)] ?_
  decide +kernel

theorem step40270 : Forces 13 101 9 [1,0,5,0,4,6,0,8,3,0,7,2] [] Required := by
  refine priced 9999 [(622,p 0x19314918a41324e612728f1883162882),(400,p 0x19314918a41324e612728d1483122082),(89,p 0x326292314810738d10830e1882),(622,p 0xa1082)] ?_
  decide +kernel

theorem step40271 : Forces 13 101 9 [1,0,5,0,4,6,0,0,3,8,7,2] [] Required := by
  refine priced 10006 [(556,p 0x65524e612728f1c831a3082),(1111,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step18153 : Forces 13 101 8 [1,0,5,0,4,6,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40267⟩, True.intro⟩, step40268⟩, True.intro⟩, True.intro⟩, step40269⟩, step40270⟩, True.intro⟩, step40271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8370 : Forces 13 101 7 [1,0,5,0,4,6,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18148⟩, True.intro⟩, step18149⟩, True.intro⟩, True.intro⟩, step18150⟩, step18151⟩, True.intro⟩, step18152⟩, step18153⟩, True.intro⟩
  decide +kernel

theorem step18154 : Forces 13 101 8 [1,0,5,0,4,0,6,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step83728 : Forces 13 101 10 [1,7,5,0,4,0,6,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83729 : Forces 13 101 10 [1,7,5,9,4,0,6,0,3,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step83730 : Forces 13 101 10 [1,7,5,0,4,9,6,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step83731 : Forces 13 101 10 [1,7,5,0,4,0,6,9,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step83732 : Forces 13 101 10 [1,7,5,0,4,0,6,0,3,9,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step144716 : Forces 13 101 11 [1,7,5,0,4,0,6,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step144717 : Forces 13 101 11 [1,7,5,10,4,0,6,0,3,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step440707 : Forces 13 101 16 [1,7,5,0,4,10,6,0,3,0,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440708 : Forces 13 101 16 [1,7,5,15,4,10,6,0,3,0,9,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step440709 : Forces 13 101 16 [1,7,5,0,4,10,6,15,3,0,9,2] [] Required := by
  refine priced 11 [(1,p 0x19314916a40a51c78c41852082902),(2,p 0x5294)] ?_
  decide +kernel

theorem step450164 : Forces 13 101 18 [1,7,5,0,4,10,6,0,3,15,9,2] [17] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step450165 : Forces 13 101 18 [1,7,5,17,4,10,6,0,3,15,9,2] [] Required := by
  refine collision 2 5 9 12 26 ?_
  decide +kernel

theorem step450166 : Forces 13 101 18 [1,7,5,0,4,10,6,17,3,15,9,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step447968 : Forces 13 101 17 [1,7,5,0,4,10,6,0,3,15,9,2] [] Required := by
  refine splitGap ?_ step450164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440710 : Forces 13 101 16 [1,7,5,0,4,10,6,0,3,15,9,2] [] Required := by
  refine advance 5 7 ?_ step447968
  decide +kernel

theorem step423353 : Forces 13 101 15 [1,7,5,0,4,10,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step440707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440709⟩, True.intro⟩, step440710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386202 : Forces 13 101 14 [1,7,5,0,4,10,6,0,3,0,9,2] [] Required := by
  refine advance 4 6 ?_ step423353
  decide +kernel

theorem step316661 : Forces 13 101 13 [1,7,5,0,4,10,6,0,3,0,9,2] [] Required := by
  refine advance 0 3 ?_ step386202
  decide +kernel

theorem step223182 : Forces 13 101 12 [1,7,5,0,4,10,6,0,3,0,9,2] [] Required := by
  refine advance 1 3 ?_ step316661
  decide +kernel

theorem step144718 : Forces 13 101 11 [1,7,5,0,4,10,6,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step223182
  decide +kernel

theorem step144719 : Forces 13 101 11 [1,7,5,0,4,0,6,10,3,0,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144720 : Forces 13 101 11 [1,7,5,0,4,0,6,0,3,10,9,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step83733 : Forces 13 101 10 [1,7,5,0,4,0,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144717⟩, True.intro⟩, step144718⟩, True.intro⟩, step144719⟩, True.intro⟩, step144720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40272 : Forces 13 101 9 [1,7,5,0,4,0,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83729⟩, True.intro⟩, step83730⟩, True.intro⟩, step83731⟩, True.intro⟩, step83732⟩, step83733⟩, True.intro⟩
  decide +kernel

theorem step18155 : Forces 13 101 8 [1,7,5,0,4,0,6,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step40272
  decide +kernel

theorem step18156 : Forces 13 101 8 [1,0,5,7,4,0,6,0,3,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step18157 : Forces 13 101 8 [1,0,5,0,4,7,6,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18158 : Forces 13 101 8 [1,0,5,0,4,0,6,7,3,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step18159 : Forces 13 101 8 [1,0,5,0,4,0,6,0,3,7,0,2] [] Required := by
  refine priced 10002 [(231,p 0x64c5a862d264c41ca94628f1c831e3882),(840,p 0x64c5a862d254941c78e628b1483122082),(421,p 0x64c5a862d254941c78e628b10830e1882),(126,p 0x16b58f18c50e1882)] ?_
  decide +kernel

theorem step40273 : Forces 13 101 9 [1,0,5,0,4,0,6,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step40274 : Forces 13 101 9 [1,8,5,0,4,0,6,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40275 : Forces 13 101 9 [1,0,5,8,4,0,6,0,3,0,7,2] [] Required := by
  refine priced 10000 [(222,p 0x19314932620e54931449881cc3162882),(445,p 0x19314932520e4c7314398818c3162882),(444,p 0xc98a49325071e398a1cc4122082)] ?_
  decide +kernel

theorem step40276 : Forces 13 101 9 [1,0,5,0,4,8,6,0,3,0,7,2] [] Required := by
  refine priced 10000 [(312,p 0x19314932520e250612828f1c831a3082),(313,p 0x19314932520e250612828f1c83162882),(625,p 0x64c524992838b10830e1882),(938,p 0xa1082)] ?_
  decide +kernel

theorem step40277 : Forces 13 101 9 [1,0,5,0,4,0,6,8,3,0,7,2] [] Required := by
  refine priced 40 [(2,p 0x19314918a40b51c992628d1883162882),(2,p 0xc98a48c520990628d1883162882),(1,p 0xd18c50e1882)] ?_
  decide +kernel

theorem step40278 : Forces 13 101 9 [1,0,5,0,4,0,6,0,3,8,7,2] [] Required := by
  refine priced 10004 [(313,p 0x64c41c890628f1483162882),(625,p 0x4c941c78e628f14830e1882),(312,p 0x4c941c78e628b14830e1882),(625,p 0x4c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step18160 : Forces 13 101 8 [1,0,5,0,4,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40274⟩, True.intro⟩, step40275⟩, True.intro⟩, step40276⟩, True.intro⟩, step40277⟩, True.intro⟩, step40278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8371 : Forces 13 101 7 [1,0,5,0,4,0,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18155⟩, True.intro⟩, step18156⟩, True.intro⟩, step18157⟩, True.intro⟩, step18158⟩, True.intro⟩, step18159⟩, step18160⟩, True.intro⟩
  decide +kernel

theorem step8372 : Forces 13 101 7 [1,0,5,0,4,0,0,6,3,0,0,2] [] Required := by
  refine priced 10002 [(645,p 0xcb2629231482a992628f1883162882),(323,p 0xcb2629231482a990628d1483162882),(322,p 0x32529418c60e1882)] ?_
  decide +kernel

theorem step8373 : Forces 13 101 7 [1,0,5,0,4,0,0,0,3,6,0,2] [] Required := by
  refine priced 10002 [(131,p 0xc98b50c5a4caea94628f1c831a3082),(185,p 0xc98b50c5a4caaa92628f1c831a3082),(703,p 0xc98b50c5a4aa678e628b1483122082),(453,p 0xc98b50c5a4aa278e628b10830e1882),(101,p 0x18b5933cf18c50e1882),(102,p 0x18b5913cd18c50e1882)] ?_
  decide +kernel

theorem step18161 : Forces 13 101 8 [1,0,5,0,4,0,0,0,3,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step18162 : Forces 13 101 8 [1,7,5,0,4,0,0,0,3,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18163 : Forces 13 101 8 [1,0,5,7,4,0,0,0,3,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x32629265544831439881cc3162882)] ?_
  decide +kernel

theorem step83734 : Forces 13 101 10 [1,0,5,0,4,7,0,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step316662 : Forces 13 101 13 [1,9,5,0,4,7,0,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step316663 : Forces 13 101 13 [1,9,5,12,4,7,0,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step386203 : Forces 13 101 14 [1,9,5,0,4,7,12,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386204 : Forces 13 101 14 [1,9,5,13,4,7,12,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step450167 : Forces 13 101 18 [1,9,5,0,4,7,12,13,3,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450168 : Forces 13 101 18 [1,9,5,17,4,7,12,13,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step450169 : Forces 13 101 18 [1,9,5,0,4,7,12,13,3,17,6,2] [] Required := by
  refine collision 6 8 9 12 25 ?_
  decide +kernel

theorem step447969 : Forces 13 101 17 [1,9,5,0,4,7,12,13,3,0,6,2] [] Required := by
  refine splitGap ?_ step450167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440711 : Forces 13 101 16 [1,9,5,0,4,7,12,13,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step447969
  decide +kernel

theorem step423354 : Forces 13 101 15 [1,9,5,0,4,7,12,13,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step440711
  decide +kernel

theorem step386205 : Forces 13 101 14 [1,9,5,0,4,7,12,13,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step423354
  decide +kernel

theorem step386206 : Forces 13 101 14 [1,9,5,0,4,7,12,0,3,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step316664 : Forces 13 101 13 [1,9,5,0,4,7,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step386203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386205⟩, True.intro⟩, step386206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316665 : Forces 13 101 13 [1,9,5,0,4,7,0,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316666 : Forces 13 101 13 [1,9,5,0,4,7,0,0,3,12,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step223183 : Forces 13 101 12 [1,9,5,0,4,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316663⟩, True.intro⟩, True.intro⟩, step316664⟩, step316665⟩, True.intro⟩, step316666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144721 : Forces 13 101 11 [1,9,5,0,4,7,0,0,3,0,6,2] [] Required := by
  refine advance 4 6 ?_ step223183
  decide +kernel

theorem step83735 : Forces 13 101 10 [1,9,5,0,4,7,0,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step144721
  decide +kernel

theorem step83736 : Forces 13 101 10 [1,0,5,9,4,7,0,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step144722 : Forces 13 101 11 [1,0,5,0,4,7,9,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144723 : Forces 13 101 11 [1,10,5,0,4,7,9,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step144724 : Forces 13 101 11 [1,0,5,10,4,7,9,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144725 : Forces 13 101 11 [1,0,5,0,4,7,9,10,3,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step144726 : Forces 13 101 11 [1,0,5,0,4,7,9,0,3,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step83737 : Forces 13 101 10 [1,0,5,0,4,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144723⟩, True.intro⟩, step144724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144725⟩, True.intro⟩, step144726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83738 : Forces 13 101 10 [1,0,5,0,4,7,0,9,3,0,6,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step83739 : Forces 13 101 10 [1,0,5,0,4,7,0,0,3,9,6,2] [] Required := by
  refine priced 10006 [(556,p 0x65524e612728f1c831a3082),(1111,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step40279 : Forces 13 101 9 [1,0,5,0,4,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83735⟩, True.intro⟩, step83736⟩, True.intro⟩, True.intro⟩, step83737⟩, step83738⟩, True.intro⟩, step83739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18164 : Forces 13 101 8 [1,0,5,0,4,7,0,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40279
  decide +kernel

theorem step83740 : Forces 13 101 10 [1,0,5,0,4,0,7,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step223184 : Forces 13 101 12 [1,9,5,0,4,0,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223185 : Forces 13 101 12 [1,9,5,11,4,0,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step223186 : Forces 13 101 12 [1,9,5,0,4,11,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step223187 : Forces 13 101 12 [1,9,5,0,4,0,7,11,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step223188 : Forces 13 101 12 [1,9,5,0,4,0,7,0,3,11,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144727 : Forces 13 101 11 [1,9,5,0,4,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step223184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223185⟩, True.intro⟩, step223186⟩, True.intro⟩, step223187⟩, True.intro⟩, step223188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83741 : Forces 13 101 10 [1,9,5,0,4,0,7,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step144727
  decide +kernel

theorem step83742 : Forces 13 101 10 [1,0,5,9,4,0,7,0,3,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step144728 : Forces 13 101 11 [1,0,5,0,4,9,7,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144729 : Forces 13 101 11 [1,10,5,0,4,9,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step144730 : Forces 13 101 11 [1,0,5,10,4,9,7,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144731 : Forces 13 101 11 [1,0,5,0,4,9,7,10,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144732 : Forces 13 101 11 [1,0,5,0,4,9,7,0,3,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step83743 : Forces 13 101 10 [1,0,5,0,4,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144729⟩, True.intro⟩, step144730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144731⟩, True.intro⟩, step144732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83744 : Forces 13 101 10 [1,0,5,0,4,0,7,9,3,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step83745 : Forces 13 101 10 [1,0,5,0,4,0,7,0,3,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40280 : Forces 13 101 9 [1,0,5,0,4,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83741⟩, True.intro⟩, step83742⟩, True.intro⟩, step83743⟩, True.intro⟩, step83744⟩, True.intro⟩, step83745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18165 : Forces 13 101 8 [1,0,5,0,4,0,7,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40280
  decide +kernel

theorem step18166 : Forces 13 101 8 [1,0,5,0,4,0,0,7,3,0,6,2] [] Required := by
  refine priced 10001 [(231,p 0x326292314832a92628d1883162882),(23,p 0x32629231482a992628d1883162882),(716,p 0x326292314826992628d1883162882),(23,p 0x32629231482678c628b1483162882),(116,p 0xa52841ce10840e1882),(796,p 0xa1082)] ?_
  decide +kernel

theorem step18167 : Forces 13 101 8 [1,0,5,0,4,0,0,0,3,7,6,2] [] Required := by
  refine priced 9998 [(105,p 0xcaa990628f1883162882),(489,p 0xca6990628f1483162882),(105,p 0xca678e628f1483162882),(175,p 0x9a278e628d14830e1882),(839,p 0x2689e318a14840e1882),(175,p 0x2279e318a14840a1082)] ?_
  decide +kernel

theorem step8374 : Forces 13 101 7 [1,0,5,0,4,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step18161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18162⟩, True.intro⟩, step18163⟩, True.intro⟩, step18164⟩, step18165⟩, step18166⟩, True.intro⟩, step18167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3210 : Forces 13 101 6 [1,0,5,0,4,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8368⟩, True.intro⟩, step8369⟩, True.intro⟩, step8370⟩, step8371⟩, step8372⟩, True.intro⟩, step8373⟩, step8374⟩, True.intro⟩
  decide +kernel

theorem step3211 : Forces 13 101 6 [1,0,0,5,4,0,0,0,3,0,0,2] [] Required := by
  refine priced 73 [(1,p 0x1964c524caa99262883106962882),(5,p 0x1964c524ca699062873105962882),(2,p 0x1964c524aa678e62873105962882),(4,p 0xc94a50f18c60a1082)] ?_
  decide +kernel

end Pure13L101
