import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7318 : Forces 13 101 7 [1,0,4,0,3,0,0,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f1483162882),(1,p 0x1964c5249a688e628d1083122082),(1,p 0x19314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step35768 : Forces 13 101 9 [1,6,4,0,3,0,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step35769 : Forces 13 101 9 [1,6,4,8,3,0,0,0,5,0,0,2] [] Required := by
  refine collision 0 3 3 5 11 ?_
  decide +kernel

theorem step35770 : Forces 13 101 9 [1,6,4,0,3,8,0,0,5,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step75975 : Forces 13 101 10 [1,6,4,0,3,0,8,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step75976 : Forces 13 101 10 [1,6,4,9,3,0,8,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step75977 : Forces 13 101 10 [1,6,4,0,3,9,8,0,5,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a499290712830941478e41862083102),(1429,p 0x1954a5244210)] ?_
  decide +kernel

theorem step75978 : Forces 13 101 10 [1,6,4,0,3,0,8,9,5,0,0,2] [] Required := by
  refine priced 9996 [(345,p 0x32c98a48c520528e4c931478c41852082902),(345,p 0x32c98a48c520528e4c931468a41852082902),(344,p 0x32c98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step75979 : Forces 13 101 10 [1,6,4,0,3,0,8,0,5,9,0,2] [] Required := by
  refine priced 5001 [(96,p 0x3262d4316932520e4c931468c41852082902),(385,p 0x3262d431692a520e44731468a41852082902),(96,p 0x3262d431692a4a0e3c731458a41842082102),(673,p 0x62d621081a318a)] ?_
  decide +kernel

theorem step75980 : Forces 13 101 10 [1,6,4,0,3,0,8,0,5,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step35771 : Forces 13 101 9 [1,6,4,0,3,0,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step75975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75976⟩, True.intro⟩, step75977⟩, True.intro⟩, step75978⟩, True.intro⟩, step75979⟩, step75980⟩, True.intro⟩
  decide +kernel

theorem step35772 : Forces 13 101 9 [1,6,4,0,3,0,0,8,5,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314918a4154c831468c41852082902),(1,p 0xc94a5113463142108)] ?_
  decide +kernel

theorem step35773 : Forces 13 101 9 [1,6,4,0,3,0,0,0,5,8,0,2] [] Required := by
  refine priced 9999 [(909,p 0x64c5a862d255544831468a41852082902),(227,p 0x64c5a862d25533c731458a41852082902),(1364,p 0x316b2279a318a),(227,p 0x316b2239ce)] ?_
  decide +kernel

theorem step35774 : Forces 13 101 9 [1,6,4,0,3,0,0,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step15960 : Forces 13 101 8 [1,6,4,0,3,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step35768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35769⟩, True.intro⟩, step35770⟩, step35771⟩, step35772⟩, True.intro⟩, step35773⟩, step35774⟩, True.intro⟩
  decide +kernel

theorem step7319 : Forces 13 101 7 [1,6,4,0,3,0,0,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step15960
  decide +kernel

theorem step7320 : Forces 13 101 7 [1,0,4,6,3,0,0,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149329a6418a1cc4162882),(1,p 0x6593149269a2398a18c4122082),(1,p 0xc98a51344f18c50e1882)] ?_
  decide +kernel

theorem step15961 : Forces 13 101 8 [1,0,4,0,3,6,0,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step15962 : Forces 13 101 8 [1,7,4,0,3,6,0,0,5,0,0,2] [] Required := by
  refine priced 10004 [(30,p 0x659314932a92730839478c41862083102),(59,p 0x659314932a92730839468c41852082902),(447,p 0x65931492aa92730839468c41852082902),(59,p 0x65931492aa92730839468a41852082902),(447,p 0x65931492a990730739468a41852082902),(1785,p 0x19294a2239ce),(149,p 0xa52839ce)] ?_
  decide +kernel

theorem step15963 : Forces 13 101 8 [1,0,4,7,3,6,0,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939841ca1ce4162882),(1,p 0x1964c5249a641cc1ce5122082),(1,p 0x3262944d11ce60e1882)] ?_
  decide +kernel

theorem step15964 : Forces 13 101 8 [1,0,4,0,3,6,7,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step15965 : Forces 13 101 8 [1,0,4,0,3,6,0,7,5,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step15966 : Forces 13 101 8 [1,0,4,0,3,6,0,0,5,7,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step15967 : Forces 13 101 8 [1,0,4,0,3,6,0,0,5,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7321 : Forces 13 101 7 [1,0,4,0,3,6,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step15961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15962⟩, True.intro⟩, step15963⟩, True.intro⟩, True.intro⟩, step15964⟩, step15965⟩, True.intro⟩, step15966⟩, step15967⟩, True.intro⟩
  decide +kernel

theorem step15968 : Forces 13 101 8 [1,0,4,0,3,0,6,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step75981 : Forces 13 101 10 [1,7,4,0,3,0,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step75982 : Forces 13 101 10 [1,7,4,9,3,0,6,0,5,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75983 : Forces 13 101 10 [1,7,4,0,3,9,6,0,5,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step75984 : Forces 13 101 10 [1,7,4,0,3,0,6,9,5,0,0,2] [] Required := by
  refine priced 9996 [(345,p 0x32c98a48c520528e4c931478c41852082902),(345,p 0x32c98a48c520528e4c931468a41852082902),(344,p 0x32c98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step136031 : Forces 13 101 11 [1,7,4,0,3,0,6,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136032 : Forces 13 101 11 [1,7,4,10,3,0,6,0,5,9,0,2] [] Required := by
  refine collision 2 4 8 10 14 ?_
  decide +kernel

theorem step136033 : Forces 13 101 11 [1,7,4,0,3,10,6,0,5,9,0,2] [] Required := by
  refine priced 80 [(1,p 0x19316a18b499290714830a41478e41862083102),(6,p 0x19316a18b495290710830841478c41852082902),(18,p 0xc5ac4210)] ?_
  decide +kernel

theorem step136034 : Forces 13 101 11 [1,7,4,0,3,0,6,10,5,9,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step136035 : Forces 13 101 11 [1,7,4,0,3,0,6,0,5,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75985 : Forces 13 101 10 [1,7,4,0,3,0,6,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step136031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136032⟩, True.intro⟩, step136033⟩, True.intro⟩, step136034⟩, True.intro⟩, True.intro⟩, step136035⟩, True.intro⟩
  decide +kernel

theorem step75986 : Forces 13 101 10 [1,7,4,0,3,0,6,0,5,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35775 : Forces 13 101 9 [1,7,4,0,3,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step75981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75982⟩, True.intro⟩, step75983⟩, True.intro⟩, step75984⟩, True.intro⟩, step75985⟩, step75986⟩, True.intro⟩
  decide +kernel

theorem step15969 : Forces 13 101 8 [1,7,4,0,3,0,6,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step35775
  decide +kernel

theorem step15970 : Forces 13 101 8 [1,0,4,7,3,0,6,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a499250726418a1cc4162882),(1,p 0x32c98a493250722398a18c4122082),(1,p 0x64c528990838f18c50e1882)] ?_
  decide +kernel

theorem step15971 : Forces 13 101 8 [1,0,4,0,3,7,6,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step15972 : Forces 13 101 8 [1,0,4,0,3,0,6,7,5,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step15973 : Forces 13 101 8 [1,0,4,0,3,0,6,0,5,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step35776 : Forces 13 101 9 [1,0,4,0,3,0,6,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step35777 : Forces 13 101 9 [1,8,4,0,3,0,6,0,5,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35778 : Forces 13 101 9 [1,0,4,8,3,0,6,0,5,0,7,2] [] Required := by
  refine priced 10002 [(484,p 0x1931492e4a0e4c7314398818c3162882),(322,p 0xc98a495250726398a18c4122082),(646,p 0xc98a493250722318a18c4122082),(161,p 0x421018c60a1082)] ?_
  decide +kernel

theorem step35779 : Forces 13 101 9 [1,0,4,0,3,8,6,0,5,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x1931492e520e250612828f1c83162882),(1,p 0xc98a493250710830b14830e1882),(1,p 0x294a0e1882)] ?_
  decide +kernel

theorem step35780 : Forces 13 101 9 [1,0,4,0,3,0,6,8,5,0,7,2] [] Required := by
  refine priced 10000 [(577,p 0x19314918a40c51c992628f1883162882),(192,p 0x19314918a40c51c992628d1883162882),(769,p 0x294a0e630910830e1882),(97,p 0xc630910830e1882),(96,p 0x18c60e1882)] ?_
  decide +kernel

theorem step35781 : Forces 13 101 9 [1,0,4,0,3,0,6,0,5,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step15974 : Forces 13 101 8 [1,0,4,0,3,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step35776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35777⟩, True.intro⟩, step35778⟩, True.intro⟩, step35779⟩, True.intro⟩, step35780⟩, True.intro⟩, step35781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7322 : Forces 13 101 7 [1,0,4,0,3,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step15968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15969⟩, True.intro⟩, step15970⟩, True.intro⟩, step15971⟩, True.intro⟩, step15972⟩, True.intro⟩, step15973⟩, step15974⟩, True.intro⟩
  decide +kernel

theorem step7323 : Forces 13 101 7 [1,0,4,0,3,0,0,6,5,0,0,2] [] Required := by
  refine priced 10002 [(645,p 0xcb2629231482a992628f1883162882),(323,p 0xcb2629231482a990628d1483162882),(322,p 0x32529418c60e1882)] ?_
  decide +kernel

theorem step7324 : Forces 13 101 7 [1,0,4,0,3,0,0,0,5,6,0,2] [] Required := by
  refine priced 10002 [(131,p 0xc98b50c5a4caea94628f1c831a3082),(185,p 0xc98b50c5a4caaa92628f1c831a3082),(703,p 0xc98b50c5a4aa678e628b1483122082),(453,p 0xc98b50c5a4aa278e628b10830e1882),(101,p 0x18b5933cf18c50e1882),(102,p 0x18b5913cd18c50e1882)] ?_
  decide +kernel

theorem step15975 : Forces 13 101 8 [1,0,4,0,3,0,0,0,5,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step15976 : Forces 13 101 8 [1,7,4,0,3,0,0,0,5,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15977 : Forces 13 101 8 [1,0,4,7,3,0,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step75987 : Forces 13 101 10 [1,0,4,0,3,7,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step75988 : Forces 13 101 10 [1,9,4,0,3,7,0,0,5,0,6,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step75989 : Forces 13 101 10 [1,0,4,9,3,7,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step212893 : Forces 13 101 12 [1,0,4,0,3,7,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step212894 : Forces 13 101 12 [1,11,4,0,3,7,9,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step212895 : Forces 13 101 12 [1,0,4,11,3,7,9,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step212896 : Forces 13 101 12 [1,0,4,0,3,7,9,11,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step212897 : Forces 13 101 12 [1,0,4,0,3,7,9,0,5,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step136036 : Forces 13 101 11 [1,0,4,0,3,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step212893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step212894⟩, True.intro⟩, step212895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212896⟩, True.intro⟩, step212897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75990 : Forces 13 101 10 [1,0,4,0,3,7,9,0,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step136036
  decide +kernel

theorem step75991 : Forces 13 101 10 [1,0,4,0,3,7,0,9,5,0,6,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step75992 : Forces 13 101 10 [1,0,4,0,3,7,0,0,5,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728b14830e1882)] ?_
  decide +kernel

theorem step35782 : Forces 13 101 9 [1,0,4,0,3,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step75987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75988⟩, True.intro⟩, step75989⟩, True.intro⟩, True.intro⟩, step75990⟩, step75991⟩, True.intro⟩, step75992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15978 : Forces 13 101 8 [1,0,4,0,3,7,0,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step35782
  decide +kernel

theorem step75993 : Forces 13 101 10 [1,0,4,0,3,0,7,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step212898 : Forces 13 101 12 [1,9,4,0,3,0,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212899 : Forces 13 101 12 [1,9,4,11,3,0,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212900 : Forces 13 101 12 [1,9,4,0,3,11,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step305666 : Forces 13 101 13 [1,9,4,0,3,0,7,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305667 : Forces 13 101 13 [1,9,4,12,3,0,7,11,5,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step449949 : Forces 13 101 18 [1,9,4,0,3,12,7,11,5,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449950 : Forces 13 101 18 [1,9,4,17,3,12,7,11,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step449951 : Forces 13 101 18 [1,9,4,0,3,12,7,11,5,17,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step446859 : Forces 13 101 17 [1,9,4,0,3,12,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step449949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438861 : Forces 13 101 16 [1,9,4,0,3,12,7,11,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step446859
  decide +kernel

theorem step419167 : Forces 13 101 15 [1,9,4,0,3,12,7,11,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step438861
  decide +kernel

theorem step378520 : Forces 13 101 14 [1,9,4,0,3,12,7,11,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step419167
  decide +kernel

theorem step305668 : Forces 13 101 13 [1,9,4,0,3,12,7,11,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step378520
  decide +kernel

theorem step305669 : Forces 13 101 13 [1,9,4,0,3,0,7,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step212901 : Forces 13 101 12 [1,9,4,0,3,0,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step305666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305667⟩, True.intro⟩, step305668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212902 : Forces 13 101 12 [1,9,4,0,3,0,7,0,5,11,6,2] [] Required := by
  refine priced 5001 [(278,p 0x2a4a0e44731468a41852082902),(833,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step136037 : Forces 13 101 11 [1,9,4,0,3,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step212898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212899⟩, True.intro⟩, step212900⟩, True.intro⟩, step212901⟩, True.intro⟩, step212902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75994 : Forces 13 101 10 [1,9,4,0,3,0,7,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step136037
  decide +kernel

theorem step75995 : Forces 13 101 10 [1,0,4,9,3,0,7,0,5,0,6,2] [] Required := by
  refine priced 10000 [(833,p 0xc98a499250726418a1cc4162882),(417,p 0xc98a49325071e398a18c4162882)] ?_
  decide +kernel

theorem step136038 : Forces 13 101 11 [1,0,4,0,3,9,7,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step378521 : Forces 13 101 14 [1,10,4,0,3,9,7,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step378522 : Forces 13 101 14 [1,10,4,13,3,9,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step378523 : Forces 13 101 14 [1,10,4,0,3,9,7,13,5,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a40a51c78c41852082902),(1,p 0x5294)] ?_
  decide +kernel

theorem step378524 : Forces 13 101 14 [1,10,4,0,3,9,7,0,5,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step305670 : Forces 13 101 13 [1,10,4,0,3,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step378521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378523⟩, True.intro⟩, step378524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212903 : Forces 13 101 12 [1,10,4,0,3,9,7,0,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305670
  decide +kernel

theorem step136039 : Forces 13 101 11 [1,10,4,0,3,9,7,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step212903
  decide +kernel

theorem step136040 : Forces 13 101 11 [1,0,4,10,3,9,7,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step136041 : Forces 13 101 11 [1,0,4,0,3,9,7,10,5,0,6,2] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a38f1c83162882),(834,p 0xe1882)] ?_
  decide +kernel

theorem step136042 : Forces 13 101 11 [1,0,4,0,3,9,7,0,5,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step75996 : Forces 13 101 10 [1,0,4,0,3,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step136038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136039⟩, True.intro⟩, step136040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136041⟩, True.intro⟩, step136042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75997 : Forces 13 101 10 [1,0,4,0,3,0,7,9,5,0,6,2] [] Required := by
  refine priced 2000 [(14,p 0x19314918a40c51ca9262932483224082),(141,p 0x19314918a40c51c992628f1883162882),(14,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step75998 : Forces 13 101 10 [1,0,4,0,3,0,7,0,5,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step35783 : Forces 13 101 9 [1,0,4,0,3,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step75993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75994⟩, True.intro⟩, step75995⟩, True.intro⟩, step75996⟩, True.intro⟩, step75997⟩, True.intro⟩, step75998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15979 : Forces 13 101 8 [1,0,4,0,3,0,7,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step35783
  decide +kernel

theorem step15980 : Forces 13 101 8 [1,0,4,0,3,0,0,7,5,0,6,2] [] Required := by
  refine priced 10000 [(588,p 0x32629231482e992628d1883162882),(392,p 0x326292314826990628d1883162882),(196,p 0x79a318a10840e1882),(197,p 0xf18c60e1882),(294,p 0xa1082)] ?_
  decide +kernel

theorem step15981 : Forces 13 101 8 [1,0,4,0,3,0,0,0,5,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x9a278c628b14830e1882),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step7325 : Forces 13 101 7 [1,0,4,0,3,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step15975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15976⟩, True.intro⟩, step15977⟩, True.intro⟩, step15978⟩, step15979⟩, step15980⟩, True.intro⟩, step15981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2922 : Forces 13 101 6 [1,0,4,0,3,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step7318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7319⟩, True.intro⟩, step7320⟩, True.intro⟩, step7321⟩, step7322⟩, step7323⟩, True.intro⟩, step7324⟩, step7325⟩, True.intro⟩
  decide +kernel

end Pure13L101
