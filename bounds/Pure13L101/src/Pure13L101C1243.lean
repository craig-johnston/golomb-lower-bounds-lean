import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7744 : Forces 13 101 7 [1,0,0,0,0,3,0,0,4,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step7745 : Forces 13 101 7 [1,6,0,0,0,3,0,0,4,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step37307 : Forces 13 101 9 [1,0,6,0,0,3,0,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step138909 : Forces 13 101 11 [1,8,6,0,0,3,0,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step138910 : Forces 13 101 11 [1,8,6,10,0,3,0,0,4,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step216029 : Forces 13 101 12 [1,8,6,0,10,3,0,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step216030 : Forces 13 101 12 [1,8,6,11,10,3,0,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step216031 : Forces 13 101 12 [1,8,6,0,10,3,11,0,4,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step216032 : Forces 13 101 12 [1,8,6,0,10,3,0,11,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step216033 : Forces 13 101 12 [1,8,6,0,10,3,0,0,4,11,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step138911 : Forces 13 101 11 [1,8,6,0,10,3,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step216029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216030⟩, True.intro⟩, True.intro⟩, step216031⟩, step216032⟩, True.intro⟩, step216033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216034 : Forces 13 101 12 [1,8,6,0,0,3,10,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step216035 : Forces 13 101 12 [1,8,6,11,0,3,10,0,4,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x32629254941c4a0c3c62903146),(527,p 0x3262924c941c4a0c3c62903146),(526,p 0x193149264a0e25061e3148)] ?_
  decide +kernel

theorem step216036 : Forces 13 101 12 [1,8,6,0,11,3,10,0,4,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step216037 : Forces 13 101 12 [1,8,6,0,0,3,10,11,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step216038 : Forces 13 101 12 [1,8,6,0,0,3,10,0,4,11,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step138912 : Forces 13 101 11 [1,8,6,0,0,3,10,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step216034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216035⟩, step216036⟩, True.intro⟩, True.intro⟩, step216037⟩, True.intro⟩, step216038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138913 : Forces 13 101 11 [1,8,6,0,0,3,0,10,4,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step138914 : Forces 13 101 11 [1,8,6,0,0,3,0,0,4,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step78598 : Forces 13 101 10 [1,8,6,0,0,3,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step138909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138910⟩, step138911⟩, True.intro⟩, step138912⟩, step138913⟩, True.intro⟩, step138914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37308 : Forces 13 101 9 [1,8,6,0,0,3,0,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step78598
  decide +kernel

theorem step37309 : Forces 13 101 9 [1,0,6,8,0,3,0,0,4,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x32629255324e61e314818a3122082),(1,p 0x3262924d324e61a314818a3122082)] ?_
  decide +kernel

theorem step78599 : Forces 13 101 10 [1,0,6,0,8,3,0,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step308870 : Forces 13 101 13 [1,9,6,0,8,3,0,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step308871 : Forces 13 101 13 [1,9,6,12,8,3,0,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step308872 : Forces 13 101 13 [1,9,6,0,8,3,12,0,4,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step308873 : Forces 13 101 13 [1,9,6,0,8,3,0,12,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step308874 : Forces 13 101 13 [1,9,6,0,8,3,0,0,4,12,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step216039 : Forces 13 101 12 [1,9,6,0,8,3,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step308870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308871⟩, True.intro⟩, True.intro⟩, step308872⟩, step308873⟩, True.intro⟩, step308874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138915 : Forces 13 101 11 [1,9,6,0,8,3,0,0,4,0,5,2] [] Required := by
  refine advance 4 6 ?_ step216039
  decide +kernel

theorem step78600 : Forces 13 101 10 [1,9,6,0,8,3,0,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step138915
  decide +kernel

theorem step78601 : Forces 13 101 10 [1,0,6,9,8,3,0,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step138916 : Forces 13 101 11 [1,0,6,0,8,3,9,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step138917 : Forces 13 101 11 [1,10,6,0,8,3,9,0,4,0,5,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step138918 : Forces 13 101 11 [1,0,6,10,8,3,9,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step138919 : Forces 13 101 11 [1,0,6,0,8,3,9,10,4,0,5,2] [] Required := by
  refine priced 10007 [(233,p 0xc98a48c520628e314614a29320831e3882),(814,p 0xc98a48d1083122082),(348,p 0xc94a48910830e1882)] ?_
  decide +kernel

theorem step138920 : Forces 13 101 11 [1,0,6,0,8,3,9,0,4,10,5,2] [] Required := by
  refine priced 50 [(2,p 0x15250712830f1883122082),(3,p 0x13250710830d1083122082),(1,p 0x13250710830b10830e1882),(3,p 0x13210710830b10830e1882),(1,p 0x13210710830910830e1882)] ?_
  decide +kernel

theorem step78602 : Forces 13 101 10 [1,0,6,0,8,3,9,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step138916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138917⟩, True.intro⟩, step138918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138919⟩, True.intro⟩, step138920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78603 : Forces 13 101 10 [1,0,6,0,8,3,0,9,4,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e612728d1883162882),(555,p 0x19314918a41324e612728d1883122082),(1111,p 0xa1082)] ?_
  decide +kernel

theorem step78604 : Forces 13 101 10 [1,0,6,0,8,3,0,0,4,9,5,2] [] Required := by
  refine priced 10001 [(1364,p 0x5d11ce60e728d14830e1882),(454,p 0x1344739839ca18840e1882),(455,p 0x9a239cc14840e1882),(454,p 0x89e39cc14840a1082)] ?_
  decide +kernel

theorem step37310 : Forces 13 101 9 [1,0,6,0,8,3,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step78599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78600⟩, True.intro⟩, step78601⟩, True.intro⟩, True.intro⟩, step78602⟩, step78603⟩, True.intro⟩, step78604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78605 : Forces 13 101 10 [1,0,6,0,0,3,8,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step308875 : Forces 13 101 13 [1,9,6,0,0,3,8,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step308876 : Forces 13 101 13 [1,9,6,12,0,3,8,0,4,0,5,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c62903146),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step308877 : Forces 13 101 13 [1,9,6,0,12,3,8,0,4,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step308878 : Forces 13 101 13 [1,9,6,0,0,3,8,12,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step308879 : Forces 13 101 13 [1,9,6,0,0,3,8,0,4,12,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step216040 : Forces 13 101 12 [1,9,6,0,0,3,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step308875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308876⟩, step308877⟩, True.intro⟩, True.intro⟩, step308878⟩, True.intro⟩, step308879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138921 : Forces 13 101 11 [1,9,6,0,0,3,8,0,4,0,5,2] [] Required := by
  refine advance 5 7 ?_ step216040
  decide +kernel

theorem step78606 : Forces 13 101 10 [1,9,6,0,0,3,8,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step138921
  decide +kernel

theorem step78607 : Forces 13 101 10 [1,0,6,9,0,3,8,0,4,0,5,2] [] Required := by
  refine priced 10002 [(185,p 0x1931492a4a0e250622394818a3122082),(185,p 0x1931492a4a0e25061e314818a3122082),(186,p 0x1931492a4a0e25061e314814a3122082),(370,p 0x193149264a0e25061e314814a3122082),(370,p 0xc98a493250710830f18a4122082),(185,p 0xc96a493250710830f18a4122082),(186,p 0xc94a493250710830f18a4122082)] ?_
  decide +kernel

theorem step138922 : Forces 13 101 11 [1,0,6,0,9,3,8,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step138923 : Forces 13 101 11 [1,10,6,0,9,3,8,0,4,0,5,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step138924 : Forces 13 101 11 [1,0,6,10,9,3,8,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step138925 : Forces 13 101 11 [1,0,6,0,9,3,8,10,4,0,5,2] [] Required := by
  refine priced 10007 [(233,p 0xc98a48c520628e314614a29320831e3882),(814,p 0xc98a48d1083122082),(348,p 0xc94a48910830e1882)] ?_
  decide +kernel

theorem step138926 : Forces 13 101 11 [1,0,6,0,9,3,8,0,4,10,5,2] [] Required := by
  refine priced 50 [(2,p 0x15250712830f1883122082),(3,p 0x13250710830d1083122082),(1,p 0x13250710830b10830e1882),(3,p 0x13210710830b10830e1882),(1,p 0x13210710830910830e1882)] ?_
  decide +kernel

theorem step78608 : Forces 13 101 10 [1,0,6,0,9,3,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step138922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138923⟩, True.intro⟩, step138924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138925⟩, True.intro⟩, step138926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78609 : Forces 13 101 10 [1,0,6,0,0,3,8,9,4,0,5,2] [] Required := by
  refine priced 10001 [(735,p 0x64c524529044d1883122082),(441,p 0x3262923cd1083122082),(442,p 0x325a923c910830e1882),(294,p 0x34910830e1882)] ?_
  decide +kernel

theorem step78610 : Forces 13 101 10 [1,0,6,0,0,3,8,0,4,9,5,2] [] Required := by
  refine priced 10000 [(476,p 0x54941c4a0c44f1883122082),(238,p 0x54941c4a0c3cd1083122082),(476,p 0x4c941c420c3cd1083122082),(715,p 0x44841c420c3c910830e1882)] ?_
  decide +kernel

theorem step37311 : Forces 13 101 9 [1,0,6,0,0,3,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step78605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78606⟩, True.intro⟩, step78607⟩, step78608⟩, True.intro⟩, True.intro⟩, step78609⟩, True.intro⟩, step78610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78611 : Forces 13 101 10 [1,0,6,0,0,3,0,8,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step216041 : Forces 13 101 12 [1,9,6,0,0,3,0,8,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step216042 : Forces 13 101 12 [1,9,6,11,0,3,0,8,4,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629229482649cc3c62903146)] ?_
  decide +kernel

theorem step216043 : Forces 13 101 12 [1,9,6,0,11,3,0,8,4,0,5,2] [] Required := by
  refine priced 9999 [(123,p 0xc98a48c520992730939478c41862083102),(124,p 0xc98a48c520992730939468c41862083102),(741,p 0xc98a48c520992730939468c41842082102),(123,p 0xc98a48c520992730839468c41842082102)] ?_
  decide +kernel

theorem step380897 : Forces 13 101 14 [1,9,6,0,0,3,11,8,4,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step380898 : Forces 13 101 14 [1,9,6,13,0,3,11,8,4,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step380899 : Forces 13 101 14 [1,9,6,0,13,3,11,8,4,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step380900 : Forces 13 101 14 [1,9,6,0,0,3,11,8,4,13,5,2] [] Required := by
  refine collision 5 8 8 11 22 ?_
  decide +kernel

theorem step308880 : Forces 13 101 13 [1,9,6,0,0,3,11,8,4,0,5,2] [] Required := by
  refine splitGap ?_ step380897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380898⟩, step380899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216044 : Forces 13 101 12 [1,9,6,0,0,3,11,8,4,0,5,2] [] Required := by
  refine advance 7 9 ?_ step308880
  decide +kernel

theorem step216045 : Forces 13 101 12 [1,9,6,0,0,3,0,8,4,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step138927 : Forces 13 101 11 [1,9,6,0,0,3,0,8,4,0,5,2] [] Required := by
  refine splitGap ?_ step216041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216042⟩, step216043⟩, True.intro⟩, step216044⟩, True.intro⟩, True.intro⟩, step216045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78612 : Forces 13 101 10 [1,9,6,0,0,3,0,8,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step138927
  decide +kernel

theorem step78613 : Forces 13 101 10 [1,0,6,9,0,3,0,8,4,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622314818a3122082),(1,p 0x19314914a41324e622314818a3122082)] ?_
  decide +kernel

theorem step78614 : Forces 13 101 10 [1,0,6,0,9,3,0,8,4,0,5,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step78615 : Forces 13 101 10 [1,0,6,0,0,3,9,8,4,0,5,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step78616 : Forces 13 101 10 [1,0,6,0,0,3,0,8,4,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step37312 : Forces 13 101 9 [1,0,6,0,0,3,0,8,4,0,5,2] [] Required := by
  refine splitGap ?_ step78611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78612⟩, True.intro⟩, step78613⟩, step78614⟩, True.intro⟩, step78615⟩, True.intro⟩, True.intro⟩, step78616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37313 : Forces 13 101 9 [1,0,6,0,0,3,0,0,4,8,5,2] [] Required := by
  refine priced 10001 [(143,p 0xcaa51cc44f1c83122082),(571,p 0xaa641cc3cd1883122082),(572,p 0xaa241cc3cd10830e1882),(285,p 0xa9e39cc34910830e1882),(572,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step16739 : Forces 13 101 8 [1,0,6,0,0,3,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step37307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37308⟩, True.intro⟩, step37309⟩, step37310⟩, True.intro⟩, step37311⟩, step37312⟩, True.intro⟩, step37313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7746 : Forces 13 101 7 [1,0,6,0,0,3,0,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16739
  decide +kernel

theorem step37314 : Forces 13 101 9 [1,0,0,6,0,3,0,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step138928 : Forces 13 101 11 [1,8,0,6,0,3,0,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138929 : Forces 13 101 11 [1,8,10,6,0,3,0,0,4,0,5,2] [] Required := by
  refine priced 9998 [(667,p 0x64c524ba649cc3c72903146),(666,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step216046 : Forces 13 101 12 [1,8,0,6,10,3,0,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step216047 : Forces 13 101 12 [1,8,11,6,10,3,0,0,4,0,5,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step216048 : Forces 13 101 12 [1,8,0,6,10,3,11,0,4,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step216049 : Forces 13 101 12 [1,8,0,6,10,3,0,11,4,0,5,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730839439c834618830c2),(833,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step216050 : Forces 13 101 12 [1,8,0,6,10,3,0,0,4,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step138930 : Forces 13 101 11 [1,8,0,6,10,3,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step216046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216048⟩, step216049⟩, True.intro⟩, step216050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138931 : Forces 13 101 11 [1,8,0,6,0,3,10,0,4,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step216051 : Forces 13 101 12 [1,8,0,6,0,3,0,10,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216052 : Forces 13 101 12 [1,8,11,6,0,3,0,10,4,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629229482649cc3c62903146)] ?_
  decide +kernel

theorem step216053 : Forces 13 101 12 [1,8,0,6,11,3,0,10,4,0,5,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step216054 : Forces 13 101 12 [1,8,0,6,0,3,11,10,4,0,5,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step216055 : Forces 13 101 12 [1,8,0,6,0,3,0,10,4,11,5,2] [] Required := by
  refine priced 9997 [(235,p 0x1528e626414834618830c2),(118,p 0x1524e622394834618830c2),(823,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step138932 : Forces 13 101 11 [1,8,0,6,0,3,0,10,4,0,5,2] [] Required := by
  refine splitGap ?_ step216051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216052⟩, True.intro⟩, step216053⟩, True.intro⟩, step216054⟩, True.intro⟩, True.intro⟩, step216055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138933 : Forces 13 101 11 [1,8,0,6,0,3,0,0,4,10,5,2] [] Required := by
  refine priced 9999 [(625,p 0x65324e61e394834418820c2),(625,p 0x55320e61e394824418820c2),(312,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step78617 : Forces 13 101 10 [1,8,0,6,0,3,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step138928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138929⟩, True.intro⟩, step138930⟩, True.intro⟩, step138931⟩, step138932⟩, True.intro⟩, step138933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37315 : Forces 13 101 9 [1,8,0,6,0,3,0,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step78617
  decide +kernel

theorem step37316 : Forces 13 101 9 [1,0,8,6,0,3,0,0,4,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x32629255324e61e314818a3122082),(1,p 0x3262924d324e61a314818a3122082)] ?_
  decide +kernel

theorem step37317 : Forces 13 101 9 [1,0,0,6,8,3,0,0,4,0,5,2] [] Required := by
  refine priced 9998 [(952,p 0x32629265324e61072873906962882),(238,p 0xc98a4933c739848a1082),(953,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step37318 : Forces 13 101 9 [1,0,0,6,0,3,8,0,4,0,5,2] [] Required := by
  refine priced 10003 [(312,p 0x32629254941c4a0c3c72906922082),(626,p 0x32629254941c4a0c3c72904922082),(312,p 0x3262924c941c4a0c3c72904922082),(313,p 0x325a924c941c420c3c72904922082),(312,p 0xa1082)] ?_
  decide +kernel

theorem step37319 : Forces 13 101 9 [1,0,0,6,0,3,0,8,4,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc3c72906922082)] ?_
  decide +kernel

theorem step37320 : Forces 13 101 9 [1,0,0,6,0,3,0,0,4,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0xcaa49cc4472906922082),(555,p 0x9a641cc3c62904922082),(556,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step16740 : Forces 13 101 8 [1,0,0,6,0,3,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step37314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37315⟩, step37316⟩, True.intro⟩, step37317⟩, True.intro⟩, step37318⟩, step37319⟩, True.intro⟩, step37320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7747 : Forces 13 101 7 [1,0,0,6,0,3,0,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16740
  decide +kernel

theorem step37321 : Forces 13 101 9 [1,0,0,0,6,3,0,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step37322 : Forces 13 101 9 [1,8,0,0,6,3,0,0,4,0,5,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step138934 : Forces 13 101 11 [1,0,8,0,6,3,0,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step308881 : Forces 13 101 13 [1,10,8,0,6,3,0,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step308882 : Forces 13 101 13 [1,10,8,12,6,3,0,0,4,0,5,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step380901 : Forces 13 101 14 [1,10,8,0,6,3,12,0,4,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step380902 : Forces 13 101 14 [1,10,8,13,6,3,12,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step380903 : Forces 13 101 14 [1,10,8,0,6,3,12,13,4,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52078c41842082102)] ?_
  decide +kernel

theorem step380904 : Forces 13 101 14 [1,10,8,0,6,3,12,0,4,13,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step308883 : Forces 13 101 13 [1,10,8,0,6,3,12,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step380901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380903⟩, True.intro⟩, step380904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308884 : Forces 13 101 13 [1,10,8,0,6,3,0,12,4,0,5,2] [] Required := by
  refine priced 9999 [(222,p 0xc98a48c520992730939478c41862083102),(667,p 0xc98a48c520992730939468c41842082102),(222,p 0xc98a48c520992730839468c41842082102)] ?_
  decide +kernel

theorem step308885 : Forces 13 101 13 [1,10,8,0,6,3,0,0,4,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step216056 : Forces 13 101 12 [1,10,8,0,6,3,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step308881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308882⟩, True.intro⟩, True.intro⟩, step308883⟩, step308884⟩, True.intro⟩, step308885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138935 : Forces 13 101 11 [1,10,8,0,6,3,0,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step216056
  decide +kernel

theorem step138936 : Forces 13 101 11 [1,0,8,10,6,3,0,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step216057 : Forces 13 101 12 [1,0,8,0,6,3,10,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step216058 : Forces 13 101 12 [1,11,8,0,6,3,10,0,4,0,5,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step216059 : Forces 13 101 12 [1,0,8,11,6,3,10,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step216060 : Forces 13 101 12 [1,0,8,0,6,3,10,11,4,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x326292314814a38f1c83162882),(909,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step216061 : Forces 13 101 12 [1,0,8,0,6,3,10,0,4,11,5,2] [] Required := by
  refine priced 10001 [(312,p 0x2a4a0e210610828d18830e1882),(1251,p 0x13210710830d14830e1882),(937,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step138937 : Forces 13 101 11 [1,0,8,0,6,3,10,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step216057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216058⟩, True.intro⟩, step216059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216060⟩, True.intro⟩, step216061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138938 : Forces 13 101 11 [1,0,8,0,6,3,0,10,4,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x19314918a41324e612728f1883162882),(357,p 0x19314918a41324e610728d18830e1882),(358,p 0x294a0a1082)] ?_
  decide +kernel

theorem step138939 : Forces 13 101 11 [1,0,8,0,6,3,0,0,4,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x55120e60e728d14830e1882),(1,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step78618 : Forces 13 101 10 [1,0,8,0,6,3,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step138934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138935⟩, True.intro⟩, step138936⟩, True.intro⟩, True.intro⟩, step138937⟩, step138938⟩, True.intro⟩, step138939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37323 : Forces 13 101 9 [1,0,8,0,6,3,0,0,4,0,5,2] [] Required := by
  refine advance 4 6 ?_ step78618
  decide +kernel

theorem step37324 : Forces 13 101 9 [1,0,0,8,6,3,0,0,4,0,5,2] [] Required := by
  refine priced 9998 [(952,p 0x32629265324e61072873906962882),(238,p 0xc98a4933c739848a1082),(953,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step37325 : Forces 13 101 9 [1,0,0,0,6,3,8,0,4,0,5,2] [] Required := by
  refine priced 10005 [(189,p 0x32629264c41c620c2d052679e3882),(283,p 0x32629264a41c4a0c25051e79a3082),(660,p 0xc98a49325071a48e1882),(849,p 0x38a1082),(283,p 0xa1082)] ?_
  decide +kernel

theorem step37326 : Forces 13 101 9 [1,0,0,0,6,3,0,8,4,0,5,2] [] Required := by
  refine priced 10001 [(38,p 0x32629231482a49cc24e5226962882),(840,p 0x32629231482649cc24e51a6962882),(229,p 0x32629231482649cc20e51a58e1882),(76,p 0x839c38a1082)] ?_
  decide +kernel

theorem step37327 : Forces 13 101 9 [1,0,0,0,6,3,0,0,4,8,5,2] [] Required := by
  refine priced 10001 [(19,p 0xcb259cc28e52679e3882),(114,p 0xca649cc20e51e7962882),(492,p 0xca649cc20e51e5962882),(227,p 0x9a239cc1ce51a58e1882),(890,p 0x4d11ce61638e1882),(228,p 0x44f1ce61638a1082)] ?_
  decide +kernel

theorem step16741 : Forces 13 101 8 [1,0,0,0,6,3,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step37321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37322⟩, step37323⟩, step37324⟩, True.intro⟩, True.intro⟩, step37325⟩, step37326⟩, True.intro⟩, step37327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7748 : Forces 13 101 7 [1,0,0,0,6,3,0,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16741
  decide +kernel

theorem step37328 : Forces 13 101 9 [1,0,0,0,0,3,6,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step37329 : Forces 13 101 9 [1,8,0,0,0,3,6,0,4,0,5,2] [] Required := by
  refine collision 0 2 5 7 9 ?_
  decide +kernel

theorem step138940 : Forces 13 101 11 [1,0,8,0,0,3,6,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step308886 : Forces 13 101 13 [1,10,8,0,0,3,6,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step308887 : Forces 13 101 13 [1,10,8,12,0,3,6,0,4,0,5,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c62903146),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step380905 : Forces 13 101 14 [1,10,8,0,12,3,6,0,4,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step380906 : Forces 13 101 14 [1,10,8,13,12,3,6,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step380907 : Forces 13 101 14 [1,10,8,0,12,3,6,13,4,0,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step380908 : Forces 13 101 14 [1,10,8,0,12,3,6,0,4,13,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step308888 : Forces 13 101 13 [1,10,8,0,12,3,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step380905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380907⟩, True.intro⟩, step380908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308889 : Forces 13 101 13 [1,10,8,0,0,3,6,12,4,0,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step308890 : Forces 13 101 13 [1,10,8,0,0,3,6,0,4,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step216062 : Forces 13 101 12 [1,10,8,0,0,3,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step308886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308887⟩, step308888⟩, True.intro⟩, True.intro⟩, step308889⟩, True.intro⟩, step308890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138941 : Forces 13 101 11 [1,10,8,0,0,3,6,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step216062
  decide +kernel

theorem step138942 : Forces 13 101 11 [1,0,8,10,0,3,6,0,4,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1931492a4a0e25062239481ca3122082),(2,p 0x1931492a4a0e25061e314814a3122082),(1,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step138943 : Forces 13 101 11 [1,0,8,0,10,3,6,0,4,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xc98a493250712830f1883122082),(1000,p 0xc98a493250712830d10830e1882)] ?_
  decide +kernel

theorem step138944 : Forces 13 101 11 [1,0,8,0,0,3,6,10,4,0,5,2] [] Required := by
  refine priced 10007 [(233,p 0x19314918a40c51c628c55320831e3882),(814,p 0x3262923cd1083122082),(348,p 0x3252923c910830e1882)] ?_
  decide +kernel

theorem step138945 : Forces 13 101 11 [1,0,8,0,0,3,6,0,4,10,5,2] [] Required := by
  refine priced 50 [(2,p 0x54941c4a0c3cf1883122082),(3,p 0x4c941c420c3cd1083122082),(1,p 0x4c941c420c3cb10830e1882),(3,p 0x4c841c420c3cb10830e1882),(1,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step78619 : Forces 13 101 10 [1,0,8,0,0,3,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step138940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138941⟩, True.intro⟩, step138942⟩, step138943⟩, True.intro⟩, True.intro⟩, step138944⟩, True.intro⟩, step138945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37330 : Forces 13 101 9 [1,0,8,0,0,3,6,0,4,0,5,2] [] Required := by
  refine advance 5 7 ?_ step78619
  decide +kernel

theorem step37331 : Forces 13 101 9 [1,0,0,8,0,3,6,0,4,0,5,2] [] Required := by
  refine priced 10003 [(312,p 0x32629254941c4a0c3c72906922082),(626,p 0x32629254941c4a0c3c72904922082),(312,p 0x3262924c941c4a0c3c72904922082),(313,p 0x325a924c941c420c3c72904922082),(312,p 0xa1082)] ?_
  decide +kernel

theorem step37332 : Forces 13 101 9 [1,0,0,0,8,3,6,0,4,0,5,2] [] Required := by
  refine priced 10005 [(189,p 0x32629264c41c620c2d052679e3882),(283,p 0x32629264a41c4a0c25051e79a3082),(660,p 0xc98a49325071a48e1882),(849,p 0x38a1082),(283,p 0xa1082)] ?_
  decide +kernel

theorem step37333 : Forces 13 101 9 [1,0,0,0,0,3,6,8,4,0,5,2] [] Required := by
  refine priced 9999 [(86,p 0x326292314818a38c518ca68a24082),(29,p 0x326292314818a38c5189a68a24082),(86,p 0x326292314818a38c51899e79e3882),(891,p 0x64c52479a4922082),(431,p 0xc52869638e1882)] ?_
  decide +kernel

theorem step37334 : Forces 13 101 9 [1,0,0,0,0,3,6,0,4,8,5,2] [] Required := by
  refine priced 10000 [(183,p 0xc94838941889e5922082),(1056,p 0x992838841879a4922082),(183,p 0x992838841879a48e1882),(275,p 0x4c841c79a38e1882),(46,p 0x4c841c69638e1882),(275,p 0x4c841c69638a1082)] ?_
  decide +kernel

theorem step16742 : Forces 13 101 8 [1,0,0,0,0,3,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step37328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37329⟩, step37330⟩, step37331⟩, step37332⟩, True.intro⟩, True.intro⟩, step37333⟩, True.intro⟩, step37334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7749 : Forces 13 101 7 [1,0,0,0,0,3,6,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16742
  decide +kernel

theorem step7750 : Forces 13 101 7 [1,0,0,0,0,3,0,6,4,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939899a6922082),(1,p 0x1238a1082)] ?_
  decide +kernel

theorem step7751 : Forces 13 101 7 [1,0,0,0,0,3,0,0,4,6,5,2] [] Required := by
  refine priced 9997 [(45,p 0x195cb3989a279a3082),(128,p 0x195cb3988a269a3082),(45,p 0x1954a39889e69a3082),(21,p 0x1944839889e6922082),(12,p 0x1944839889a4922082),(145,p 0x1944839879a4922082),(762,p 0x1544839879a4922082),(21,p 0x1544839879a48e1882),(157,p 0x1544839879a38e1882),(20,p 0x1344839879a38e1882),(140,p 0x1144839879a38e1882),(66,p 0x1144839869238e1882),(140,p 0x113c739869238e1882)] ?_
  decide +kernel

theorem step3033 : Forces 13 101 6 [1,0,0,0,0,3,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step7744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7745⟩, step7746⟩, step7747⟩, step7748⟩, True.intro⟩, step7749⟩, step7750⟩, True.intro⟩, step7751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3034 : Forces 13 101 6 [1,0,0,0,0,3,0,0,0,4,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594c939889e5962882),(1,p 0x3262d46534c839879a4922082),(1,p 0x3262d44d344739869638e1882)] ?_
  decide +kernel

theorem step16743 : Forces 13 101 8 [1,5,0,0,0,3,0,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
