import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38559 : Forces 13 101 9 [1,0,5,0,0,0,3,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step38560 : Forces 13 101 9 [1,8,5,0,0,0,3,7,0,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x5494a46962108)] ?_
  decide +kernel

theorem step80805 : Forces 13 101 10 [1,0,5,8,0,0,3,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step80806 : Forces 13 101 10 [1,9,5,8,0,0,3,7,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step80807 : Forces 13 101 10 [1,0,5,8,9,0,3,7,0,0,4,2] [] Required := by
  refine priced 10005 [(556,p 0x1964c4a0624e4c831441881cc3162882),(333,p 0x65525281293911cc5162882),(111,p 0x65325281293911cc5122082),(556,p 0xca64a501cc60e1882)] ?_
  decide +kernel

theorem step80808 : Forces 13 101 10 [1,0,5,8,0,9,3,7,0,0,4,2] [] Required := by
  refine priced 10007 [(426,p 0x1964c4a0624e312626494820a31e3882),(35,p 0x653252812938d14a4122082),(106,p 0x32992940d14a40e1882),(958,p 0xca64a5014a50e1882),(106,p 0x324a5214a50e1882)] ?_
  decide +kernel

theorem step80809 : Forces 13 101 10 [1,0,5,8,0,0,3,7,9,0,4,2] [] Required := by
  refine priced 100 [(5,p 0x19314918a40c51c9a641481ca3162882),(1,p 0x19314918a40c51c9a2394814a3162882),(6,p 0x32529244b14a4122082),(4,p 0x52943cb14a40e1882)] ?_
  decide +kernel

theorem step80810 : Forces 13 101 10 [1,0,5,8,0,0,3,7,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step38561 : Forces 13 101 9 [1,0,5,8,0,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step80805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80806⟩, True.intro⟩, True.intro⟩, step80807⟩, step80808⟩, True.intro⟩, True.intro⟩, step80809⟩, step80810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80811 : Forces 13 101 10 [1,0,5,0,8,0,3,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step80812 : Forces 13 101 10 [1,9,5,0,8,0,3,7,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step80813 : Forces 13 101 10 [1,0,5,9,8,0,3,7,0,0,4,2] [] Required := by
  refine priced 10005 [(556,p 0x1964c4a0624e4c831441881cc3162882),(333,p 0x65525281293911cc5162882),(111,p 0x65325281293911cc5122082),(556,p 0xca64a501cc60e1882)] ?_
  decide +kernel

theorem step80814 : Forces 13 101 10 [1,0,5,0,8,9,3,7,0,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step80815 : Forces 13 101 10 [1,0,5,0,8,0,3,7,9,0,4,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step219031 : Forces 13 101 12 [1,0,5,0,8,0,3,7,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step219032 : Forces 13 101 12 [1,11,5,0,8,0,3,7,0,9,4,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step219033 : Forces 13 101 12 [1,0,5,11,8,0,3,7,0,9,4,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step219034 : Forces 13 101 12 [1,0,5,0,8,11,3,7,0,9,4,2] [] Required := by
  refine priced 9998 [(571,p 0x64c4a0624e29261292911c83162882),(1286,p 0x12948910830e1882),(143,p 0x25290a1082)] ?_
  decide +kernel

theorem step219035 : Forces 13 101 12 [1,0,5,0,8,0,3,7,11,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step141410 : Forces 13 101 11 [1,0,5,0,8,0,3,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step219031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219032⟩, True.intro⟩, step219033⟩, True.intro⟩, step219034⟩, True.intro⟩, True.intro⟩, step219035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80816 : Forces 13 101 10 [1,0,5,0,8,0,3,7,0,9,4,2] [] Required := by
  refine advance 6 8 ?_ step141410
  decide +kernel

theorem step38562 : Forces 13 101 9 [1,0,5,0,8,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step80811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80812⟩, True.intro⟩, step80813⟩, True.intro⟩, step80814⟩, True.intro⟩, True.intro⟩, step80815⟩, step80816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38563 : Forces 13 101 9 [1,0,5,0,0,8,3,7,0,0,4,2] [] Required := by
  refine priced 10005 [(417,p 0x32c98940c49c624c4d120831a3082),(833,p 0xca64a5034910830e1882),(625,p 0xba64a5034910830e1882)] ?_
  decide +kernel

theorem step38564 : Forces 13 101 9 [1,0,5,0,0,0,3,7,8,0,4,2] [] Required := by
  refine priced 80 [(4,p 0x326292314818a3934cf1c83162882),(2,p 0x326292314818a39344d1483162882),(1,p 0x16a51134910830e1882),(6,p 0x14a50f2c910830e1882),(2,p 0x14a50a1082)] ?_
  decide +kernel

theorem step80817 : Forces 13 101 10 [1,0,5,0,0,0,3,7,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step80818 : Forces 13 101 10 [1,9,5,0,0,0,3,7,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step80819 : Forces 13 101 10 [1,0,5,9,0,0,3,7,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step219036 : Forces 13 101 12 [1,0,5,0,9,0,3,7,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step219037 : Forces 13 101 12 [1,11,5,0,9,0,3,7,0,8,4,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step219038 : Forces 13 101 12 [1,0,5,11,9,0,3,7,0,8,4,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step219039 : Forces 13 101 12 [1,0,5,0,9,11,3,7,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step219040 : Forces 13 101 12 [1,0,5,0,9,0,3,7,11,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step141411 : Forces 13 101 11 [1,0,5,0,9,0,3,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step219036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219037⟩, True.intro⟩, step219038⟩, True.intro⟩, step219039⟩, True.intro⟩, True.intro⟩, step219040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80820 : Forces 13 101 10 [1,0,5,0,9,0,3,7,0,8,4,2] [] Required := by
  refine advance 6 8 ?_ step141411
  decide +kernel

theorem step80821 : Forces 13 101 10 [1,0,5,0,0,9,3,7,0,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step80822 : Forces 13 101 10 [1,0,5,0,0,0,3,7,9,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x1344f1483162882),(1,p 0x113cd1083122082),(1,p 0x3cd14840e1882)] ?_
  decide +kernel

theorem step38565 : Forces 13 101 9 [1,0,5,0,0,0,3,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step80817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80818⟩, True.intro⟩, step80819⟩, step80820⟩, step80821⟩, True.intro⟩, True.intro⟩, step80822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17351 : Forces 13 101 8 [1,0,5,0,0,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step38559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38560⟩, True.intro⟩, step38561⟩, step38562⟩, step38563⟩, True.intro⟩, True.intro⟩, step38564⟩, step38565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38566 : Forces 13 101 9 [1,0,5,0,0,0,3,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step141412 : Forces 13 101 11 [1,8,5,0,0,0,3,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step141413 : Forces 13 101 11 [1,8,5,10,0,0,3,0,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step219041 : Forces 13 101 12 [1,8,5,0,10,0,3,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step219042 : Forces 13 101 12 [1,8,5,11,10,0,3,0,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step219043 : Forces 13 101 12 [1,8,5,0,10,11,3,0,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step219044 : Forces 13 101 12 [1,8,5,0,10,0,3,11,7,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step219045 : Forces 13 101 12 [1,8,5,0,10,0,3,0,7,11,4,2] [] Required := by
  refine priced 2 [(1,p 0x22420e1cc6122106)] ?_
  decide +kernel

theorem step141414 : Forces 13 101 11 [1,8,5,0,10,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step219041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219042⟩, True.intro⟩, step219043⟩, True.intro⟩, step219044⟩, True.intro⟩, step219045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141415 : Forces 13 101 11 [1,8,5,0,0,10,3,0,7,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step141416 : Forces 13 101 11 [1,8,5,0,0,0,3,10,7,0,4,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step141417 : Forces 13 101 11 [1,8,5,0,0,0,3,0,7,10,4,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step80823 : Forces 13 101 10 [1,8,5,0,0,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step141412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141413⟩, step141414⟩, step141415⟩, True.intro⟩, step141416⟩, True.intro⟩, step141417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38567 : Forces 13 101 9 [1,8,5,0,0,0,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step80823
  decide +kernel

theorem step80824 : Forces 13 101 10 [1,0,5,8,0,0,3,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step80825 : Forces 13 101 10 [1,9,5,8,0,0,3,0,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step80826 : Forces 13 101 10 [1,0,5,8,9,0,3,0,7,0,4,2] [] Required := by
  refine priced 10000 [(517,p 0x193149325a0e4c831439881cc3162882),(604,p 0xc98a493250722398a18c4162882),(86,p 0x64a52499283911cc5122082),(86,p 0x64a524992838f18c5122082)] ?_
  decide +kernel

theorem step80827 : Forces 13 101 10 [1,0,5,8,0,9,3,0,7,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step80828 : Forces 13 101 10 [1,0,5,8,0,0,3,9,7,0,4,2] [] Required := by
  refine priced 10004 [(278,p 0x19314918a40c51c9a641481ca3162882),(278,p 0x19314918a40c51c9a239481ca3162882),(555,p 0x64b52489a294814a3122082),(556,p 0x14a50f14a50e1882)] ?_
  decide +kernel

theorem step80829 : Forces 13 101 10 [1,0,5,8,0,0,3,0,7,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step38568 : Forces 13 101 9 [1,0,5,8,0,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step80824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80825⟩, True.intro⟩, True.intro⟩, step80826⟩, step80827⟩, True.intro⟩, step80828⟩, True.intro⟩, step80829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80830 : Forces 13 101 10 [1,0,5,0,8,0,3,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step219046 : Forces 13 101 12 [1,9,5,0,8,0,3,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step219047 : Forces 13 101 12 [1,9,5,11,8,0,3,0,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step219048 : Forces 13 101 12 [1,9,5,0,8,11,3,0,7,0,4,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step219049 : Forces 13 101 12 [1,9,5,0,8,0,3,11,7,0,4,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step219050 : Forces 13 101 12 [1,9,5,0,8,0,3,0,7,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step141418 : Forces 13 101 11 [1,9,5,0,8,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step219046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219047⟩, True.intro⟩, step219048⟩, True.intro⟩, step219049⟩, True.intro⟩, step219050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80831 : Forces 13 101 10 [1,9,5,0,8,0,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141418
  decide +kernel

theorem step80832 : Forces 13 101 10 [1,0,5,9,8,0,3,0,7,0,4,2] [] Required := by
  refine priced 10000 [(517,p 0x193149325a0e4c831439881cc3162882),(604,p 0xc98a493250722398a18c4162882),(86,p 0x64a52499283911cc5122082),(86,p 0x64a524992838f18c5122082)] ?_
  decide +kernel

theorem step141419 : Forces 13 101 11 [1,0,5,0,8,9,3,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step383116 : Forces 13 101 14 [1,10,5,0,8,9,3,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step383117 : Forces 13 101 14 [1,10,5,13,8,9,3,0,7,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step383118 : Forces 13 101 14 [1,10,5,0,8,9,3,13,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step383119 : Forces 13 101 14 [1,10,5,0,8,9,3,0,7,13,4,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step312071 : Forces 13 101 13 [1,10,5,0,8,9,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step383116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383118⟩, True.intro⟩, step383119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219051 : Forces 13 101 12 [1,10,5,0,8,9,3,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312071
  decide +kernel

theorem step141420 : Forces 13 101 11 [1,10,5,0,8,9,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step219051
  decide +kernel

theorem step141421 : Forces 13 101 11 [1,0,5,10,8,9,3,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step141422 : Forces 13 101 11 [1,0,5,0,8,9,3,10,7,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step141423 : Forces 13 101 11 [1,0,5,0,8,9,3,0,7,10,4,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step80833 : Forces 13 101 10 [1,0,5,0,8,9,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step141419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141420⟩, True.intro⟩, step141421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141422⟩, True.intro⟩, step141423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80834 : Forces 13 101 10 [1,0,5,0,8,0,3,9,7,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step80835 : Forces 13 101 10 [1,0,5,0,8,0,3,0,7,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38569 : Forces 13 101 9 [1,0,5,0,8,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step80830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80831⟩, True.intro⟩, step80832⟩, True.intro⟩, step80833⟩, True.intro⟩, step80834⟩, True.intro⟩, step80835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80836 : Forces 13 101 10 [1,0,5,0,0,8,3,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step312072 : Forces 13 101 13 [1,9,5,0,0,8,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step312073 : Forces 13 101 13 [1,9,5,12,0,8,3,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step383120 : Forces 13 101 14 [1,9,5,0,12,8,3,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step447512 : Forces 13 101 17 [1,9,5,13,12,8,3,0,7,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step447513 : Forces 13 101 17 [1,9,5,13,12,8,3,16,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step447514 : Forces 13 101 17 [1,9,5,13,12,8,3,0,7,16,4,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step439976 : Forces 13 101 16 [1,9,5,13,12,8,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step447512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447513⟩, True.intro⟩, step447514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421591 : Forces 13 101 15 [1,9,5,13,12,8,3,0,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step439976
  decide +kernel

theorem step383121 : Forces 13 101 14 [1,9,5,13,12,8,3,0,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step421591
  decide +kernel

theorem step383122 : Forces 13 101 14 [1,9,5,0,12,8,3,13,7,0,4,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step383123 : Forces 13 101 14 [1,9,5,0,12,8,3,0,7,13,4,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step312074 : Forces 13 101 13 [1,9,5,0,12,8,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step383120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383122⟩, True.intro⟩, step383123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312075 : Forces 13 101 13 [1,9,5,0,0,8,3,12,7,0,4,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step312076 : Forces 13 101 13 [1,9,5,0,0,8,3,0,7,12,4,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step219052 : Forces 13 101 12 [1,9,5,0,0,8,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312073⟩, step312074⟩, True.intro⟩, True.intro⟩, step312075⟩, True.intro⟩, step312076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141424 : Forces 13 101 11 [1,9,5,0,0,8,3,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step219052
  decide +kernel

theorem step80837 : Forces 13 101 10 [1,9,5,0,0,8,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141424
  decide +kernel

theorem step80838 : Forces 13 101 10 [1,0,5,9,0,8,3,0,7,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step141425 : Forces 13 101 11 [1,0,5,0,9,8,3,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141426 : Forces 13 101 11 [1,10,5,0,9,8,3,0,7,0,4,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step141427 : Forces 13 101 11 [1,0,5,10,9,8,3,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step141428 : Forces 13 101 11 [1,0,5,0,9,8,3,10,7,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step141429 : Forces 13 101 11 [1,0,5,0,9,8,3,0,7,10,4,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step80839 : Forces 13 101 10 [1,0,5,0,9,8,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step141425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141426⟩, True.intro⟩, step141427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141428⟩, True.intro⟩, step141429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80840 : Forces 13 101 10 [1,0,5,0,0,8,3,9,7,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x19314918a40c51c628c55320831e3882),(252,p 0x19314918a40c51c628c4d120831a3082),(1263,p 0x629434910830e1882),(303,p 0x10840a1082)] ?_
  decide +kernel

theorem step80841 : Forces 13 101 10 [1,0,5,0,0,8,3,0,7,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step38570 : Forces 13 101 9 [1,0,5,0,0,8,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step80836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80837⟩, True.intro⟩, step80838⟩, step80839⟩, True.intro⟩, True.intro⟩, step80840⟩, True.intro⟩, step80841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38571 : Forces 13 101 9 [1,0,5,0,0,0,3,8,7,0,4,2] [] Required := by
  refine priced 10003 [(593,p 0x326292314818a3934cf1883162882),(222,p 0x326292314818a39344d1483162882),(222,p 0x14a50f2c910830e1882),(407,p 0xf2c910830e1882),(223,p 0x3cb10840e1882),(37,p 0x14a50a1082)] ?_
  decide +kernel

theorem step38572 : Forces 13 101 9 [1,0,5,0,0,0,3,0,7,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step17352 : Forces 13 101 8 [1,0,5,0,0,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step38566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38567⟩, True.intro⟩, step38568⟩, step38569⟩, step38570⟩, True.intro⟩, step38571⟩, True.intro⟩, step38572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38573 : Forces 13 101 9 [1,0,5,0,0,0,3,0,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step38574 : Forces 13 101 9 [1,8,5,0,0,0,3,0,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step38575 : Forces 13 101 9 [1,0,5,8,0,0,3,0,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step80842 : Forces 13 101 10 [1,0,5,0,8,0,3,0,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step80843 : Forces 13 101 10 [1,9,5,0,8,0,3,0,0,7,4,2] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e44731458a41842082102),(1428,p 0x2689083873182108)] ?_
  decide +kernel

theorem step80844 : Forces 13 101 10 [1,0,5,9,8,0,3,0,0,7,4,2] [] Required := by
  refine priced 10000 [(185,p 0xcb2620e44831441881cc3162882),(278,p 0xcb2620e448314398818c3162882),(185,p 0xcaa520e448314398818c3162882),(185,p 0x655250722398a1cc4162882),(834,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step80845 : Forces 13 101 10 [1,0,5,0,8,9,3,0,0,7,4,2] [] Required := by
  refine priced 10003 [(77,p 0xcaa4a0e210610828f1c83162882),(154,p 0xcaa4a0e210610828f1883122082),(77,p 0xca64a0e210610828f1883122082),(923,p 0x653250710830b14830e1882),(77,p 0x653210710830b14830e1882),(1000,p 0x551210710830b10830e1882)] ?_
  decide +kernel

theorem step141430 : Forces 13 101 11 [1,0,5,0,8,0,3,9,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step141431 : Forces 13 101 11 [1,10,5,0,8,0,3,9,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step141432 : Forces 13 101 11 [1,0,5,10,8,0,3,9,0,7,4,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e44831439881cc3162882),(2,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step141433 : Forces 13 101 11 [1,0,5,0,8,10,3,9,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step141434 : Forces 13 101 11 [1,0,5,0,8,0,3,9,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step80846 : Forces 13 101 10 [1,0,5,0,8,0,3,9,0,7,4,2] [] Required := by
  refine splitGap ?_ step141430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141431⟩, True.intro⟩, step141432⟩, True.intro⟩, step141433⟩, True.intro⟩, True.intro⟩, step141434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80847 : Forces 13 101 10 [1,0,5,0,8,0,3,0,9,7,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38576 : Forces 13 101 9 [1,0,5,0,8,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step80842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80843⟩, True.intro⟩, step80844⟩, True.intro⟩, step80845⟩, True.intro⟩, step80846⟩, step80847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38577 : Forces 13 101 9 [1,0,5,0,0,8,3,0,0,7,4,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step38578 : Forces 13 101 9 [1,0,5,0,0,0,3,8,0,7,4,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step38579 : Forces 13 101 9 [1,0,5,0,0,0,3,0,8,7,4,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step17353 : Forces 13 101 8 [1,0,5,0,0,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step38573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38574⟩, True.intro⟩, step38575⟩, step38576⟩, step38577⟩, True.intro⟩, step38578⟩, step38579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17354 : Forces 13 101 8 [1,0,0,5,0,0,3,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step80848 : Forces 13 101 10 [1,7,0,5,0,0,3,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step141435 : Forces 13 101 11 [1,7,9,5,0,0,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step141436 : Forces 13 101 11 [1,7,9,5,10,0,3,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step141437 : Forces 13 101 11 [1,7,9,5,0,10,3,0,0,0,4,2] [] Required := by
  refine priced 10001 [(1176,p 0x6574c941c420c3c62902946),(589,p 0x32aa64a0e21061a2948),(588,p 0x194d12107162948)] ?_
  decide +kernel

theorem step141438 : Forces 13 101 11 [1,7,9,5,0,0,3,10,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x65525281293913452902946)] ?_
  decide +kernel

theorem step219053 : Forces 13 101 12 [1,7,9,5,0,0,3,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step219054 : Forces 13 101 12 [1,7,9,5,11,0,3,0,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step219055 : Forces 13 101 12 [1,7,9,5,0,11,3,0,10,0,4,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step219056 : Forces 13 101 12 [1,7,9,5,0,0,3,11,10,0,4,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step219057 : Forces 13 101 12 [1,7,9,5,0,0,3,0,10,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141439 : Forces 13 101 11 [1,7,9,5,0,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step219053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219054⟩, step219055⟩, True.intro⟩, step219056⟩, True.intro⟩, step219057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141440 : Forces 13 101 11 [1,7,9,5,0,0,3,0,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step80849 : Forces 13 101 10 [1,7,9,5,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141436⟩, step141437⟩, True.intro⟩, step141438⟩, step141439⟩, step141440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141441 : Forces 13 101 11 [1,7,0,5,9,0,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step141442 : Forces 13 101 11 [1,7,10,5,9,0,3,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step219058 : Forces 13 101 12 [1,7,0,5,9,10,3,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step219059 : Forces 13 101 12 [1,7,11,5,9,10,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step219060 : Forces 13 101 12 [1,7,0,5,9,10,3,11,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step312077 : Forces 13 101 13 [1,7,0,5,9,10,3,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312078 : Forces 13 101 13 [1,7,12,5,9,10,3,0,11,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step312079 : Forces 13 101 13 [1,7,0,5,9,10,3,12,11,0,4,2] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c528c3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step312080 : Forces 13 101 13 [1,7,0,5,9,10,3,0,11,12,4,2] [] Required := by
  refine collision 3 7 8 11 27 ?_
  decide +kernel

theorem step219061 : Forces 13 101 12 [1,7,0,5,9,10,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step312077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312079⟩, True.intro⟩, step312080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312081 : Forces 13 101 13 [1,7,0,5,9,10,3,0,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step312082 : Forces 13 101 13 [1,7,12,5,9,10,3,0,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step312083 : Forces 13 101 13 [1,7,0,5,9,10,3,12,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step312084 : Forces 13 101 13 [1,7,0,5,9,10,3,0,12,11,4,2] [] Required := by
  refine collision 3 7 8 11 27 ?_
  decide +kernel

theorem step219062 : Forces 13 101 12 [1,7,0,5,9,10,3,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step312081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312083⟩, step312084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141443 : Forces 13 101 11 [1,7,0,5,9,10,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step219058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219060⟩, step219061⟩, step219062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219063 : Forces 13 101 12 [1,7,0,5,9,0,3,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step219064 : Forces 13 101 12 [1,7,11,5,9,0,3,10,0,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step219065 : Forces 13 101 12 [1,7,0,5,9,11,3,10,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step312085 : Forces 13 101 13 [1,7,0,5,9,0,3,10,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step312086 : Forces 13 101 13 [1,7,12,5,9,0,3,10,11,0,4,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step312087 : Forces 13 101 13 [1,7,0,5,9,12,3,10,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step312088 : Forces 13 101 13 [1,7,0,5,9,0,3,10,11,12,4,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step219066 : Forces 13 101 12 [1,7,0,5,9,0,3,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step312085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312086⟩, True.intro⟩, True.intro⟩, step312087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312089 : Forces 13 101 13 [1,7,0,5,9,0,3,10,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step312090 : Forces 13 101 13 [1,7,12,5,9,0,3,10,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step312091 : Forces 13 101 13 [1,7,0,5,9,12,3,10,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step312092 : Forces 13 101 13 [1,7,0,5,9,0,3,10,12,11,4,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step219067 : Forces 13 101 12 [1,7,0,5,9,0,3,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step312089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312090⟩, True.intro⟩, True.intro⟩, step312091⟩, True.intro⟩, True.intro⟩, step312092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141444 : Forces 13 101 11 [1,7,0,5,9,0,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step219063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219064⟩, True.intro⟩, True.intro⟩, step219065⟩, True.intro⟩, True.intro⟩, step219066⟩, step219067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219068 : Forces 13 101 12 [1,7,0,5,9,0,3,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step219069 : Forces 13 101 12 [1,7,11,5,9,0,3,0,10,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step219070 : Forces 13 101 12 [1,7,0,5,9,11,3,0,10,0,4,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step219071 : Forces 13 101 12 [1,7,0,5,9,0,3,11,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step312093 : Forces 13 101 13 [1,7,0,5,9,0,3,0,10,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312094 : Forces 13 101 13 [1,7,12,5,9,0,3,0,10,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step312095 : Forces 13 101 13 [1,7,0,5,9,12,3,0,10,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step312096 : Forces 13 101 13 [1,7,0,5,9,0,3,12,10,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step219072 : Forces 13 101 12 [1,7,0,5,9,0,3,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step312093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312094⟩, True.intro⟩, True.intro⟩, step312095⟩, True.intro⟩, step312096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141445 : Forces 13 101 11 [1,7,0,5,9,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step219068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219069⟩, True.intro⟩, True.intro⟩, step219070⟩, True.intro⟩, step219071⟩, True.intro⟩, step219072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141446 : Forces 13 101 11 [1,7,0,5,9,0,3,0,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step80850 : Forces 13 101 10 [1,7,0,5,9,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141442⟩, True.intro⟩, True.intro⟩, step141443⟩, True.intro⟩, step141444⟩, step141445⟩, step141446⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
