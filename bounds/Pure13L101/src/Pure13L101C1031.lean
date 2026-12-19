import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33945 : Forces 13 101 9 [1,0,3,0,6,4,0,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step33946 : Forces 13 101 9 [1,8,3,0,6,4,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x32cb2990730839468c41862083102),(119,p 0xcaa89e39cc),(1905,p 0xaa689e39cc),(119,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step33947 : Forces 13 101 9 [1,0,3,8,6,4,0,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step72969 : Forces 13 101 10 [1,0,3,0,6,4,8,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step72970 : Forces 13 101 10 [1,9,3,0,6,4,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step72971 : Forces 13 101 10 [1,0,3,9,6,4,8,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step72972 : Forces 13 101 10 [1,0,3,0,6,4,8,9,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step208974 : Forces 13 101 12 [1,0,3,0,6,4,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step208975 : Forces 13 101 12 [1,11,3,0,6,4,8,0,9,0,5,2] [] Required := by
  refine collision 0 2 5 7 12 ?_
  decide +kernel

theorem step208976 : Forces 13 101 12 [1,0,3,11,6,4,8,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step208977 : Forces 13 101 12 [1,0,3,0,6,4,8,11,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520628e314618a29120831e3882)] ?_
  decide +kernel

theorem step208978 : Forces 13 101 12 [1,0,3,0,6,4,8,0,9,11,5,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step132548 : Forces 13 101 11 [1,0,3,0,6,4,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step208974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208975⟩, True.intro⟩, step208976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208977⟩, True.intro⟩, step208978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72973 : Forces 13 101 10 [1,0,3,0,6,4,8,0,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step132548
  decide +kernel

theorem step72974 : Forces 13 101 10 [1,0,3,0,6,4,8,0,0,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x5d3210710830b14830e1882)] ?_
  decide +kernel

theorem step33948 : Forces 13 101 9 [1,0,3,0,6,4,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72970⟩, True.intro⟩, step72971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72972⟩, step72973⟩, step72974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72975 : Forces 13 101 10 [1,0,3,0,6,4,0,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step72976 : Forces 13 101 10 [1,9,3,0,6,4,0,8,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step72977 : Forces 13 101 10 [1,0,3,9,6,4,0,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step72978 : Forces 13 101 10 [1,0,3,0,6,4,9,8,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step208979 : Forces 13 101 12 [1,0,3,0,6,4,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step376020 : Forces 13 101 14 [1,11,3,0,6,4,0,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step376021 : Forces 13 101 14 [1,11,3,13,6,4,0,8,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step376022 : Forces 13 101 14 [1,11,3,0,6,4,13,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step376023 : Forces 13 101 14 [1,11,3,0,6,4,0,8,9,13,5,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step301388 : Forces 13 101 13 [1,11,3,0,6,4,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step376020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376021⟩, True.intro⟩, True.intro⟩, step376022⟩, True.intro⟩, True.intro⟩, step376023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208980 : Forces 13 101 12 [1,11,3,0,6,4,0,8,9,0,5,2] [] Required := by
  refine advance 0 2 ?_ step301388
  decide +kernel

theorem step208981 : Forces 13 101 12 [1,0,3,11,6,4,0,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step208982 : Forces 13 101 12 [1,0,3,0,6,4,11,8,9,0,5,2] [] Required := by
  refine priced 10001 [(417,p 0x326292314814a38d1883122082),(833,p 0x19314914a40d1883122082)] ?_
  decide +kernel

theorem step208983 : Forces 13 101 12 [1,0,3,0,6,4,0,8,9,11,5,2] [] Required := by
  refine priced 16 [(2,p 0x1320e610728d1883122082),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step132549 : Forces 13 101 11 [1,0,3,0,6,4,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step208979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208980⟩, True.intro⟩, step208981⟩, True.intro⟩, True.intro⟩, step208982⟩, True.intro⟩, True.intro⟩, step208983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72979 : Forces 13 101 10 [1,0,3,0,6,4,0,8,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step132549
  decide +kernel

theorem step208984 : Forces 13 101 12 [1,0,3,0,6,4,0,8,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step208985 : Forces 13 101 12 [1,11,3,0,6,4,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step208986 : Forces 13 101 12 [1,0,3,11,6,4,0,8,0,9,5,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step208987 : Forces 13 101 12 [1,0,3,0,6,4,11,8,0,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x19292812938d18830e1882),(1,p 0xa92940b14830e1882),(2,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step208988 : Forces 13 101 12 [1,0,3,0,6,4,0,8,11,9,5,2] [] Required := by
  refine priced 16 [(2,p 0x1320e610728d1883122082),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step132550 : Forces 13 101 11 [1,0,3,0,6,4,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step208984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208985⟩, True.intro⟩, step208986⟩, True.intro⟩, True.intro⟩, step208987⟩, True.intro⟩, step208988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72980 : Forces 13 101 10 [1,0,3,0,6,4,0,8,0,9,5,2] [] Required := by
  refine advance 4 6 ?_ step132550
  decide +kernel

theorem step33949 : Forces 13 101 9 [1,0,3,0,6,4,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step72975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72976⟩, True.intro⟩, step72977⟩, True.intro⟩, True.intro⟩, step72978⟩, True.intro⟩, step72979⟩, step72980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72981 : Forces 13 101 10 [1,0,3,0,6,4,0,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step72982 : Forces 13 101 10 [1,9,3,0,6,4,0,0,8,0,5,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step72983 : Forces 13 101 10 [1,0,3,9,6,4,0,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step208989 : Forces 13 101 12 [1,0,3,0,6,4,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step208990 : Forces 13 101 12 [1,11,3,0,6,4,9,0,8,0,5,2] [] Required := by
  refine priced 4999 [(357,p 0xc98a495250712830841478e41862083102),(2143,p 0xa5284210),(357,p 0x5294)] ?_
  decide +kernel

theorem step208991 : Forces 13 101 12 [1,0,3,11,6,4,9,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step208992 : Forces 13 101 12 [1,0,3,0,6,4,9,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step208993 : Forces 13 101 12 [1,0,3,0,6,4,9,0,8,11,5,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step132551 : Forces 13 101 11 [1,0,3,0,6,4,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step208989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208990⟩, True.intro⟩, step208991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208992⟩, True.intro⟩, step208993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72984 : Forces 13 101 10 [1,0,3,0,6,4,9,0,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step132551
  decide +kernel

theorem step208994 : Forces 13 101 12 [1,0,3,0,6,4,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step376024 : Forces 13 101 14 [1,11,3,0,6,4,0,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step376025 : Forces 13 101 14 [1,11,3,13,6,4,0,9,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step376026 : Forces 13 101 14 [1,11,3,0,6,4,13,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step376027 : Forces 13 101 14 [1,11,3,0,6,4,0,9,8,13,5,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step301389 : Forces 13 101 13 [1,11,3,0,6,4,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step376024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376025⟩, True.intro⟩, True.intro⟩, step376026⟩, True.intro⟩, True.intro⟩, step376027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208995 : Forces 13 101 12 [1,11,3,0,6,4,0,9,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step301389
  decide +kernel

theorem step208996 : Forces 13 101 12 [1,0,3,11,6,4,0,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step208997 : Forces 13 101 12 [1,0,3,0,6,4,11,9,8,0,5,2] [] Required := by
  refine priced 10001 [(417,p 0x326292314814a38d1883122082),(833,p 0x19314914a40d1883122082)] ?_
  decide +kernel

theorem step208998 : Forces 13 101 12 [1,0,3,0,6,4,0,9,8,11,5,2] [] Required := by
  refine priced 16 [(2,p 0x1320e610728d1883122082),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step132552 : Forces 13 101 11 [1,0,3,0,6,4,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step208994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208995⟩, True.intro⟩, step208996⟩, True.intro⟩, True.intro⟩, step208997⟩, True.intro⟩, True.intro⟩, step208998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72985 : Forces 13 101 10 [1,0,3,0,6,4,0,9,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step132552
  decide +kernel

theorem step72986 : Forces 13 101 10 [1,0,3,0,6,4,0,0,8,9,5,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step33950 : Forces 13 101 9 [1,0,3,0,6,4,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step72981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72982⟩, True.intro⟩, step72983⟩, True.intro⟩, True.intro⟩, step72984⟩, step72985⟩, True.intro⟩, step72986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72987 : Forces 13 101 10 [1,0,3,0,6,4,0,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step72988 : Forces 13 101 10 [1,9,3,0,6,4,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step72989 : Forces 13 101 10 [1,0,3,9,6,4,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step72990 : Forces 13 101 10 [1,0,3,0,6,4,9,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step208999 : Forces 13 101 12 [1,0,3,0,6,4,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step209000 : Forces 13 101 12 [1,11,3,0,6,4,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step209001 : Forces 13 101 12 [1,0,3,11,6,4,0,9,0,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step209002 : Forces 13 101 12 [1,0,3,0,6,4,11,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step209003 : Forces 13 101 12 [1,0,3,0,6,4,0,9,11,8,5,2] [] Required := by
  refine priced 16 [(2,p 0x1320e610728d1883122082),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step132553 : Forces 13 101 11 [1,0,3,0,6,4,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step208999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209000⟩, True.intro⟩, step209001⟩, True.intro⟩, True.intro⟩, step209002⟩, True.intro⟩, step209003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72991 : Forces 13 101 10 [1,0,3,0,6,4,0,9,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step132553
  decide +kernel

theorem step72992 : Forces 13 101 10 [1,0,3,0,6,4,0,0,9,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step33951 : Forces 13 101 9 [1,0,3,0,6,4,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step72987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72988⟩, True.intro⟩, step72989⟩, True.intro⟩, True.intro⟩, step72990⟩, step72991⟩, step72992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15021 : Forces 13 101 8 [1,0,3,0,6,4,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step33945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33946⟩, True.intro⟩, step33947⟩, True.intro⟩, True.intro⟩, step33948⟩, step33949⟩, step33950⟩, step33951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6941 : Forces 13 101 7 [1,0,3,0,6,4,0,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15021
  decide +kernel

theorem step33952 : Forces 13 101 9 [1,0,3,0,0,4,6,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step33953 : Forces 13 101 9 [1,8,3,0,0,4,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step33954 : Forces 13 101 9 [1,0,3,8,0,4,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(278,p 0x32caa4a0e25062239481ca3122082),(555,p 0x32caa4a0e25061e314818a3122082),(445,p 0x32ca64a0e21061e314814a3122082),(166,p 0x6534c841c420c18a5122082),(334,p 0x65344841c420c14a50e1882)] ?_
  decide +kernel

theorem step72993 : Forces 13 101 10 [1,0,3,0,8,4,6,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step72994 : Forces 13 101 10 [1,9,3,0,8,4,6,0,0,0,5,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step72995 : Forces 13 101 10 [1,0,3,9,8,4,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step72996 : Forces 13 101 10 [1,0,3,0,8,4,6,9,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step209004 : Forces 13 101 12 [1,0,3,0,8,4,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step209005 : Forces 13 101 12 [1,11,3,0,8,4,6,0,9,0,5,2] [] Required := by
  refine collision 0 2 4 6 12 ?_
  decide +kernel

theorem step209006 : Forces 13 101 12 [1,0,3,11,8,4,6,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step209007 : Forces 13 101 12 [1,0,3,0,8,4,6,11,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520628e314618a29120831e3882)] ?_
  decide +kernel

theorem step209008 : Forces 13 101 12 [1,0,3,0,8,4,6,0,9,11,5,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step132554 : Forces 13 101 11 [1,0,3,0,8,4,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step209004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209005⟩, True.intro⟩, step209006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209007⟩, True.intro⟩, step209008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72997 : Forces 13 101 10 [1,0,3,0,8,4,6,0,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step132554
  decide +kernel

theorem step72998 : Forces 13 101 10 [1,0,3,0,8,4,6,0,0,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x5d3210710830b14830e1882)] ?_
  decide +kernel

theorem step33955 : Forces 13 101 9 [1,0,3,0,8,4,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72994⟩, True.intro⟩, step72995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72996⟩, step72997⟩, step72998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33956 : Forces 13 101 9 [1,0,3,0,0,4,6,8,0,0,5,2] [] Required := by
  refine priced 10000 [(294,p 0x32c98940c49c624c4d120831e3882),(98,p 0x32c98940c49c624c4d120831a3082),(588,p 0x194c94a04a4e34910830e1882),(785,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step72999 : Forces 13 101 10 [1,0,3,0,0,4,6,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step73000 : Forces 13 101 10 [1,9,3,0,0,4,6,0,8,0,5,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step73001 : Forces 13 101 10 [1,0,3,9,0,4,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step209009 : Forces 13 101 12 [1,0,3,0,9,4,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step209010 : Forces 13 101 12 [1,11,3,0,9,4,6,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a493250712830841478c41842082102),(2,p 0xa5284210),(1,p 0x5294)] ?_
  decide +kernel

theorem step209011 : Forces 13 101 12 [1,0,3,11,9,4,6,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step209012 : Forces 13 101 12 [1,0,3,0,9,4,6,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step209013 : Forces 13 101 12 [1,0,3,0,9,4,6,0,8,11,5,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step132555 : Forces 13 101 11 [1,0,3,0,9,4,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step209009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209010⟩, True.intro⟩, step209011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209012⟩, True.intro⟩, step209013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73002 : Forces 13 101 10 [1,0,3,0,9,4,6,0,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step132555
  decide +kernel

theorem step73003 : Forces 13 101 10 [1,0,3,0,0,4,6,9,8,0,5,2] [] Required := by
  refine priced 5001 [(110,p 0x19314918a40c51c628c4d320831e3882),(247,p 0x3262923cd1083122082),(165,p 0x3252923cb1083122082),(302,p 0x3252923c910830e1882)] ?_
  decide +kernel

theorem step73004 : Forces 13 101 10 [1,0,3,0,0,4,6,0,8,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step33957 : Forces 13 101 9 [1,0,3,0,0,4,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step72999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73000⟩, True.intro⟩, step73001⟩, step73002⟩, True.intro⟩, True.intro⟩, step73003⟩, True.intro⟩, step73004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73005 : Forces 13 101 10 [1,0,3,0,0,4,6,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step73006 : Forces 13 101 10 [1,9,3,0,0,4,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step73007 : Forces 13 101 10 [1,0,3,9,0,4,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(172,p 0xcaa4a0e250622394818a3122082),(690,p 0xcaa4a0e25061e314818a3122082),(172,p 0xcaa4a0e21061e314818a3122082),(173,p 0xaa6420e21061e314814a3122082),(690,p 0x1544841c420c18a50e1882)] ?_
  decide +kernel

theorem step73008 : Forces 13 101 10 [1,0,3,0,9,4,6,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step73009 : Forces 13 101 10 [1,0,3,0,0,4,6,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step73010 : Forces 13 101 10 [1,0,3,0,0,4,6,0,9,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step33958 : Forces 13 101 9 [1,0,3,0,0,4,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step73005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73006⟩, True.intro⟩, step73007⟩, step73008⟩, True.intro⟩, True.intro⟩, step73009⟩, step73010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15022 : Forces 13 101 8 [1,0,3,0,0,4,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step33952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33953⟩, True.intro⟩, step33954⟩, step33955⟩, True.intro⟩, True.intro⟩, step33956⟩, step33957⟩, step33958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6942 : Forces 13 101 7 [1,0,3,0,0,4,6,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15022
  decide +kernel

end Pure13L101
