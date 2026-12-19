import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42362 : Forces 13 101 9 [1,0,7,0,4,6,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step228417 : Forces 13 101 12 [1,8,7,0,4,6,0,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step228418 : Forces 13 101 12 [1,8,7,11,4,6,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step321975 : Forces 13 101 13 [1,8,7,0,4,6,11,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step321976 : Forces 13 101 13 [1,8,7,12,4,6,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step389668 : Forces 13 101 14 [1,8,7,0,4,6,11,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step389669 : Forces 13 101 14 [1,8,7,13,4,6,11,12,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step425724 : Forces 13 101 15 [1,8,7,0,4,6,11,12,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425725 : Forces 13 101 15 [1,8,7,14,4,6,11,12,13,0,3,2] [] Required := by
  refine collision 2 5 7 9 25 ?_
  decide +kernel

theorem step425726 : Forces 13 101 15 [1,8,7,0,4,6,11,12,13,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step389670 : Forces 13 101 14 [1,8,7,0,4,6,11,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step425724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389671 : Forces 13 101 14 [1,8,7,0,4,6,11,12,0,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321977 : Forces 13 101 13 [1,8,7,0,4,6,11,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step389668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389670⟩, step389671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389672 : Forces 13 101 14 [1,8,7,0,4,6,11,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389673 : Forces 13 101 14 [1,8,7,13,4,6,11,0,12,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step425727 : Forces 13 101 15 [1,8,7,0,4,6,11,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425728 : Forces 13 101 15 [1,8,7,14,4,6,11,13,12,0,3,2] [] Required := by
  refine collision 2 5 7 9 25 ?_
  decide +kernel

theorem step425729 : Forces 13 101 15 [1,8,7,0,4,6,11,13,12,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step389674 : Forces 13 101 14 [1,8,7,0,4,6,11,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step425727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389675 : Forces 13 101 14 [1,8,7,0,4,6,11,0,12,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321978 : Forces 13 101 13 [1,8,7,0,4,6,11,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step389672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389674⟩, True.intro⟩, step389675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321979 : Forces 13 101 13 [1,8,7,0,4,6,11,0,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228419 : Forces 13 101 12 [1,8,7,0,4,6,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step321975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321977⟩, step321978⟩, step321979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321980 : Forces 13 101 13 [1,8,7,0,4,6,0,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step321981 : Forces 13 101 13 [1,8,7,12,4,6,0,11,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step389676 : Forces 13 101 14 [1,8,7,0,4,6,12,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step389677 : Forces 13 101 14 [1,8,7,13,4,6,12,11,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step425730 : Forces 13 101 15 [1,8,7,0,4,6,12,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425731 : Forces 13 101 15 [1,8,7,14,4,6,12,11,13,0,3,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step425732 : Forces 13 101 15 [1,8,7,0,4,6,12,11,13,14,3,2] [] Required := by
  refine priced 4 [(1,p 0x2908),(2,p 0x2108)] ?_
  decide +kernel

theorem step389678 : Forces 13 101 14 [1,8,7,0,4,6,12,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step425730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389679 : Forces 13 101 14 [1,8,7,0,4,6,12,11,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321982 : Forces 13 101 13 [1,8,7,0,4,6,12,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step389676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389678⟩, step389679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389680 : Forces 13 101 14 [1,8,7,0,4,6,0,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389681 : Forces 13 101 14 [1,8,7,13,4,6,0,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step389682 : Forces 13 101 14 [1,8,7,0,4,6,13,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step389683 : Forces 13 101 14 [1,8,7,0,4,6,0,11,12,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321983 : Forces 13 101 13 [1,8,7,0,4,6,0,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step389680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389681⟩, True.intro⟩, True.intro⟩, step389682⟩, True.intro⟩, True.intro⟩, step389683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321984 : Forces 13 101 13 [1,8,7,0,4,6,0,11,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228420 : Forces 13 101 12 [1,8,7,0,4,6,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step321980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321981⟩, True.intro⟩, True.intro⟩, step321982⟩, True.intro⟩, step321983⟩, step321984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321985 : Forces 13 101 13 [1,8,7,0,4,6,0,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step321986 : Forces 13 101 13 [1,8,7,12,4,6,0,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step389684 : Forces 13 101 14 [1,8,7,0,4,6,12,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389685 : Forces 13 101 14 [1,8,7,13,4,6,12,0,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step425733 : Forces 13 101 15 [1,8,7,0,4,6,12,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425734 : Forces 13 101 15 [1,8,7,14,4,6,12,13,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step425735 : Forces 13 101 15 [1,8,7,0,4,6,12,13,11,14,3,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step389686 : Forces 13 101 14 [1,8,7,0,4,6,12,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step425733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389687 : Forces 13 101 14 [1,8,7,0,4,6,12,0,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321987 : Forces 13 101 13 [1,8,7,0,4,6,12,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step389684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389686⟩, True.intro⟩, step389687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389688 : Forces 13 101 14 [1,8,7,0,4,6,0,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389689 : Forces 13 101 14 [1,8,7,13,4,6,0,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step389690 : Forces 13 101 14 [1,8,7,0,4,6,13,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step389691 : Forces 13 101 14 [1,8,7,0,4,6,0,12,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321988 : Forces 13 101 13 [1,8,7,0,4,6,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step389688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389689⟩, True.intro⟩, True.intro⟩, step389690⟩, True.intro⟩, True.intro⟩, step389691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321989 : Forces 13 101 13 [1,8,7,0,4,6,0,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228421 : Forces 13 101 12 [1,8,7,0,4,6,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step321985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321986⟩, True.intro⟩, True.intro⟩, step321987⟩, step321988⟩, True.intro⟩, step321989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228422 : Forces 13 101 12 [1,8,7,0,4,6,0,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149754 : Forces 13 101 11 [1,8,7,0,4,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step228417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228418⟩, True.intro⟩, True.intro⟩, step228419⟩, step228420⟩, step228421⟩, step228422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87665 : Forces 13 101 10 [1,8,7,0,4,6,0,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149754
  decide +kernel

theorem step42363 : Forces 13 101 9 [1,8,7,0,4,6,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87665
  decide +kernel

theorem step42364 : Forces 13 101 9 [1,0,7,8,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step87666 : Forces 13 101 10 [1,0,7,0,4,6,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step87667 : Forces 13 101 10 [1,9,7,0,4,6,8,0,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step87668 : Forces 13 101 10 [1,0,7,9,4,6,8,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step87669 : Forces 13 101 10 [1,0,7,0,4,6,8,9,0,0,3,2] [] Required := by
  refine priced 10001 [(1591,p 0x657252812938d14830e1882),(227,p 0x653252812938d14830e1882),(455,p 0xca64a5014840e1882),(454,p 0x25290a1082)] ?_
  decide +kernel

theorem step228423 : Forces 13 101 12 [1,0,7,0,4,6,8,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step228424 : Forces 13 101 12 [1,11,7,0,4,6,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step228425 : Forces 13 101 12 [1,0,7,11,4,6,8,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step228426 : Forces 13 101 12 [1,0,7,0,4,6,8,11,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x326292314814a38f1c83162882),(909,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step228427 : Forces 13 101 12 [1,0,7,0,4,6,8,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step149755 : Forces 13 101 11 [1,0,7,0,4,6,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step228423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228424⟩, True.intro⟩, step228425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228426⟩, True.intro⟩, step228427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87670 : Forces 13 101 10 [1,0,7,0,4,6,8,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149755
  decide +kernel

theorem step87671 : Forces 13 101 10 [1,0,7,0,4,6,8,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step42365 : Forces 13 101 9 [1,0,7,0,4,6,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87667⟩, True.intro⟩, step87668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87669⟩, step87670⟩, step87671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87672 : Forces 13 101 10 [1,0,7,0,4,6,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step87673 : Forces 13 101 10 [1,9,7,0,4,6,0,8,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step87674 : Forces 13 101 10 [1,0,7,9,4,6,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step228428 : Forces 13 101 12 [1,0,7,0,4,6,9,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step228429 : Forces 13 101 12 [1,11,7,0,4,6,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step228430 : Forces 13 101 12 [1,0,7,11,4,6,9,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step228431 : Forces 13 101 12 [1,0,7,0,4,6,9,8,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step228432 : Forces 13 101 12 [1,0,7,0,4,6,9,8,0,11,3,2] [] Required := by
  refine priced 10000 [(214,p 0x64c4a0624e29261292911c83162882),(143,p 0x1931281493911c83162882),(1786,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step149756 : Forces 13 101 11 [1,0,7,0,4,6,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step228428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228429⟩, True.intro⟩, step228430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228431⟩, step228432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87675 : Forces 13 101 10 [1,0,7,0,4,6,9,8,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149756
  decide +kernel

theorem step228433 : Forces 13 101 12 [1,0,7,0,4,6,0,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step389692 : Forces 13 101 14 [1,11,7,0,4,6,0,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389693 : Forces 13 101 14 [1,11,7,13,4,6,0,8,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step389694 : Forces 13 101 14 [1,11,7,0,4,6,13,8,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step389695 : Forces 13 101 14 [1,11,7,0,4,6,0,8,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step321990 : Forces 13 101 13 [1,11,7,0,4,6,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step389692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389693⟩, True.intro⟩, True.intro⟩, step389694⟩, True.intro⟩, True.intro⟩, step389695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228434 : Forces 13 101 12 [1,11,7,0,4,6,0,8,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step321990
  decide +kernel

theorem step228435 : Forces 13 101 12 [1,0,7,11,4,6,0,8,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step228436 : Forces 13 101 12 [1,0,7,0,4,6,11,8,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step228437 : Forces 13 101 12 [1,0,7,0,4,6,0,8,9,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d1883122082)] ?_
  decide +kernel

theorem step149757 : Forces 13 101 11 [1,0,7,0,4,6,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step228433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228434⟩, True.intro⟩, step228435⟩, True.intro⟩, True.intro⟩, step228436⟩, True.intro⟩, True.intro⟩, step228437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87676 : Forces 13 101 10 [1,0,7,0,4,6,0,8,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149757
  decide +kernel

theorem step228438 : Forces 13 101 12 [1,0,7,0,4,6,0,8,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step228439 : Forces 13 101 12 [1,11,7,0,4,6,0,8,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step228440 : Forces 13 101 12 [1,0,7,11,4,6,0,8,0,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step228441 : Forces 13 101 12 [1,0,7,0,4,6,11,8,0,9,3,2] [] Required := by
  refine priced 40 [(4,p 0xc94940d14830e1882),(1,p 0xa92940d14830e1882),(4,p 0xa92940b10830e1882),(1,p 0x12948b10830e1882)] ?_
  decide +kernel

theorem step228442 : Forces 13 101 12 [1,0,7,0,4,6,0,8,11,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x1120e60e728d18830e1882),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step149758 : Forces 13 101 11 [1,0,7,0,4,6,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step228438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228439⟩, True.intro⟩, step228440⟩, True.intro⟩, True.intro⟩, step228441⟩, True.intro⟩, step228442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87677 : Forces 13 101 10 [1,0,7,0,4,6,0,8,0,9,3,2] [] Required := by
  refine advance 4 6 ?_ step149758
  decide +kernel

theorem step42366 : Forces 13 101 9 [1,0,7,0,4,6,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step87672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87673⟩, True.intro⟩, step87674⟩, True.intro⟩, True.intro⟩, step87675⟩, True.intro⟩, step87676⟩, step87677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87678 : Forces 13 101 10 [1,0,7,0,4,6,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step87679 : Forces 13 101 10 [1,9,7,0,4,6,0,0,8,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step87680 : Forces 13 101 10 [1,0,7,9,4,6,0,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step228443 : Forces 13 101 12 [1,0,7,0,4,6,9,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step228444 : Forces 13 101 12 [1,11,7,0,4,6,9,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step228445 : Forces 13 101 12 [1,0,7,11,4,6,9,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step228446 : Forces 13 101 12 [1,0,7,0,4,6,9,11,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step228447 : Forces 13 101 12 [1,0,7,0,4,6,9,0,8,11,3,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step149759 : Forces 13 101 11 [1,0,7,0,4,6,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228444⟩, True.intro⟩, step228445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228446⟩, True.intro⟩, step228447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87681 : Forces 13 101 10 [1,0,7,0,4,6,9,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149759
  decide +kernel

theorem step228448 : Forces 13 101 12 [1,0,7,0,4,6,0,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step389696 : Forces 13 101 14 [1,11,7,0,4,6,0,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389697 : Forces 13 101 14 [1,11,7,13,4,6,0,9,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step389698 : Forces 13 101 14 [1,11,7,0,4,6,13,9,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step389699 : Forces 13 101 14 [1,11,7,0,4,6,0,9,8,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step321991 : Forces 13 101 13 [1,11,7,0,4,6,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step389696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389697⟩, True.intro⟩, True.intro⟩, step389698⟩, True.intro⟩, True.intro⟩, step389699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228449 : Forces 13 101 12 [1,11,7,0,4,6,0,9,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step321991
  decide +kernel

theorem step228450 : Forces 13 101 12 [1,0,7,11,4,6,0,9,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step228451 : Forces 13 101 12 [1,0,7,0,4,6,11,9,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step228452 : Forces 13 101 12 [1,0,7,0,4,6,0,9,8,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x1120e60e728d18830e1882),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step149760 : Forces 13 101 11 [1,0,7,0,4,6,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step228448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228449⟩, True.intro⟩, step228450⟩, True.intro⟩, True.intro⟩, step228451⟩, True.intro⟩, True.intro⟩, step228452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87682 : Forces 13 101 10 [1,0,7,0,4,6,0,9,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149760
  decide +kernel

theorem step87683 : Forces 13 101 10 [1,0,7,0,4,6,0,0,8,9,3,2] [] Required := by
  refine priced 10002 [(179,p 0x65524e610728d18830e1882),(1428,p 0x4d11ce60e728d14830e1882),(893,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step42367 : Forces 13 101 9 [1,0,7,0,4,6,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87679⟩, True.intro⟩, step87680⟩, True.intro⟩, True.intro⟩, step87681⟩, step87682⟩, True.intro⟩, step87683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42368 : Forces 13 101 9 [1,0,7,0,4,6,0,0,0,8,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x194d120e60e728d14830e1882),(1666,p 0x9a239ce10840a1082)] ?_
  decide +kernel

theorem step19149 : Forces 13 101 8 [1,0,7,0,4,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42363⟩, True.intro⟩, step42364⟩, True.intro⟩, True.intro⟩, step42365⟩, step42366⟩, step42367⟩, step42368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19150 : Forces 13 101 8 [1,0,0,7,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x65965324e610728839069a3082),(416,p 0x65965324e61072883906962882),(834,p 0x194d13c739838a1082),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step42369 : Forces 13 101 9 [1,0,0,0,4,6,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c21051e5962882),(1,p 0x32ca64a0e21061a4922082),(1,p 0x194d321071638e1882)] ?_
  decide +kernel

theorem step228453 : Forces 13 101 12 [1,8,0,0,4,6,7,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step228454 : Forces 13 101 12 [1,8,11,0,4,6,7,0,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x65344841c2908),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step228455 : Forces 13 101 12 [1,8,0,11,4,6,7,0,0,0,3,2] [] Required := by
  refine priced 5002 [(278,p 0xcb29928388418420a34518828c2),(1111,p 0x65344841c18c6),(1111,p 0x4c842018c6)] ?_
  decide +kernel

theorem step228456 : Forces 13 101 12 [1,8,0,0,4,6,7,11,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x32992940d1c318818c2)] ?_
  decide +kernel

theorem step321992 : Forces 13 101 13 [1,8,0,0,4,6,7,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step425736 : Forces 13 101 15 [1,8,12,0,4,6,7,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step442027 : Forces 13 101 16 [1,8,12,14,4,6,7,0,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442028 : Forces 13 101 16 [1,8,12,14,4,6,7,15,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step442029 : Forces 13 101 16 [1,8,12,14,4,6,7,0,11,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step425737 : Forces 13 101 15 [1,8,12,14,4,6,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step442027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442028⟩, True.intro⟩, step442029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425738 : Forces 13 101 15 [1,8,12,0,4,6,7,14,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step425739 : Forces 13 101 15 [1,8,12,0,4,6,7,0,11,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step389700 : Forces 13 101 14 [1,8,12,0,4,6,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step425736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425738⟩, True.intro⟩, step425739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321993 : Forces 13 101 13 [1,8,12,0,4,6,7,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step389700
  decide +kernel

theorem step321994 : Forces 13 101 13 [1,8,0,12,4,6,7,0,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step425740 : Forces 13 101 15 [1,8,0,0,4,6,7,12,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step425741 : Forces 13 101 15 [1,8,14,0,4,6,7,12,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 23 ?_
  decide +kernel

theorem step442030 : Forces 13 101 16 [1,8,0,14,4,6,7,12,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442031 : Forces 13 101 16 [1,8,15,14,4,6,7,12,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 23 ?_
  decide +kernel

theorem step442032 : Forces 13 101 16 [1,8,0,14,4,6,7,12,11,15,3,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step425742 : Forces 13 101 15 [1,8,0,14,4,6,7,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step442030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425743 : Forces 13 101 15 [1,8,0,0,4,6,7,12,11,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step389701 : Forces 13 101 14 [1,8,0,0,4,6,7,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step425740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425741⟩, step425742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321995 : Forces 13 101 13 [1,8,0,0,4,6,7,12,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step389701
  decide +kernel

theorem step321996 : Forces 13 101 13 [1,8,0,0,4,6,7,0,11,12,3,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step228457 : Forces 13 101 12 [1,8,0,0,4,6,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step321992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321993⟩, step321994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321995⟩, True.intro⟩, step321996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228458 : Forces 13 101 12 [1,8,0,0,4,6,7,0,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x4d121071618c6)] ?_
  decide +kernel

theorem step149761 : Forces 13 101 11 [1,8,0,0,4,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step228453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228454⟩, step228455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228456⟩, step228457⟩, step228458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87684 : Forces 13 101 10 [1,8,0,0,4,6,7,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149761
  decide +kernel

theorem step42370 : Forces 13 101 9 [1,8,0,0,4,6,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87684
  decide +kernel

theorem step87685 : Forces 13 101 10 [1,0,8,0,4,6,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step87686 : Forces 13 101 10 [1,9,8,0,4,6,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step87687 : Forces 13 101 10 [1,0,8,9,4,6,7,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step87688 : Forces 13 101 10 [1,0,8,0,4,6,7,9,0,0,3,2] [] Required := by
  refine priced 10001 [(1591,p 0x657252812938d14830e1882),(227,p 0x653252812938d14830e1882),(455,p 0xca64a5014840e1882),(454,p 0x25290a1082)] ?_
  decide +kernel

theorem step228459 : Forces 13 101 12 [1,0,8,0,4,6,7,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step425744 : Forces 13 101 15 [1,11,8,0,4,6,7,0,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step425745 : Forces 13 101 15 [1,11,8,14,4,6,7,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442033 : Forces 13 101 16 [1,11,8,0,4,6,7,14,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442034 : Forces 13 101 16 [1,11,8,15,4,6,7,14,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step442035 : Forces 13 101 16 [1,11,8,0,4,6,7,14,9,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step425746 : Forces 13 101 15 [1,11,8,0,4,6,7,14,9,0,3,2] [] Required := by
  refine splitGap ?_ step442033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425747 : Forces 13 101 15 [1,11,8,0,4,6,7,0,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step389702 : Forces 13 101 14 [1,11,8,0,4,6,7,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step425744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425746⟩, True.intro⟩, step425747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321997 : Forces 13 101 13 [1,11,8,0,4,6,7,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step389702
  decide +kernel

theorem step228460 : Forces 13 101 12 [1,11,8,0,4,6,7,0,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step321997
  decide +kernel

theorem step228461 : Forces 13 101 12 [1,0,8,11,4,6,7,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step228462 : Forces 13 101 12 [1,0,8,0,4,6,7,11,9,0,3,2] [] Required := by
  refine priced 3333 [(174,p 0xc98a48c520628e314618a29320831a3082),(25,p 0x19314916a4111c831a3082)] ?_
  decide +kernel

theorem step228463 : Forces 13 101 12 [1,0,8,0,4,6,7,0,9,11,3,2] [] Required := by
  refine priced 9997 [(208,p 0x32620e310614829320831e3882),(459,p 0x990838f18830e1882),(1416,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step149762 : Forces 13 101 11 [1,0,8,0,4,6,7,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step228459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228460⟩, True.intro⟩, step228461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228462⟩, True.intro⟩, step228463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87689 : Forces 13 101 10 [1,0,8,0,4,6,7,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149762
  decide +kernel

theorem step87690 : Forces 13 101 10 [1,0,8,0,4,6,7,0,0,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step42371 : Forces 13 101 9 [1,0,8,0,4,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87686⟩, True.intro⟩, step87687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87688⟩, step87689⟩, step87690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42372 : Forces 13 101 9 [1,0,0,8,4,6,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step42373 : Forces 13 101 9 [1,0,0,0,4,6,7,8,0,0,3,2] [] Required := by
  refine priced 10000 [(303,p 0x32c98940c49c624c31252689e3882),(1364,p 0x65325281638e1882),(454,p 0x55325281638a1082)] ?_
  decide +kernel

theorem step87691 : Forces 13 101 10 [1,0,0,0,4,6,7,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step87692 : Forces 13 101 10 [1,9,0,0,4,6,7,0,8,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step228464 : Forces 13 101 12 [1,0,9,0,4,6,7,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step425748 : Forces 13 101 15 [1,11,9,0,4,6,7,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step425749 : Forces 13 101 15 [1,11,9,14,4,6,7,0,8,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step425750 : Forces 13 101 15 [1,11,9,0,4,6,7,14,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step425751 : Forces 13 101 15 [1,11,9,0,4,6,7,0,8,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step389703 : Forces 13 101 14 [1,11,9,0,4,6,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step425748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425750⟩, True.intro⟩, step425751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321998 : Forces 13 101 13 [1,11,9,0,4,6,7,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step389703
  decide +kernel

theorem step228465 : Forces 13 101 12 [1,11,9,0,4,6,7,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step321998
  decide +kernel

theorem step228466 : Forces 13 101 12 [1,0,9,11,4,6,7,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step228467 : Forces 13 101 12 [1,0,9,0,4,6,7,11,8,0,3,2] [] Required := by
  refine priced 3333 [(174,p 0xc98a48c520628e314618a29320831a3082),(25,p 0x19314916a4111c831a3082)] ?_
  decide +kernel

theorem step228468 : Forces 13 101 12 [1,0,9,0,4,6,7,0,8,11,3,2] [] Required := by
  refine priced 9997 [(208,p 0x32620e310614829320831e3882),(459,p 0x990838f18830e1882),(1416,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step149763 : Forces 13 101 11 [1,0,9,0,4,6,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228465⟩, True.intro⟩, step228466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228467⟩, True.intro⟩, step228468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87693 : Forces 13 101 10 [1,0,9,0,4,6,7,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149763
  decide +kernel

theorem step87694 : Forces 13 101 10 [1,0,0,9,4,6,7,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step87695 : Forces 13 101 10 [1,0,0,0,4,6,7,9,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step87696 : Forces 13 101 10 [1,0,0,0,4,6,7,0,8,9,3,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step42374 : Forces 13 101 9 [1,0,0,0,4,6,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87692⟩, step87693⟩, step87694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87695⟩, True.intro⟩, step87696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42375 : Forces 13 101 9 [1,0,0,0,4,6,7,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step19151 : Forces 13 101 8 [1,0,0,0,4,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42370⟩, step42371⟩, step42372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42373⟩, step42374⟩, step42375⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
