import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30750 : Forces 13 101 9 [1,0,7,0,4,0,6,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step119841 : Forces 13 101 11 [1,8,7,0,4,0,6,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step119842 : Forces 13 101 11 [1,8,7,10,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step119843 : Forces 13 101 11 [1,8,7,0,4,10,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step119844 : Forces 13 101 11 [1,8,7,0,4,0,6,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step190774 : Forces 13 101 12 [1,8,7,0,4,0,6,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190775 : Forces 13 101 12 [1,8,7,11,4,0,6,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step190776 : Forces 13 101 12 [1,8,7,0,4,11,6,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step278684 : Forces 13 101 13 [1,8,7,0,4,0,6,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278685 : Forces 13 101 13 [1,8,7,12,4,0,6,11,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step278686 : Forces 13 101 13 [1,8,7,0,4,12,6,11,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step278687 : Forces 13 101 13 [1,8,7,0,4,0,6,11,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190777 : Forces 13 101 12 [1,8,7,0,4,0,6,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step278684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278685⟩, True.intro⟩, step278686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190778 : Forces 13 101 12 [1,8,7,0,4,0,6,0,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119845 : Forces 13 101 11 [1,8,7,0,4,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190775⟩, True.intro⟩, step190776⟩, True.intro⟩, step190777⟩, True.intro⟩, step190778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119846 : Forces 13 101 11 [1,8,7,0,4,0,6,0,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65128 : Forces 13 101 10 [1,8,7,0,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119842⟩, True.intro⟩, step119843⟩, True.intro⟩, step119844⟩, step119845⟩, step119846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30751 : Forces 13 101 9 [1,8,7,0,4,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65128
  decide +kernel

theorem step30752 : Forces 13 101 9 [1,0,7,8,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 5001 [(48,p 0x32cb2620e44831439881cc3162882),(481,p 0x32cae4a0e448314398818c3162882),(192,p 0x329a6420e18c60e1882)] ?_
  decide +kernel

theorem step65129 : Forces 13 101 10 [1,0,7,0,4,8,6,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step190779 : Forces 13 101 12 [1,9,7,0,4,8,6,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step190780 : Forces 13 101 12 [1,9,7,11,4,8,6,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step190781 : Forces 13 101 12 [1,9,7,0,4,8,6,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step362935 : Forces 13 101 14 [1,9,7,0,4,8,6,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362936 : Forces 13 101 14 [1,9,7,13,4,8,6,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step435370 : Forces 13 101 16 [1,9,7,0,4,8,6,13,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435371 : Forces 13 101 16 [1,9,7,15,4,8,6,13,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step435372 : Forces 13 101 16 [1,9,7,0,4,8,6,13,11,15,2,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step411089 : Forces 13 101 15 [1,9,7,0,4,8,6,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step435370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362937 : Forces 13 101 14 [1,9,7,0,4,8,6,13,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step411089
  decide +kernel

theorem step362938 : Forces 13 101 14 [1,9,7,0,4,8,6,0,11,13,2,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step278688 : Forces 13 101 13 [1,9,7,0,4,8,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step362935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362937⟩, True.intro⟩, step362938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190782 : Forces 13 101 12 [1,9,7,0,4,8,6,0,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step278688
  decide +kernel

theorem step190783 : Forces 13 101 12 [1,9,7,0,4,8,6,0,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119847 : Forces 13 101 11 [1,9,7,0,4,8,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190781⟩, step190782⟩, step190783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65130 : Forces 13 101 10 [1,9,7,0,4,8,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119847
  decide +kernel

theorem step65131 : Forces 13 101 10 [1,0,7,9,4,8,6,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step65132 : Forces 13 101 10 [1,0,7,0,4,8,6,9,0,0,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x657252812938d14830e1882),(555,p 0x32992940b10830e1882),(556,p 0x25290a1082)] ?_
  decide +kernel

theorem step119848 : Forces 13 101 11 [1,0,7,0,4,8,6,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step119849 : Forces 13 101 11 [1,10,7,0,4,8,6,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step119850 : Forces 13 101 11 [1,0,7,10,4,8,6,0,9,0,2,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step119851 : Forces 13 101 11 [1,0,7,0,4,8,6,10,9,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119852 : Forces 13 101 11 [1,0,7,0,4,8,6,0,9,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65133 : Forces 13 101 10 [1,0,7,0,4,8,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119849⟩, True.intro⟩, step119850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119851⟩, True.intro⟩, step119852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65134 : Forces 13 101 10 [1,0,7,0,4,8,6,0,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step30753 : Forces 13 101 9 [1,0,7,0,4,8,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65130⟩, True.intro⟩, step65131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65132⟩, step65133⟩, step65134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65135 : Forces 13 101 10 [1,0,7,0,4,0,6,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step190784 : Forces 13 101 12 [1,9,7,0,4,0,6,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step190785 : Forces 13 101 12 [1,9,7,11,4,0,6,8,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step190786 : Forces 13 101 12 [1,9,7,0,4,11,6,8,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step278689 : Forces 13 101 13 [1,9,7,0,4,0,6,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278690 : Forces 13 101 13 [1,9,7,12,4,0,6,8,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step278691 : Forces 13 101 13 [1,9,7,0,4,12,6,8,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step278692 : Forces 13 101 13 [1,9,7,0,4,0,6,8,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190787 : Forces 13 101 12 [1,9,7,0,4,0,6,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step278689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278690⟩, True.intro⟩, step278691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190788 : Forces 13 101 12 [1,9,7,0,4,0,6,8,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119853 : Forces 13 101 11 [1,9,7,0,4,0,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step190784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190785⟩, True.intro⟩, step190786⟩, True.intro⟩, True.intro⟩, step190787⟩, step190788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65136 : Forces 13 101 10 [1,9,7,0,4,0,6,8,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119853
  decide +kernel

theorem step65137 : Forces 13 101 10 [1,0,7,9,4,0,6,8,0,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x1964c4a0624e44831439881cc3162882),(454,p 0x1964a4a04a4e448314398818c3162882),(455,p 0x653252812938f18c5122082)] ?_
  decide +kernel

theorem step65138 : Forces 13 101 10 [1,0,7,0,4,9,6,8,0,0,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x657252812938d14830e1882),(555,p 0x32992940b10830e1882),(556,p 0x25290a1082)] ?_
  decide +kernel

theorem step65139 : Forces 13 101 10 [1,0,7,0,4,0,6,8,9,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step65140 : Forces 13 101 10 [1,0,7,0,4,0,6,8,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30754 : Forces 13 101 9 [1,0,7,0,4,0,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step65135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65136⟩, True.intro⟩, step65137⟩, True.intro⟩, step65138⟩, True.intro⟩, True.intro⟩, step65139⟩, step65140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65141 : Forces 13 101 10 [1,0,7,0,4,0,6,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step190789 : Forces 13 101 12 [1,9,7,0,4,0,6,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190790 : Forces 13 101 12 [1,9,7,11,4,0,6,0,8,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x32629264b41c99262873103986),(2,p 0x193149264a0e4473143188),(1,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step190791 : Forces 13 101 12 [1,9,7,0,4,11,6,0,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step190792 : Forces 13 101 12 [1,9,7,0,4,0,6,11,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step190793 : Forces 13 101 12 [1,9,7,0,4,0,6,0,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119854 : Forces 13 101 11 [1,9,7,0,4,0,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step190789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190790⟩, True.intro⟩, step190791⟩, True.intro⟩, step190792⟩, True.intro⟩, step190793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65142 : Forces 13 101 10 [1,9,7,0,4,0,6,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119854
  decide +kernel

theorem step65143 : Forces 13 101 10 [1,0,7,9,4,0,6,0,8,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step119855 : Forces 13 101 11 [1,0,7,0,4,9,6,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step278693 : Forces 13 101 13 [1,10,7,0,4,9,6,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278694 : Forces 13 101 13 [1,10,7,12,4,9,6,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step278695 : Forces 13 101 13 [1,10,7,0,4,9,6,12,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step278696 : Forces 13 101 13 [1,10,7,0,4,9,6,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step190794 : Forces 13 101 12 [1,10,7,0,4,9,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278695⟩, True.intro⟩, step278696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119856 : Forces 13 101 11 [1,10,7,0,4,9,6,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step190794
  decide +kernel

theorem step119857 : Forces 13 101 11 [1,0,7,10,4,9,6,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step119858 : Forces 13 101 11 [1,0,7,0,4,9,6,10,8,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119859 : Forces 13 101 11 [1,0,7,0,4,9,6,0,8,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step65144 : Forces 13 101 10 [1,0,7,0,4,9,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step119855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119856⟩, True.intro⟩, step119857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119858⟩, True.intro⟩, step119859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65145 : Forces 13 101 10 [1,0,7,0,4,0,6,9,8,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step65146 : Forces 13 101 10 [1,0,7,0,4,0,6,0,8,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30755 : Forces 13 101 9 [1,0,7,0,4,0,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step65141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65142⟩, True.intro⟩, step65143⟩, True.intro⟩, step65144⟩, True.intro⟩, step65145⟩, True.intro⟩, step65146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65147 : Forces 13 101 10 [1,0,7,0,4,0,6,0,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step65148 : Forces 13 101 10 [1,9,7,0,4,0,6,0,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step65149 : Forces 13 101 10 [1,0,7,9,4,0,6,0,0,8,2,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step65150 : Forces 13 101 10 [1,0,7,0,4,9,6,0,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step190795 : Forces 13 101 12 [1,0,7,0,4,0,6,9,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step411090 : Forces 13 101 15 [1,11,7,0,4,0,6,9,0,8,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step411091 : Forces 13 101 15 [1,11,7,14,4,0,6,9,0,8,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step411092 : Forces 13 101 15 [1,11,7,0,4,14,6,9,0,8,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step411093 : Forces 13 101 15 [1,11,7,0,4,0,6,9,14,8,2,3] [] Required := by
  refine priced 10002 [(667,p 0x44831468a41852082902),(1333,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step362939 : Forces 13 101 14 [1,11,7,0,4,0,6,9,0,8,2,3] [] Required := by
  refine splitGap ?_ step411090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411091⟩, True.intro⟩, step411092⟩, True.intro⟩, True.intro⟩, step411093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278697 : Forces 13 101 13 [1,11,7,0,4,0,6,9,0,8,2,3] [] Required := by
  refine advance 9 12 ?_ step362939
  decide +kernel

theorem step190796 : Forces 13 101 12 [1,11,7,0,4,0,6,9,0,8,2,3] [] Required := by
  refine advance 0 2 ?_ step278697
  decide +kernel

theorem step190797 : Forces 13 101 12 [1,0,7,11,4,0,6,9,0,8,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step190798 : Forces 13 101 12 [1,0,7,0,4,11,6,9,0,8,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step190799 : Forces 13 101 12 [1,0,7,0,4,0,6,9,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step119860 : Forces 13 101 11 [1,0,7,0,4,0,6,9,0,8,2,3] [] Required := by
  refine splitGap ?_ step190795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step190796⟩, True.intro⟩, step190797⟩, True.intro⟩, step190798⟩, True.intro⟩, True.intro⟩, step190799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65151 : Forces 13 101 10 [1,0,7,0,4,0,6,9,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step119860
  decide +kernel

theorem step65152 : Forces 13 101 10 [1,0,7,0,4,0,6,0,9,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30756 : Forces 13 101 9 [1,0,7,0,4,0,6,0,0,8,2,3] [] Required := by
  refine splitGap ?_ step65147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65148⟩, True.intro⟩, step65149⟩, True.intro⟩, step65150⟩, True.intro⟩, step65151⟩, step65152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14073 : Forces 13 101 8 [1,0,7,0,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30751⟩, True.intro⟩, step30752⟩, True.intro⟩, step30753⟩, True.intro⟩, step30754⟩, step30755⟩, step30756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30757 : Forces 13 101 9 [1,0,0,7,4,0,6,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step119861 : Forces 13 101 11 [1,8,0,7,4,0,6,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step119862 : Forces 13 101 11 [1,8,10,7,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step119863 : Forces 13 101 11 [1,8,0,7,4,10,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(196,p 0x19659310712830941442083c618830c2),(980,p 0xcb29928388418420a2c418820c2),(589,p 0x65344841c18c6)] ?_
  decide +kernel

theorem step278698 : Forces 13 101 13 [1,8,0,7,4,0,6,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step278699 : Forces 13 101 13 [1,8,12,7,4,0,6,10,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step278700 : Forces 13 101 13 [1,8,0,7,4,12,6,10,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step362940 : Forces 13 101 14 [1,8,0,7,4,0,6,10,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362941 : Forces 13 101 14 [1,8,13,7,4,0,6,10,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step362942 : Forces 13 101 14 [1,8,0,7,4,13,6,10,12,0,2,3] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c520628e3c718838c2),(625,p 0xc98a48c520628e3c518828c2)] ?_
  decide +kernel

theorem step362943 : Forces 13 101 14 [1,8,0,7,4,0,6,10,12,13,2,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step278701 : Forces 13 101 13 [1,8,0,7,4,0,6,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step362940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362941⟩, True.intro⟩, True.intro⟩, step362942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362944 : Forces 13 101 14 [1,8,0,7,4,0,6,10,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step362945 : Forces 13 101 14 [1,8,13,7,4,0,6,10,0,12,2,3] [] Required := by
  refine priced 8 [(1,p 0x64b4a04a4e4483143988)] ?_
  decide +kernel

theorem step362946 : Forces 13 101 14 [1,8,0,7,4,13,6,10,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step362947 : Forces 13 101 14 [1,8,0,7,4,0,6,10,13,12,2,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step278702 : Forces 13 101 13 [1,8,0,7,4,0,6,10,0,12,2,3] [] Required := by
  refine splitGap ?_ step362944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362945⟩, True.intro⟩, True.intro⟩, step362946⟩, True.intro⟩, True.intro⟩, step362947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190800 : Forces 13 101 12 [1,8,0,7,4,0,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step278698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278699⟩, True.intro⟩, True.intro⟩, step278700⟩, True.intro⟩, True.intro⟩, step278701⟩, step278702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119864 : Forces 13 101 11 [1,8,0,7,4,0,6,10,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step190800
  decide +kernel

theorem step278703 : Forces 13 101 13 [1,8,0,7,4,0,6,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step278704 : Forces 13 101 13 [1,8,12,7,4,0,6,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step362948 : Forces 13 101 14 [1,8,0,7,4,12,6,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362949 : Forces 13 101 14 [1,8,13,7,4,12,6,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step362950 : Forces 13 101 14 [1,8,0,7,4,12,6,13,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362951 : Forces 13 101 14 [1,8,0,7,4,12,6,0,10,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step278705 : Forces 13 101 13 [1,8,0,7,4,12,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step362948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362950⟩, True.intro⟩, step362951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362952 : Forces 13 101 14 [1,8,0,7,4,0,6,12,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362953 : Forces 13 101 14 [1,8,13,7,4,0,6,12,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step362954 : Forces 13 101 14 [1,8,0,7,4,13,6,12,10,0,2,3] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c520628e3c718838c2),(625,p 0xc98a48c520628e3c518828c2)] ?_
  decide +kernel

theorem step362955 : Forces 13 101 14 [1,8,0,7,4,0,6,12,10,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step278706 : Forces 13 101 13 [1,8,0,7,4,0,6,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step362952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362953⟩, True.intro⟩, True.intro⟩, step362954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362956 : Forces 13 101 14 [1,8,0,7,4,0,6,0,10,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step362957 : Forces 13 101 14 [1,8,13,7,4,0,6,0,10,12,2,3] [] Required := by
  refine collision 2 5 8 11 24 ?_
  decide +kernel

theorem step362958 : Forces 13 101 14 [1,8,0,7,4,13,6,0,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step435373 : Forces 13 101 16 [1,8,0,7,4,0,6,13,10,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435374 : Forces 13 101 16 [1,8,15,7,4,0,6,13,10,12,2,3] [] Required := by
  refine collision 0 3 8 11 24 ?_
  decide +kernel

theorem step435375 : Forces 13 101 16 [1,8,0,7,4,15,6,13,10,12,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step411094 : Forces 13 101 15 [1,8,0,7,4,0,6,13,10,12,2,3] [] Required := by
  refine splitGap ?_ step435373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435374⟩, True.intro⟩, True.intro⟩, step435375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362959 : Forces 13 101 14 [1,8,0,7,4,0,6,13,10,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411094
  decide +kernel

theorem step278707 : Forces 13 101 13 [1,8,0,7,4,0,6,0,10,12,2,3] [] Required := by
  refine splitGap ?_ step362956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362957⟩, True.intro⟩, True.intro⟩, step362958⟩, True.intro⟩, step362959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190801 : Forces 13 101 12 [1,8,0,7,4,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step278703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278704⟩, True.intro⟩, True.intro⟩, step278705⟩, True.intro⟩, step278706⟩, True.intro⟩, step278707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119865 : Forces 13 101 11 [1,8,0,7,4,0,6,0,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step190801
  decide +kernel

theorem step119866 : Forces 13 101 11 [1,8,0,7,4,0,6,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x990840631818c6)] ?_
  decide +kernel

theorem step65153 : Forces 13 101 10 [1,8,0,7,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119862⟩, True.intro⟩, True.intro⟩, step119863⟩, True.intro⟩, step119864⟩, step119865⟩, step119866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30758 : Forces 13 101 9 [1,8,0,7,4,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65153
  decide +kernel

theorem step30759 : Forces 13 101 9 [1,0,8,7,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 5001 [(48,p 0x32cb2620e44831439881cc3162882),(481,p 0x32cae4a0e448314398818c3162882),(192,p 0x329a6420e18c60e1882)] ?_
  decide +kernel

theorem step30760 : Forces 13 101 9 [1,0,0,7,4,8,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step30761 : Forces 13 101 9 [1,0,0,7,4,0,6,8,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step65154 : Forces 13 101 10 [1,0,0,7,4,0,6,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step278708 : Forces 13 101 13 [1,9,0,7,4,0,6,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step278709 : Forces 13 101 13 [1,9,12,7,4,0,6,0,8,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step278710 : Forces 13 101 13 [1,9,0,7,4,12,6,0,8,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0xc98a499310712830941442083c618830c2),(151,p 0x3262924c941c420c2c418820c2),(606,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step278711 : Forces 13 101 13 [1,9,0,7,4,0,6,12,8,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(86,p 0x64c5245a9044731439882c518828c2),(86,p 0x32629244731439882c518828c2)] ?_
  decide +kernel

theorem step362960 : Forces 13 101 14 [1,9,0,7,4,0,6,0,8,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step362961 : Forces 13 101 14 [1,9,13,7,4,0,6,0,8,12,2,3] [] Required := by
  refine collision 1 3 8 11 22 ?_
  decide +kernel

theorem step362962 : Forces 13 101 14 [1,9,0,7,4,13,6,0,8,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step362963 : Forces 13 101 14 [1,9,0,7,4,0,6,13,8,12,2,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step278712 : Forces 13 101 13 [1,9,0,7,4,0,6,0,8,12,2,3] [] Required := by
  refine splitGap ?_ step362960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362961⟩, True.intro⟩, True.intro⟩, step362962⟩, True.intro⟩, step362963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190802 : Forces 13 101 12 [1,9,0,7,4,0,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278709⟩, True.intro⟩, True.intro⟩, step278710⟩, True.intro⟩, step278711⟩, True.intro⟩, step278712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119867 : Forces 13 101 11 [1,9,0,7,4,0,6,0,8,0,2,3] [] Required := by
  refine advance 3 5 ?_ step190802
  decide +kernel

theorem step65155 : Forces 13 101 10 [1,9,0,7,4,0,6,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119867
  decide +kernel

theorem step65156 : Forces 13 101 10 [1,0,9,7,4,0,6,0,8,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step65157 : Forces 13 101 10 [1,0,0,7,4,9,6,0,8,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65158 : Forces 13 101 10 [1,0,0,7,4,0,6,9,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step65159 : Forces 13 101 10 [1,0,0,7,4,0,6,0,8,9,2,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step30762 : Forces 13 101 9 [1,0,0,7,4,0,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step65154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65155⟩, step65156⟩, True.intro⟩, True.intro⟩, step65157⟩, True.intro⟩, step65158⟩, True.intro⟩, step65159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30763 : Forces 13 101 9 [1,0,0,7,4,0,6,0,0,8,2,3] [] Required := by
  refine priced 20 [(1,p 0x1964c41c89062883106962882),(1,p 0x194c841c88e62873105922082),(3,p 0x990840631838a1082)] ?_
  decide +kernel

theorem step14074 : Forces 13 101 8 [1,0,0,7,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30758⟩, step30759⟩, True.intro⟩, True.intro⟩, step30760⟩, True.intro⟩, step30761⟩, step30762⟩, step30763⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
