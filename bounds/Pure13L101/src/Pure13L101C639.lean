import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30456 : Forces 13 101 9 [1,0,4,0,0,0,0,6,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step30457 : Forces 13 101 9 [1,8,4,0,0,0,0,6,0,7,2,3] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step30458 : Forces 13 101 9 [1,0,4,8,0,0,0,6,0,7,2,3] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step118820 : Forces 13 101 11 [1,0,4,0,8,0,0,6,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step118821 : Forces 13 101 11 [1,10,4,0,8,0,0,6,0,7,2,3] [] Required := by
  refine priced 10002 [(667,p 0xc98941344831468c41852082902),(666,p 0x2e4a5044f18c5162106),(1334,p 0x12948f3463142108)] ?_
  decide +kernel

theorem step118822 : Forces 13 101 11 [1,0,4,10,8,0,0,6,0,7,2,3] [] Required := by
  refine priced 20 [(2,p 0xc989413448314318818c3162882),(1,p 0x264a5044f18c50e1882)] ?_
  decide +kernel

theorem step188880 : Forces 13 101 12 [1,0,4,0,8,10,0,6,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step188881 : Forces 13 101 12 [1,11,4,0,8,10,0,6,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step188882 : Forces 13 101 12 [1,0,4,11,8,10,0,6,0,7,2,3] [] Required := by
  refine priced 10000 [(833,p 0x3262504c939841ca1ce4162882),(834,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step361609 : Forces 13 101 14 [1,0,4,0,8,10,11,6,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step361610 : Forces 13 101 14 [1,13,4,0,8,10,11,6,0,7,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step361611 : Forces 13 101 14 [1,0,4,13,8,10,11,6,0,7,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step361612 : Forces 13 101 14 [1,0,4,0,8,10,11,6,13,7,2,3] [] Required := by
  refine priced 18 [(1,p 0xf1483162882),(1,p 0xd1083122082),(1,p 0x14840e1882)] ?_
  decide +kernel

theorem step276393 : Forces 13 101 13 [1,0,4,0,8,10,11,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step361609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step361610⟩, True.intro⟩, step361611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188883 : Forces 13 101 12 [1,0,4,0,8,10,11,6,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step276393
  decide +kernel

theorem step188884 : Forces 13 101 12 [1,0,4,0,8,10,0,6,11,7,2,3] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step118823 : Forces 13 101 11 [1,0,4,0,8,10,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step188880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188881⟩, True.intro⟩, step188882⟩, True.intro⟩, True.intro⟩, step188883⟩, True.intro⟩, step188884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188885 : Forces 13 101 12 [1,0,4,0,8,0,10,6,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step188886 : Forces 13 101 12 [1,11,4,0,8,0,10,6,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step188887 : Forces 13 101 12 [1,0,4,11,8,0,10,6,0,7,2,3] [] Required := by
  refine priced 10000 [(833,p 0x64c4a05a4e44831439881cc3162882),(417,p 0x12948f18c50e1882),(417,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step361613 : Forces 13 101 14 [1,0,4,0,8,11,10,6,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step361614 : Forces 13 101 14 [1,13,4,0,8,11,10,6,0,7,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98940949c68a41842082102),(2,p 0x2529122106)] ?_
  decide +kernel

theorem step361615 : Forces 13 101 14 [1,0,4,13,8,11,10,6,0,7,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step361616 : Forces 13 101 14 [1,0,4,0,8,11,10,6,13,7,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step276394 : Forces 13 101 13 [1,0,4,0,8,11,10,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step361613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step361614⟩, True.intro⟩, step361615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188888 : Forces 13 101 12 [1,0,4,0,8,11,10,6,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step276394
  decide +kernel

theorem step188889 : Forces 13 101 12 [1,0,4,0,8,0,10,6,11,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step118824 : Forces 13 101 11 [1,0,4,0,8,0,10,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step188885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188886⟩, True.intro⟩, step188887⟩, True.intro⟩, step188888⟩, True.intro⟩, True.intro⟩, step188889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118825 : Forces 13 101 11 [1,0,4,0,8,0,0,6,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step64526 : Forces 13 101 10 [1,0,4,0,8,0,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step118820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118821⟩, True.intro⟩, step118822⟩, True.intro⟩, step118823⟩, step118824⟩, True.intro⟩, step118825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30459 : Forces 13 101 9 [1,0,4,0,8,0,0,6,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step64526
  decide +kernel

theorem step30460 : Forces 13 101 9 [1,0,4,0,0,8,0,6,0,7,2,3] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step118826 : Forces 13 101 11 [1,0,4,0,0,0,8,6,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step118827 : Forces 13 101 11 [1,10,4,0,0,0,8,6,0,7,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step118828 : Forces 13 101 11 [1,0,4,10,0,0,8,6,0,7,2,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step188890 : Forces 13 101 12 [1,0,4,0,10,0,8,6,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step188891 : Forces 13 101 12 [1,11,4,0,10,0,8,6,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step188892 : Forces 13 101 12 [1,0,4,11,10,0,8,6,0,7,2,3] [] Required := by
  refine priced 10000 [(833,p 0x64c4a05a4e44831439881cc3162882),(417,p 0x12948f18c50e1882),(417,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step361617 : Forces 13 101 14 [1,0,4,0,10,11,8,6,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step361618 : Forces 13 101 14 [1,13,4,0,10,11,8,6,0,7,2,3] [] Required := by
  refine collision 0 2 6 8 14 ?_
  decide +kernel

theorem step434952 : Forces 13 101 16 [1,0,4,13,10,11,8,6,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step434953 : Forces 13 101 16 [1,15,4,13,10,11,8,6,0,7,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step434954 : Forces 13 101 16 [1,0,4,13,10,11,8,6,15,7,2,3] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step410339 : Forces 13 101 15 [1,0,4,13,10,11,8,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step434952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step434953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361619 : Forces 13 101 14 [1,0,4,13,10,11,8,6,0,7,2,3] [] Required := by
  refine advance 6 8 ?_ step410339
  decide +kernel

theorem step361620 : Forces 13 101 14 [1,0,4,0,10,11,8,6,13,7,2,3] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step276395 : Forces 13 101 13 [1,0,4,0,10,11,8,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step361617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step361618⟩, True.intro⟩, step361619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188893 : Forces 13 101 12 [1,0,4,0,10,11,8,6,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step276395
  decide +kernel

theorem step188894 : Forces 13 101 12 [1,0,4,0,10,0,8,6,11,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step118829 : Forces 13 101 11 [1,0,4,0,10,0,8,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step188890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188891⟩, True.intro⟩, step188892⟩, True.intro⟩, step188893⟩, True.intro⟩, True.intro⟩, step188894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188895 : Forces 13 101 12 [1,0,4,0,0,10,8,6,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step188896 : Forces 13 101 12 [1,11,4,0,0,10,8,6,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step188897 : Forces 13 101 12 [1,0,4,11,0,10,8,6,0,7,2,3] [] Required := by
  refine priced 5001 [(341,p 0x64c4a0624e25262241481ca3162882),(568,p 0x4a5214a50e1882)] ?_
  decide +kernel

theorem step361621 : Forces 13 101 14 [1,0,4,0,11,10,8,6,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step361622 : Forces 13 101 14 [1,13,4,0,11,10,8,6,0,7,2,3] [] Required := by
  refine collision 0 2 6 8 14 ?_
  decide +kernel

theorem step361623 : Forces 13 101 14 [1,0,4,13,11,10,8,6,0,7,2,3] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step361624 : Forces 13 101 14 [1,0,4,0,11,10,8,6,13,7,2,3] [] Required := by
  refine priced 18 [(1,p 0xf1483162882),(1,p 0xd1083122082),(1,p 0x14840e1882)] ?_
  decide +kernel

theorem step276396 : Forces 13 101 13 [1,0,4,0,11,10,8,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step361621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step361622⟩, True.intro⟩, step361623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188898 : Forces 13 101 12 [1,0,4,0,11,10,8,6,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step276396
  decide +kernel

theorem step188899 : Forces 13 101 12 [1,0,4,0,0,10,8,6,11,7,2,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step118830 : Forces 13 101 11 [1,0,4,0,0,10,8,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step188895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188896⟩, True.intro⟩, step188897⟩, step188898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118831 : Forces 13 101 11 [1,0,4,0,0,0,8,6,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x1344f1483162882),(1,p 0x113cd1083122082),(1,p 0x3cd14840e1882)] ?_
  decide +kernel

theorem step64527 : Forces 13 101 10 [1,0,4,0,0,0,8,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step118826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118827⟩, True.intro⟩, step118828⟩, step118829⟩, step118830⟩, True.intro⟩, True.intro⟩, step118831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30461 : Forces 13 101 9 [1,0,4,0,0,0,8,6,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step64527
  decide +kernel

theorem step30462 : Forces 13 101 9 [1,0,4,0,0,0,0,6,8,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step13980 : Forces 13 101 8 [1,0,4,0,0,0,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step30456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30457⟩, True.intro⟩, step30458⟩, step30459⟩, step30460⟩, step30461⟩, True.intro⟩, step30462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13981 : Forces 13 101 8 [1,0,4,0,0,0,0,0,6,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step13982 : Forces 13 101 8 [1,7,4,0,0,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249a279a58841842082102),(1666,p 0x89e6962108),(3334,p 0x2279a294a)] ?_
  decide +kernel

theorem step13983 : Forces 13 101 8 [1,0,4,7,0,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(231,p 0x64c524ca699e394818a3162882),(77,p 0x64c524ca699e314818a3162882),(230,p 0x64c524ba699e314818a3162882),(308,p 0x64c524aa699e314814a3122082),(231,p 0x64c5249a699e314814a3122082),(308,p 0x64c5249a689a314814a3122082),(153,p 0x133cd14a50e1882)] ?_
  decide +kernel

theorem step30463 : Forces 13 101 9 [1,0,4,0,7,0,0,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step118832 : Forces 13 101 11 [1,8,4,0,7,0,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step118833 : Forces 13 101 11 [1,8,4,10,7,0,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step188900 : Forces 13 101 12 [1,8,4,0,7,10,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188901 : Forces 13 101 12 [1,8,4,11,7,10,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step410340 : Forces 13 101 15 [1,8,4,0,7,10,11,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410341 : Forces 13 101 15 [1,8,4,14,7,10,11,0,6,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step434955 : Forces 13 101 16 [1,8,4,0,7,10,11,14,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434956 : Forces 13 101 16 [1,8,4,15,7,10,11,14,6,0,2,3] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step434957 : Forces 13 101 16 [1,8,4,0,7,10,11,14,6,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step410342 : Forces 13 101 15 [1,8,4,0,7,10,11,14,6,0,2,3] [] Required := by
  refine splitGap ?_ step434955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410343 : Forces 13 101 15 [1,8,4,0,7,10,11,0,6,14,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x4c841c58841842082102),(2857,p 0x94202108)] ?_
  decide +kernel

theorem step361625 : Forces 13 101 14 [1,8,4,0,7,10,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step410340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410342⟩, True.intro⟩, step410343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276397 : Forces 13 101 13 [1,8,4,0,7,10,11,0,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361625
  decide +kernel

theorem step188902 : Forces 13 101 12 [1,8,4,0,7,10,11,0,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276397
  decide +kernel

theorem step188903 : Forces 13 101 12 [1,8,4,0,7,10,0,11,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step188904 : Forces 13 101 12 [1,8,4,0,7,10,0,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118834 : Forces 13 101 11 [1,8,4,0,7,10,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step188900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188901⟩, True.intro⟩, True.intro⟩, step188902⟩, step188903⟩, True.intro⟩, step188904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188905 : Forces 13 101 12 [1,8,4,0,7,0,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188906 : Forces 13 101 12 [1,8,4,11,7,0,10,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step410344 : Forces 13 101 15 [1,8,4,0,7,11,10,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410345 : Forces 13 101 15 [1,8,4,14,7,11,10,0,6,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step434958 : Forces 13 101 16 [1,8,4,0,7,11,10,14,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434959 : Forces 13 101 16 [1,8,4,15,7,11,10,14,6,0,2,3] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step434960 : Forces 13 101 16 [1,8,4,0,7,11,10,14,6,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step410346 : Forces 13 101 15 [1,8,4,0,7,11,10,14,6,0,2,3] [] Required := by
  refine splitGap ?_ step434958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410347 : Forces 13 101 15 [1,8,4,0,7,11,10,0,6,14,2,3] [] Required := by
  refine priced 3 [(1,p 0x132107162106)] ?_
  decide +kernel

theorem step361626 : Forces 13 101 14 [1,8,4,0,7,11,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step410344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410346⟩, True.intro⟩, step410347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276398 : Forces 13 101 13 [1,8,4,0,7,11,10,0,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361626
  decide +kernel

theorem step188907 : Forces 13 101 12 [1,8,4,0,7,11,10,0,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276398
  decide +kernel

theorem step410348 : Forces 13 101 15 [1,8,4,0,7,0,10,11,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410349 : Forces 13 101 15 [1,8,4,14,7,0,10,11,6,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step410350 : Forces 13 101 15 [1,8,4,0,7,14,10,11,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step410351 : Forces 13 101 15 [1,8,4,0,7,0,10,11,6,14,2,3] [] Required := by
  refine priced 7 [(1,p 0x44731458a41852082102)] ?_
  decide +kernel

theorem step361627 : Forces 13 101 14 [1,8,4,0,7,0,10,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step410348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410349⟩, True.intro⟩, step410350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276399 : Forces 13 101 13 [1,8,4,0,7,0,10,11,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361627
  decide +kernel

theorem step188908 : Forces 13 101 12 [1,8,4,0,7,0,10,11,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276399
  decide +kernel

theorem step188909 : Forces 13 101 12 [1,8,4,0,7,0,10,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118835 : Forces 13 101 11 [1,8,4,0,7,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step188905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188906⟩, True.intro⟩, step188907⟩, True.intro⟩, step188908⟩, True.intro⟩, step188909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188910 : Forces 13 101 12 [1,8,4,0,7,0,0,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step188911 : Forces 13 101 12 [1,8,4,11,7,0,0,10,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step410352 : Forces 13 101 15 [1,8,4,0,7,11,0,10,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step410353 : Forces 13 101 15 [1,8,4,14,7,11,0,10,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step434961 : Forces 13 101 16 [1,8,4,0,7,11,14,10,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434962 : Forces 13 101 16 [1,8,4,15,7,11,14,10,6,0,2,3] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step450908 : Forces 13 101 20 [1,8,4,0,7,11,14,10,6,15,2,3] [19] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450909 : Forces 13 101 20 [1,8,4,19,7,11,14,10,6,15,2,3] [] Required := by
  refine collision 3 5 8 12 26 ?_
  decide +kernel

theorem step450581 : Forces 13 101 19 [1,8,4,0,7,11,14,10,6,15,2,3] [] Required := by
  refine splitGap ?_ step450908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449502 : Forces 13 101 18 [1,8,4,0,7,11,14,10,6,15,2,3] [] Required := by
  refine advance 4 6 ?_ step450581
  decide +kernel

theorem step445515 : Forces 13 101 17 [1,8,4,0,7,11,14,10,6,15,2,3] [] Required := by
  refine advance 9 11 ?_ step449502
  decide +kernel

theorem step434963 : Forces 13 101 16 [1,8,4,0,7,11,14,10,6,15,2,3] [] Required := by
  refine advance 7 9 ?_ step445515
  decide +kernel

theorem step410354 : Forces 13 101 15 [1,8,4,0,7,11,14,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step434961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410355 : Forces 13 101 15 [1,8,4,0,7,11,0,10,6,14,2,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step361628 : Forces 13 101 14 [1,8,4,0,7,11,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step410352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410353⟩, True.intro⟩, True.intro⟩, step410354⟩, True.intro⟩, True.intro⟩, step410355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276400 : Forces 13 101 13 [1,8,4,0,7,11,0,10,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361628
  decide +kernel

theorem step188912 : Forces 13 101 12 [1,8,4,0,7,11,0,10,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276400
  decide +kernel

theorem step410356 : Forces 13 101 15 [1,8,4,0,7,0,11,10,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410357 : Forces 13 101 15 [1,8,4,14,7,0,11,10,6,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step410358 : Forces 13 101 15 [1,8,4,0,7,14,11,10,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step410359 : Forces 13 101 15 [1,8,4,0,7,0,11,10,6,14,2,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step361629 : Forces 13 101 14 [1,8,4,0,7,0,11,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step410356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410357⟩, True.intro⟩, step410358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276401 : Forces 13 101 13 [1,8,4,0,7,0,11,10,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361629
  decide +kernel

theorem step188913 : Forces 13 101 12 [1,8,4,0,7,0,11,10,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276401
  decide +kernel

theorem step188914 : Forces 13 101 12 [1,8,4,0,7,0,0,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step118836 : Forces 13 101 11 [1,8,4,0,7,0,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step188910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188911⟩, True.intro⟩, step188912⟩, step188913⟩, True.intro⟩, True.intro⟩, step188914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118837 : Forces 13 101 11 [1,8,4,0,7,0,0,0,6,10,2,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step64528 : Forces 13 101 10 [1,8,4,0,7,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step118832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118833⟩, True.intro⟩, step118834⟩, step118835⟩, step118836⟩, True.intro⟩, step118837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30464 : Forces 13 101 9 [1,8,4,0,7,0,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64528
  decide +kernel

theorem step30465 : Forces 13 101 9 [1,0,4,8,7,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x193149329a6418a1cc4162882),(159,p 0x193149269a2398a18c4162882),(396,p 0x193149269a2398a18c4122082),(159,p 0x1931492699e398a18c4122082),(80,p 0x4d118c60e1882)] ?_
  decide +kernel

theorem step64529 : Forces 13 101 10 [1,0,4,0,7,8,0,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step188915 : Forces 13 101 12 [1,9,4,0,7,8,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188916 : Forces 13 101 12 [1,9,4,11,7,8,0,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step276402 : Forces 13 101 13 [1,9,4,0,7,8,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276403 : Forces 13 101 13 [1,9,4,12,7,8,11,0,6,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step445516 : Forces 13 101 17 [1,9,4,0,7,8,11,12,6,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445517 : Forces 13 101 17 [1,9,4,16,7,8,11,12,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step445518 : Forces 13 101 17 [1,9,4,0,7,8,11,12,6,16,2,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step434964 : Forces 13 101 16 [1,9,4,0,7,8,11,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step445516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410360 : Forces 13 101 15 [1,9,4,0,7,8,11,12,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step434964
  decide +kernel

theorem step361630 : Forces 13 101 14 [1,9,4,0,7,8,11,12,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410360
  decide +kernel

theorem step276404 : Forces 13 101 13 [1,9,4,0,7,8,11,12,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361630
  decide +kernel

theorem step276405 : Forces 13 101 13 [1,9,4,0,7,8,11,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step188917 : Forces 13 101 12 [1,9,4,0,7,8,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step276402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276404⟩, True.intro⟩, step276405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276406 : Forces 13 101 13 [1,9,4,0,7,8,0,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276407 : Forces 13 101 13 [1,9,4,12,7,8,0,11,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445519 : Forces 13 101 17 [1,9,4,0,7,8,12,11,6,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445520 : Forces 13 101 17 [1,9,4,16,7,8,12,11,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step445521 : Forces 13 101 17 [1,9,4,0,7,8,12,11,6,16,2,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step434965 : Forces 13 101 16 [1,9,4,0,7,8,12,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step445519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410361 : Forces 13 101 15 [1,9,4,0,7,8,12,11,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step434965
  decide +kernel

theorem step361631 : Forces 13 101 14 [1,9,4,0,7,8,12,11,6,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410361
  decide +kernel

theorem step276408 : Forces 13 101 13 [1,9,4,0,7,8,12,11,6,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361631
  decide +kernel

theorem step276409 : Forces 13 101 13 [1,9,4,0,7,8,0,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step188918 : Forces 13 101 12 [1,9,4,0,7,8,0,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step276406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276407⟩, True.intro⟩, True.intro⟩, step276408⟩, True.intro⟩, True.intro⟩, step276409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188919 : Forces 13 101 12 [1,9,4,0,7,8,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118838 : Forces 13 101 11 [1,9,4,0,7,8,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step188915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188916⟩, True.intro⟩, True.intro⟩, step188917⟩, step188918⟩, True.intro⟩, step188919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64530 : Forces 13 101 10 [1,9,4,0,7,8,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118838
  decide +kernel

theorem step64531 : Forces 13 101 10 [1,0,4,9,7,8,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step118839 : Forces 13 101 11 [1,0,4,0,7,8,9,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118840 : Forces 13 101 11 [1,10,4,0,7,8,9,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118841 : Forces 13 101 11 [1,0,4,10,7,8,9,0,6,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step188920 : Forces 13 101 12 [1,0,4,0,7,8,9,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188921 : Forces 13 101 12 [1,11,4,0,7,8,9,10,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step188922 : Forces 13 101 12 [1,0,4,11,7,8,9,10,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step188923 : Forces 13 101 12 [1,0,4,0,7,8,9,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step118842 : Forces 13 101 11 [1,0,4,0,7,8,9,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step188920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188921⟩, True.intro⟩, step188922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118843 : Forces 13 101 11 [1,0,4,0,7,8,9,0,6,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step64532 : Forces 13 101 10 [1,0,4,0,7,8,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step118839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118840⟩, True.intro⟩, step118841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118842⟩, True.intro⟩, step118843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64533 : Forces 13 101 10 [1,0,4,0,7,8,0,9,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step64534 : Forces 13 101 10 [1,0,4,0,7,8,0,0,6,9,2,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step30466 : Forces 13 101 9 [1,0,4,0,7,8,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step64529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64530⟩, True.intro⟩, step64531⟩, True.intro⟩, True.intro⟩, step64532⟩, step64533⟩, True.intro⟩, step64534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64535 : Forces 13 101 10 [1,0,4,0,7,0,8,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step188924 : Forces 13 101 12 [1,9,4,0,7,0,8,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188925 : Forces 13 101 12 [1,9,4,11,7,0,8,0,6,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0x32629264b41c99262873103986),(345,p 0x193149264a0e4c73143188),(689,p 0xc98a493250722398a)] ?_
  decide +kernel

theorem step276410 : Forces 13 101 13 [1,9,4,0,7,11,8,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276411 : Forces 13 101 13 [1,9,4,12,7,11,8,0,6,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step276412 : Forces 13 101 13 [1,9,4,0,7,11,8,12,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step276413 : Forces 13 101 13 [1,9,4,0,7,11,8,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step188926 : Forces 13 101 12 [1,9,4,0,7,11,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step276410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276412⟩, True.intro⟩, step276413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276414 : Forces 13 101 13 [1,9,4,0,7,0,8,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276415 : Forces 13 101 13 [1,9,4,12,7,0,8,11,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step276416 : Forces 13 101 13 [1,9,4,0,7,12,8,11,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step276417 : Forces 13 101 13 [1,9,4,0,7,0,8,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step188927 : Forces 13 101 12 [1,9,4,0,7,0,8,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step276414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276415⟩, True.intro⟩, step276416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188928 : Forces 13 101 12 [1,9,4,0,7,0,8,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118844 : Forces 13 101 11 [1,9,4,0,7,0,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step188924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188925⟩, True.intro⟩, step188926⟩, True.intro⟩, step188927⟩, True.intro⟩, step188928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64536 : Forces 13 101 10 [1,9,4,0,7,0,8,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118844
  decide +kernel

theorem step64537 : Forces 13 101 10 [1,0,4,9,7,0,8,0,6,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step118845 : Forces 13 101 11 [1,0,4,0,7,9,8,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step276418 : Forces 13 101 13 [1,10,4,0,7,9,8,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276419 : Forces 13 101 13 [1,10,4,12,7,9,8,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step361632 : Forces 13 101 14 [1,10,4,0,7,9,8,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step361633 : Forces 13 101 14 [1,10,4,13,7,9,8,12,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step361634 : Forces 13 101 14 [1,10,4,0,7,9,8,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step276420 : Forces 13 101 13 [1,10,4,0,7,9,8,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step361632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276421 : Forces 13 101 13 [1,10,4,0,7,9,8,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step188929 : Forces 13 101 12 [1,10,4,0,7,9,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step276418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276420⟩, True.intro⟩, step276421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118846 : Forces 13 101 11 [1,10,4,0,7,9,8,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188929
  decide +kernel

theorem step118847 : Forces 13 101 11 [1,0,4,10,7,9,8,0,6,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step118848 : Forces 13 101 11 [1,0,4,0,7,9,8,10,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step118849 : Forces 13 101 11 [1,0,4,0,7,9,8,0,6,10,2,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step64538 : Forces 13 101 10 [1,0,4,0,7,9,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step118845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118846⟩, True.intro⟩, step118847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118848⟩, True.intro⟩, step118849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118850 : Forces 13 101 11 [1,0,4,0,7,0,8,9,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118851 : Forces 13 101 11 [1,10,4,0,7,0,8,9,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step118852 : Forces 13 101 11 [1,0,4,10,7,0,8,9,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step118853 : Forces 13 101 11 [1,0,4,0,7,10,8,9,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step118854 : Forces 13 101 11 [1,0,4,0,7,0,8,9,6,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step64539 : Forces 13 101 10 [1,0,4,0,7,0,8,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step118850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118851⟩, True.intro⟩, step118852⟩, True.intro⟩, step118853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64540 : Forces 13 101 10 [1,0,4,0,7,0,8,0,6,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30467 : Forces 13 101 9 [1,0,4,0,7,0,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step64535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64536⟩, True.intro⟩, step64537⟩, True.intro⟩, step64538⟩, True.intro⟩, step64539⟩, True.intro⟩, step64540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64541 : Forces 13 101 10 [1,0,4,0,7,0,0,8,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step64542 : Forces 13 101 10 [1,9,4,0,7,0,0,8,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step64543 : Forces 13 101 10 [1,0,4,9,7,0,0,8,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c5209a6418a1cc4162882)] ?_
  decide +kernel

theorem step118855 : Forces 13 101 11 [1,0,4,0,7,9,0,8,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step118856 : Forces 13 101 11 [1,10,4,0,7,9,0,8,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step118857 : Forces 13 101 11 [1,0,4,10,7,9,0,8,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step118858 : Forces 13 101 11 [1,0,4,0,7,9,10,8,6,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f1883162882)] ?_
  decide +kernel

theorem step118859 : Forces 13 101 11 [1,0,4,0,7,9,0,8,6,10,2,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step64544 : Forces 13 101 10 [1,0,4,0,7,9,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step118855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118856⟩, True.intro⟩, step118857⟩, True.intro⟩, True.intro⟩, step118858⟩, True.intro⟩, True.intro⟩, step118859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118860 : Forces 13 101 11 [1,0,4,0,7,0,9,8,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118861 : Forces 13 101 11 [1,10,4,0,7,0,9,8,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step118862 : Forces 13 101 11 [1,0,4,10,7,0,9,8,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step118863 : Forces 13 101 11 [1,0,4,0,7,10,9,8,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step118864 : Forces 13 101 11 [1,0,4,0,7,0,9,8,6,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step64545 : Forces 13 101 10 [1,0,4,0,7,0,9,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step118860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118861⟩, True.intro⟩, step118862⟩, True.intro⟩, step118863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64546 : Forces 13 101 10 [1,0,4,0,7,0,0,8,6,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step30468 : Forces 13 101 9 [1,0,4,0,7,0,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step64541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64542⟩, True.intro⟩, step64543⟩, True.intro⟩, step64544⟩, step64545⟩, True.intro⟩, True.intro⟩, step64546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30469 : Forces 13 101 9 [1,0,4,0,7,0,0,0,6,8,2,3] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step13984 : Forces 13 101 8 [1,0,4,0,7,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step30463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30464⟩, True.intro⟩, step30465⟩, True.intro⟩, step30466⟩, step30467⟩, step30468⟩, True.intro⟩, step30469⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
