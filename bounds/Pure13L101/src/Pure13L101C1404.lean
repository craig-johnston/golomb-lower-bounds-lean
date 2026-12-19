import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39813 : Forces 13 101 9 [1,0,7,0,5,0,0,3,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step143757 : Forces 13 101 11 [1,8,7,0,5,0,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step143758 : Forces 13 101 11 [1,8,7,10,5,0,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step143759 : Forces 13 101 11 [1,8,7,0,5,10,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step221721 : Forces 13 101 12 [1,8,7,0,5,0,10,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step221722 : Forces 13 101 12 [1,8,7,11,5,0,10,3,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step221723 : Forces 13 101 12 [1,8,7,0,5,11,10,3,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step314878 : Forces 13 101 13 [1,8,7,0,5,0,10,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step314879 : Forces 13 101 13 [1,8,7,12,5,0,10,3,11,0,4,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step450748 : Forces 13 101 19 [1,8,7,0,5,12,10,3,11,0,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450749 : Forces 13 101 19 [1,8,7,18,5,12,10,3,11,0,4,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step450750 : Forces 13 101 19 [1,8,7,0,5,12,10,3,11,18,4,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step450124 : Forces 13 101 18 [1,8,7,0,5,12,10,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step450748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447826 : Forces 13 101 17 [1,8,7,0,5,12,10,3,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step450124
  decide +kernel

theorem step440465 : Forces 13 101 16 [1,8,7,0,5,12,10,3,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step447826
  decide +kernel

theorem step422716 : Forces 13 101 15 [1,8,7,0,5,12,10,3,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step440465
  decide +kernel

theorem step385242 : Forces 13 101 14 [1,8,7,0,5,12,10,3,11,0,4,2] [] Required := by
  refine advance 7 9 ?_ step422716
  decide +kernel

theorem step314880 : Forces 13 101 13 [1,8,7,0,5,12,10,3,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step385242
  decide +kernel

theorem step314881 : Forces 13 101 13 [1,8,7,0,5,0,10,3,11,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step221724 : Forces 13 101 12 [1,8,7,0,5,0,10,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314879⟩, True.intro⟩, step314880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221725 : Forces 13 101 12 [1,8,7,0,5,0,10,3,0,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step143760 : Forces 13 101 11 [1,8,7,0,5,0,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221722⟩, True.intro⟩, step221723⟩, True.intro⟩, True.intro⟩, step221724⟩, step221725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221726 : Forces 13 101 12 [1,8,7,0,5,0,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step221727 : Forces 13 101 12 [1,8,7,11,5,0,0,3,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step221728 : Forces 13 101 12 [1,8,7,0,5,11,0,3,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step314882 : Forces 13 101 13 [1,8,7,0,5,0,11,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step314883 : Forces 13 101 13 [1,8,7,12,5,0,11,3,10,0,4,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step450751 : Forces 13 101 19 [1,8,7,0,5,12,11,3,10,0,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450752 : Forces 13 101 19 [1,8,7,18,5,12,11,3,10,0,4,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step450753 : Forces 13 101 19 [1,8,7,0,5,12,11,3,10,18,4,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step450125 : Forces 13 101 18 [1,8,7,0,5,12,11,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step450751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447827 : Forces 13 101 17 [1,8,7,0,5,12,11,3,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step450125
  decide +kernel

theorem step440466 : Forces 13 101 16 [1,8,7,0,5,12,11,3,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step447827
  decide +kernel

theorem step422717 : Forces 13 101 15 [1,8,7,0,5,12,11,3,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step440466
  decide +kernel

theorem step385243 : Forces 13 101 14 [1,8,7,0,5,12,11,3,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step422717
  decide +kernel

theorem step314884 : Forces 13 101 13 [1,8,7,0,5,12,11,3,10,0,4,2] [] Required := by
  refine advance 7 9 ?_ step385243
  decide +kernel

theorem step314885 : Forces 13 101 13 [1,8,7,0,5,0,11,3,10,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step221729 : Forces 13 101 12 [1,8,7,0,5,0,11,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314883⟩, True.intro⟩, step314884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221730 : Forces 13 101 12 [1,8,7,0,5,0,0,3,10,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step143761 : Forces 13 101 11 [1,8,7,0,5,0,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221727⟩, True.intro⟩, step221728⟩, step221729⟩, True.intro⟩, True.intro⟩, step221730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143762 : Forces 13 101 11 [1,8,7,0,5,0,0,3,0,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step82956 : Forces 13 101 10 [1,8,7,0,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143758⟩, True.intro⟩, step143759⟩, step143760⟩, True.intro⟩, step143761⟩, step143762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39814 : Forces 13 101 9 [1,8,7,0,5,0,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step82956
  decide +kernel

theorem step39815 : Forces 13 101 9 [1,0,7,8,5,0,0,3,0,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0x32c9894194c9314418820c31a3082),(371,p 0x32c989413448314318818c3162882),(185,p 0x194c94a089a318a18c4122082),(555,p 0x32992941118c60e1882)] ?_
  decide +kernel

theorem step82957 : Forces 13 101 10 [1,0,7,0,5,8,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step221731 : Forces 13 101 12 [1,9,7,0,5,8,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221732 : Forces 13 101 12 [1,9,7,11,5,8,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step314886 : Forces 13 101 13 [1,9,7,0,5,8,11,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step314887 : Forces 13 101 13 [1,9,7,12,5,8,11,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step450754 : Forces 13 101 19 [1,9,7,0,5,8,11,3,12,0,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450755 : Forces 13 101 19 [1,9,7,18,5,8,11,3,12,0,4,2] [] Required := by
  refine collision 1 4 5 9 34 ?_
  decide +kernel

theorem step450756 : Forces 13 101 19 [1,9,7,0,5,8,11,3,12,18,4,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step450126 : Forces 13 101 18 [1,9,7,0,5,8,11,3,12,0,4,2] [] Required := by
  refine splitGap ?_ step450754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447828 : Forces 13 101 17 [1,9,7,0,5,8,11,3,12,0,4,2] [] Required := by
  refine advance 0 3 ?_ step450126
  decide +kernel

theorem step440467 : Forces 13 101 16 [1,9,7,0,5,8,11,3,12,0,4,2] [] Required := by
  refine advance 1 3 ?_ step447828
  decide +kernel

theorem step422718 : Forces 13 101 15 [1,9,7,0,5,8,11,3,12,0,4,2] [] Required := by
  refine advance 7 9 ?_ step440467
  decide +kernel

theorem step385244 : Forces 13 101 14 [1,9,7,0,5,8,11,3,12,0,4,2] [] Required := by
  refine advance 6 8 ?_ step422718
  decide +kernel

theorem step314888 : Forces 13 101 13 [1,9,7,0,5,8,11,3,12,0,4,2] [] Required := by
  refine advance 4 6 ?_ step385244
  decide +kernel

theorem step314889 : Forces 13 101 13 [1,9,7,0,5,8,11,3,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221733 : Forces 13 101 12 [1,9,7,0,5,8,11,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314888⟩, step314889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314890 : Forces 13 101 13 [1,9,7,0,5,8,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step314891 : Forces 13 101 13 [1,9,7,12,5,8,0,3,11,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step450757 : Forces 13 101 19 [1,9,7,0,5,8,12,3,11,0,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450758 : Forces 13 101 19 [1,9,7,18,5,8,12,3,11,0,4,2] [] Required := by
  refine collision 1 4 5 9 34 ?_
  decide +kernel

theorem step450953 : Forces 13 101 20 [1,9,7,0,5,8,12,3,11,18,4,2] [19] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450954 : Forces 13 101 20 [1,9,7,19,5,8,12,3,11,18,4,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step450759 : Forces 13 101 19 [1,9,7,0,5,8,12,3,11,18,4,2] [] Required := by
  refine splitGap ?_ step450953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450127 : Forces 13 101 18 [1,9,7,0,5,8,12,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step450757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447829 : Forces 13 101 17 [1,9,7,0,5,8,12,3,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step450127
  decide +kernel

theorem step440468 : Forces 13 101 16 [1,9,7,0,5,8,12,3,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step447829
  decide +kernel

theorem step422719 : Forces 13 101 15 [1,9,7,0,5,8,12,3,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step440468
  decide +kernel

theorem step385245 : Forces 13 101 14 [1,9,7,0,5,8,12,3,11,0,4,2] [] Required := by
  refine advance 7 9 ?_ step422719
  decide +kernel

theorem step314892 : Forces 13 101 13 [1,9,7,0,5,8,12,3,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step385245
  decide +kernel

theorem step314893 : Forces 13 101 13 [1,9,7,0,5,8,0,3,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221734 : Forces 13 101 12 [1,9,7,0,5,8,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314891⟩, True.intro⟩, True.intro⟩, step314892⟩, True.intro⟩, True.intro⟩, step314893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221735 : Forces 13 101 12 [1,9,7,0,5,8,0,3,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143763 : Forces 13 101 11 [1,9,7,0,5,8,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221732⟩, True.intro⟩, True.intro⟩, step221733⟩, True.intro⟩, step221734⟩, step221735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82958 : Forces 13 101 10 [1,9,7,0,5,8,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143763
  decide +kernel

theorem step82959 : Forces 13 101 10 [1,0,7,9,5,8,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82960 : Forces 13 101 10 [1,0,7,0,5,8,9,3,0,0,4,2] [] Required := by
  refine priced 10005 [(128,p 0x1964c4a0624e312614929120831a3082),(257,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step82961 : Forces 13 101 10 [1,0,7,0,5,8,0,3,9,0,4,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step82962 : Forces 13 101 10 [1,0,7,0,5,8,0,3,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step39816 : Forces 13 101 9 [1,0,7,0,5,8,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82958⟩, True.intro⟩, step82959⟩, True.intro⟩, True.intro⟩, step82960⟩, True.intro⟩, step82961⟩, step82962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82963 : Forces 13 101 10 [1,0,7,0,5,0,8,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step314894 : Forces 13 101 13 [1,9,7,0,5,0,8,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step314895 : Forces 13 101 13 [1,9,7,12,5,0,8,3,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step314896 : Forces 13 101 13 [1,9,7,0,5,12,8,3,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step385246 : Forces 13 101 14 [1,9,7,0,5,0,8,3,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step422720 : Forces 13 101 15 [1,9,7,13,5,0,8,3,12,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step422721 : Forces 13 101 15 [1,9,7,13,5,14,8,3,12,0,4,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step422722 : Forces 13 101 15 [1,9,7,13,5,0,8,3,12,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step385247 : Forces 13 101 14 [1,9,7,13,5,0,8,3,12,0,4,2] [] Required := by
  refine splitGap ?_ step422720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422723 : Forces 13 101 15 [1,9,7,0,5,13,8,3,12,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step422724 : Forces 13 101 15 [1,9,7,14,5,13,8,3,12,0,4,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step422725 : Forces 13 101 15 [1,9,7,0,5,13,8,3,12,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step385248 : Forces 13 101 14 [1,9,7,0,5,13,8,3,12,0,4,2] [] Required := by
  refine splitGap ?_ step422723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385249 : Forces 13 101 14 [1,9,7,0,5,0,8,3,12,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step314897 : Forces 13 101 13 [1,9,7,0,5,0,8,3,12,0,4,2] [] Required := by
  refine splitGap ?_ step385246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385247⟩, True.intro⟩, step385248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314898 : Forces 13 101 13 [1,9,7,0,5,0,8,3,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221736 : Forces 13 101 12 [1,9,7,0,5,0,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314895⟩, True.intro⟩, step314896⟩, True.intro⟩, True.intro⟩, step314897⟩, step314898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143764 : Forces 13 101 11 [1,9,7,0,5,0,8,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step221736
  decide +kernel

theorem step82964 : Forces 13 101 10 [1,9,7,0,5,0,8,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143764
  decide +kernel

theorem step82965 : Forces 13 101 10 [1,0,7,9,5,0,8,3,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x1964c4a0524e4c8314418818c3162882),(238,p 0x653252812939118c5122082),(238,p 0x32992940f18c50e1882),(477,p 0xca64a5018c60e1882)] ?_
  decide +kernel

theorem step82966 : Forces 13 101 10 [1,0,7,0,5,9,8,3,0,0,4,2] [] Required := by
  refine priced 10005 [(128,p 0x1964c4a0624e312614929120831a3082),(257,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step82967 : Forces 13 101 10 [1,0,7,0,5,0,8,3,9,0,4,2] [] Required := by
  refine priced 9998 [(278,p 0x19314918a40c51c99262911c83162882),(555,p 0x19314918a40c51c992628d1883162882),(834,p 0x318c10840a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step143765 : Forces 13 101 11 [1,0,7,0,5,0,8,3,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step143766 : Forces 13 101 11 [1,10,7,0,5,0,8,3,0,9,4,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step143767 : Forces 13 101 11 [1,0,7,10,5,0,8,3,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step143768 : Forces 13 101 11 [1,0,7,0,5,10,8,3,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step143769 : Forces 13 101 11 [1,0,7,0,5,0,8,3,10,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82968 : Forces 13 101 10 [1,0,7,0,5,0,8,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step143765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143766⟩, True.intro⟩, step143767⟩, True.intro⟩, step143768⟩, True.intro⟩, True.intro⟩, step143769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39817 : Forces 13 101 9 [1,0,7,0,5,0,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82964⟩, True.intro⟩, step82965⟩, True.intro⟩, step82966⟩, True.intro⟩, True.intro⟩, step82967⟩, step82968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39818 : Forces 13 101 9 [1,0,7,0,5,0,0,3,8,0,4,2] [] Required := by
  refine priced 40 [(2,p 0x32629231482e992628d1883162882),(2,p 0x326292314826990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step82969 : Forces 13 101 10 [1,0,7,0,5,0,0,3,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82970 : Forces 13 101 10 [1,9,7,0,5,0,0,3,0,8,4,2] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step82971 : Forces 13 101 10 [1,0,7,9,5,0,0,3,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step82972 : Forces 13 101 10 [1,0,7,0,5,9,0,3,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step82973 : Forces 13 101 10 [1,0,7,0,5,0,9,3,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step82974 : Forces 13 101 10 [1,0,7,0,5,0,0,3,9,8,4,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39819 : Forces 13 101 9 [1,0,7,0,5,0,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step82969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82970⟩, True.intro⟩, step82971⟩, True.intro⟩, step82972⟩, step82973⟩, True.intro⟩, step82974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17966 : Forces 13 101 8 [1,0,7,0,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step39813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39814⟩, True.intro⟩, step39815⟩, True.intro⟩, step39816⟩, step39817⟩, True.intro⟩, step39818⟩, step39819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17967 : Forces 13 101 8 [1,0,0,7,5,0,0,3,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

theorem step39820 : Forces 13 101 9 [1,0,0,0,5,7,0,3,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step143770 : Forces 13 101 11 [1,8,0,0,5,7,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step221737 : Forces 13 101 12 [1,8,10,0,5,7,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221738 : Forces 13 101 12 [1,8,10,11,5,7,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0a92730939441c8),(454,p 0x1964c4a0992730839441c8)] ?_
  decide +kernel

theorem step221739 : Forces 13 101 12 [1,8,10,0,5,7,11,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step385250 : Forces 13 101 14 [1,8,10,0,5,7,0,3,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step385251 : Forces 13 101 14 [1,8,10,13,5,7,0,3,11,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step440469 : Forces 13 101 16 [1,8,10,0,5,7,13,3,11,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440470 : Forces 13 101 16 [1,8,10,15,5,7,13,3,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step440471 : Forces 13 101 16 [1,8,10,0,5,7,13,3,11,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step422726 : Forces 13 101 15 [1,8,10,0,5,7,13,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step440469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385252 : Forces 13 101 14 [1,8,10,0,5,7,13,3,11,0,4,2] [] Required := by
  refine advance 7 9 ?_ step422726
  decide +kernel

theorem step385253 : Forces 13 101 14 [1,8,10,0,5,7,0,3,11,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step314899 : Forces 13 101 13 [1,8,10,0,5,7,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step385250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385251⟩, True.intro⟩, True.intro⟩, step385252⟩, True.intro⟩, True.intro⟩, step385253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221740 : Forces 13 101 12 [1,8,10,0,5,7,0,3,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step314899
  decide +kernel

theorem step385254 : Forces 13 101 14 [1,8,10,0,5,7,0,3,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step385255 : Forces 13 101 14 [1,8,10,13,5,7,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step385256 : Forces 13 101 14 [1,8,10,0,5,7,13,3,0,11,4,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step422727 : Forces 13 101 15 [1,8,10,0,5,7,0,3,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step422728 : Forces 13 101 15 [1,8,10,14,5,7,0,3,13,11,4,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step422729 : Forces 13 101 15 [1,8,10,0,5,7,14,3,13,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step385257 : Forces 13 101 14 [1,8,10,0,5,7,0,3,13,11,4,2] [] Required := by
  refine splitGap ?_ step422727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422728⟩, True.intro⟩, True.intro⟩, step422729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314900 : Forces 13 101 13 [1,8,10,0,5,7,0,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step385254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385255⟩, True.intro⟩, True.intro⟩, step385256⟩, True.intro⟩, step385257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221741 : Forces 13 101 12 [1,8,10,0,5,7,0,3,0,11,4,2] [] Required := by
  refine advance 4 6 ?_ step314900
  decide +kernel

theorem step143771 : Forces 13 101 11 [1,8,10,0,5,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221738⟩, True.intro⟩, True.intro⟩, step221739⟩, True.intro⟩, step221740⟩, step221741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221742 : Forces 13 101 12 [1,8,0,10,5,7,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step221743 : Forces 13 101 12 [1,8,11,10,5,7,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0a92730939441c8),(454,p 0x1964c4a0992730839441c8)] ?_
  decide +kernel

theorem step221744 : Forces 13 101 12 [1,8,0,10,5,7,11,3,0,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x65931281493894984a4a34618830c2),(454,p 0x32c98940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step221745 : Forces 13 101 12 [1,8,0,10,5,7,0,3,11,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730839441c834518828c2)] ?_
  decide +kernel

theorem step221746 : Forces 13 101 12 [1,8,0,10,5,7,0,3,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step143772 : Forces 13 101 11 [1,8,0,10,5,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221744⟩, True.intro⟩, step221745⟩, step221746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143773 : Forces 13 101 11 [1,8,0,0,5,7,10,3,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x653252812938d1c318818c2)] ?_
  decide +kernel

theorem step221747 : Forces 13 101 12 [1,8,0,0,5,7,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step422730 : Forces 13 101 15 [1,8,11,0,5,7,0,3,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step422731 : Forces 13 101 15 [1,8,11,14,5,7,0,3,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step440472 : Forces 13 101 16 [1,8,11,0,5,7,14,3,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440473 : Forces 13 101 16 [1,8,11,15,5,7,14,3,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step440474 : Forces 13 101 16 [1,8,11,0,5,7,14,3,10,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step422732 : Forces 13 101 15 [1,8,11,0,5,7,14,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step440472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422733 : Forces 13 101 15 [1,8,11,0,5,7,0,3,10,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step385258 : Forces 13 101 14 [1,8,11,0,5,7,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step422730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422731⟩, True.intro⟩, True.intro⟩, step422732⟩, True.intro⟩, True.intro⟩, step422733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314901 : Forces 13 101 13 [1,8,11,0,5,7,0,3,10,0,4,2] [] Required := by
  refine advance 7 9 ?_ step385258
  decide +kernel

theorem step221748 : Forces 13 101 12 [1,8,11,0,5,7,0,3,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step314901
  decide +kernel

theorem step221749 : Forces 13 101 12 [1,8,0,11,5,7,0,3,10,0,4,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520a92730939441c834518828c2),(667,p 0xc98a48c520992730839439c834518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step221750 : Forces 13 101 12 [1,8,0,0,5,7,11,3,10,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x326292314814a39134518828c2),(715,p 0xc94a48b1c318818c2),(714,p 0x18c6)] ?_
  decide +kernel

theorem step221751 : Forces 13 101 12 [1,8,0,0,5,7,0,3,10,11,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e610728d2c318818c2),(1428,p 0x1618c6),(1429,p 0x18c6)] ?_
  decide +kernel

theorem step143774 : Forces 13 101 11 [1,8,0,0,5,7,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221748⟩, step221749⟩, True.intro⟩, True.intro⟩, step221750⟩, True.intro⟩, True.intro⟩, step221751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221752 : Forces 13 101 12 [1,8,0,0,5,7,0,3,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step385259 : Forces 13 101 14 [1,8,11,0,5,7,0,3,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step440475 : Forces 13 101 16 [1,8,11,13,5,7,0,3,0,10,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440476 : Forces 13 101 16 [1,8,11,13,5,7,15,3,0,10,4,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step440477 : Forces 13 101 16 [1,8,11,13,5,7,0,3,15,10,4,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step422734 : Forces 13 101 15 [1,8,11,13,5,7,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step440475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440476⟩, True.intro⟩, step440477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385260 : Forces 13 101 14 [1,8,11,13,5,7,0,3,0,10,4,2] [] Required := by
  refine advance 9 11 ?_ step422734
  decide +kernel

theorem step385261 : Forces 13 101 14 [1,8,11,0,5,7,13,3,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step385262 : Forces 13 101 14 [1,8,11,0,5,7,0,3,13,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314902 : Forces 13 101 13 [1,8,11,0,5,7,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step385259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385260⟩, True.intro⟩, True.intro⟩, step385261⟩, True.intro⟩, step385262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221753 : Forces 13 101 12 [1,8,11,0,5,7,0,3,0,10,4,2] [] Required := by
  refine advance 4 6 ?_ step314902
  decide +kernel

theorem step221754 : Forces 13 101 12 [1,8,0,11,5,7,0,3,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step221755 : Forces 13 101 12 [1,8,0,0,5,7,11,3,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step221756 : Forces 13 101 12 [1,8,0,0,5,7,0,3,11,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143775 : Forces 13 101 11 [1,8,0,0,5,7,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step221752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221753⟩, step221754⟩, True.intro⟩, True.intro⟩, step221755⟩, True.intro⟩, step221756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82975 : Forces 13 101 10 [1,8,0,0,5,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143771⟩, step143772⟩, True.intro⟩, True.intro⟩, step143773⟩, True.intro⟩, step143774⟩, step143775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39821 : Forces 13 101 9 [1,8,0,0,5,7,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step82975
  decide +kernel

theorem step82976 : Forces 13 101 10 [1,0,8,0,5,7,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step221757 : Forces 13 101 12 [1,9,8,0,5,7,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221758 : Forces 13 101 12 [1,9,8,11,5,7,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step221759 : Forces 13 101 12 [1,9,8,0,5,7,11,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step385263 : Forces 13 101 14 [1,9,8,0,5,7,0,3,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step385264 : Forces 13 101 14 [1,9,8,13,5,7,0,3,11,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step440478 : Forces 13 101 16 [1,9,8,0,5,7,13,3,11,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440479 : Forces 13 101 16 [1,9,8,15,5,7,13,3,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step440480 : Forces 13 101 16 [1,9,8,0,5,7,13,3,11,15,4,2] [] Required := by
  refine priced 10000 [(2000,p 0x1a2906)] ?_
  decide +kernel

theorem step422735 : Forces 13 101 15 [1,9,8,0,5,7,13,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step440478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385265 : Forces 13 101 14 [1,9,8,0,5,7,13,3,11,0,4,2] [] Required := by
  refine advance 7 9 ?_ step422735
  decide +kernel

theorem step385266 : Forces 13 101 14 [1,9,8,0,5,7,0,3,11,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step314903 : Forces 13 101 13 [1,9,8,0,5,7,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step385263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385264⟩, True.intro⟩, True.intro⟩, step385265⟩, True.intro⟩, True.intro⟩, step385266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221760 : Forces 13 101 12 [1,9,8,0,5,7,0,3,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step314903
  decide +kernel

theorem step221761 : Forces 13 101 12 [1,9,8,0,5,7,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143776 : Forces 13 101 11 [1,9,8,0,5,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221758⟩, True.intro⟩, True.intro⟩, step221759⟩, True.intro⟩, step221760⟩, step221761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82977 : Forces 13 101 10 [1,9,8,0,5,7,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143776
  decide +kernel

theorem step82978 : Forces 13 101 10 [1,0,8,9,5,7,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82979 : Forces 13 101 10 [1,0,8,0,5,7,9,3,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step82980 : Forces 13 101 10 [1,0,8,0,5,7,0,3,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step143777 : Forces 13 101 11 [1,0,8,0,5,7,0,3,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step422736 : Forces 13 101 15 [1,10,8,0,5,7,0,3,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step422737 : Forces 13 101 15 [1,10,8,14,5,7,0,3,0,9,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step447830 : Forces 13 101 17 [1,10,8,0,5,7,14,3,0,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447831 : Forces 13 101 17 [1,10,8,16,5,7,14,3,0,9,4,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step447832 : Forces 13 101 17 [1,10,8,0,5,7,14,3,16,9,4,2] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step440481 : Forces 13 101 16 [1,10,8,0,5,7,14,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step447830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422738 : Forces 13 101 15 [1,10,8,0,5,7,14,3,0,9,4,2] [] Required := by
  refine advance 9 12 ?_ step440481
  decide +kernel

theorem step422739 : Forces 13 101 15 [1,10,8,0,5,7,0,3,14,9,4,2] [] Required := by
  refine priced 7 [(1,p 0x990730839468a41842082102)] ?_
  decide +kernel

theorem step385267 : Forces 13 101 14 [1,10,8,0,5,7,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step422736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422737⟩, True.intro⟩, True.intro⟩, step422738⟩, True.intro⟩, step422739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314904 : Forces 13 101 13 [1,10,8,0,5,7,0,3,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step385267
  decide +kernel

theorem step221762 : Forces 13 101 12 [1,10,8,0,5,7,0,3,0,9,4,2] [] Required := by
  refine advance 4 6 ?_ step314904
  decide +kernel

theorem step143778 : Forces 13 101 11 [1,10,8,0,5,7,0,3,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step221762
  decide +kernel

theorem step143779 : Forces 13 101 11 [1,0,8,10,5,7,0,3,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step143780 : Forces 13 101 11 [1,0,8,0,5,7,10,3,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step143781 : Forces 13 101 11 [1,0,8,0,5,7,0,3,10,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82981 : Forces 13 101 10 [1,0,8,0,5,7,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step143777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143778⟩, True.intro⟩, step143779⟩, True.intro⟩, True.intro⟩, step143780⟩, True.intro⟩, step143781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39822 : Forces 13 101 9 [1,0,8,0,5,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82977⟩, True.intro⟩, step82978⟩, True.intro⟩, True.intro⟩, step82979⟩, True.intro⟩, step82980⟩, step82981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39823 : Forces 13 101 9 [1,0,0,8,5,7,0,3,0,0,4,2] [] Required := by
  refine priced 42 [(1,p 0x32c98941524e610728839069a3082),(2,p 0x32c98941524e61072883906962882),(1,p 0x32c98941320e61072883906962882)] ?_
  decide +kernel

theorem step39824 : Forces 13 101 9 [1,0,0,0,5,7,8,3,0,0,4,2] [] Required := by
  refine priced 10002 [(139,p 0x32c98940c49c624c3125269a24082),(87,p 0x32c98940c49c624c31252689a3082),(139,p 0x32c98940b49c4a4c25252689a3082),(102,p 0xca64a5025271a38e1882),(1263,p 0x65325281638e1882),(102,p 0x65325281638a1082),(66,p 0x264a5010840a1082)] ?_
  decide +kernel

theorem step39825 : Forces 13 101 9 [1,0,0,0,5,7,0,3,8,0,4,2] [] Required := by
  refine priced 9999 [(622,p 0x32629231482649cc24e51e6962882),(400,p 0x32629231482649cc24e51a5922082),(89,p 0x64c524629020e71a48e1882),(622,p 0x38a1082)] ?_
  decide +kernel

theorem step39826 : Forces 13 101 9 [1,0,0,0,5,7,0,3,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step17968 : Forces 13 101 8 [1,0,0,0,5,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step39820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39821⟩, step39822⟩, step39823⟩, True.intro⟩, True.intro⟩, step39824⟩, True.intro⟩, step39825⟩, step39826⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
