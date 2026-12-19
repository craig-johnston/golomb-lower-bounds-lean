import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step135550 : Forces 13 101 11 [1,4,0,0,3,8,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step304815 : Forces 13 101 13 [1,4,10,0,3,8,0,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step304816 : Forces 13 101 13 [1,4,10,12,3,8,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step377886 : Forces 13 101 14 [1,4,10,0,3,8,12,6,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step377887 : Forces 13 101 14 [1,4,10,13,3,8,12,6,0,0,7,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step446749 : Forces 13 101 17 [1,4,10,0,3,8,12,6,13,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446750 : Forces 13 101 17 [1,4,10,16,3,8,12,6,13,0,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step446751 : Forces 13 101 17 [1,4,10,0,3,8,12,6,13,16,7,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step438681 : Forces 13 101 16 [1,4,10,0,3,8,12,6,13,0,7,2] [] Required := by
  refine splitGap ?_ step446749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418718 : Forces 13 101 15 [1,4,10,0,3,8,12,6,13,0,7,2] [] Required := by
  refine advance 0 3 ?_ step438681
  decide +kernel

theorem step377888 : Forces 13 101 14 [1,4,10,0,3,8,12,6,13,0,7,2] [] Required := by
  refine advance 1 3 ?_ step418718
  decide +kernel

theorem step377889 : Forces 13 101 14 [1,4,10,0,3,8,12,6,0,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step304817 : Forces 13 101 13 [1,4,10,0,3,8,12,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step377886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377888⟩, step377889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377890 : Forces 13 101 14 [1,4,10,0,3,8,0,6,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step377891 : Forces 13 101 14 [1,4,10,13,3,8,0,6,12,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446752 : Forces 13 101 17 [1,4,10,0,3,8,13,6,12,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446753 : Forces 13 101 17 [1,4,10,16,3,8,13,6,12,0,7,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step449929 : Forces 13 101 18 [1,4,10,0,3,8,13,6,12,16,7,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449930 : Forces 13 101 18 [1,4,10,17,3,8,13,6,12,16,7,2] [] Required := by
  refine collision 0 5 8 11 35 ?_
  decide +kernel

theorem step446754 : Forces 13 101 17 [1,4,10,0,3,8,13,6,12,16,7,2] [] Required := by
  refine splitGap ?_ step449929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438682 : Forces 13 101 16 [1,4,10,0,3,8,13,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step446752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418719 : Forces 13 101 15 [1,4,10,0,3,8,13,6,12,0,7,2] [] Required := by
  refine advance 0 3 ?_ step438682
  decide +kernel

theorem step377892 : Forces 13 101 14 [1,4,10,0,3,8,13,6,12,0,7,2] [] Required := by
  refine advance 1 3 ?_ step418719
  decide +kernel

theorem step446755 : Forces 13 101 17 [1,4,10,0,3,8,0,6,12,13,7,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446756 : Forces 13 101 17 [1,4,10,16,3,8,0,6,12,13,7,2] [] Required := by
  refine collision 0 5 8 12 34 ?_
  decide +kernel

theorem step446757 : Forces 13 101 17 [1,4,10,0,3,8,16,6,12,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step438683 : Forces 13 101 16 [1,4,10,0,3,8,0,6,12,13,7,2] [] Required := by
  refine splitGap ?_ step446755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446756⟩, True.intro⟩, True.intro⟩, step446757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418720 : Forces 13 101 15 [1,4,10,0,3,8,0,6,12,13,7,2] [] Required := by
  refine advance 0 3 ?_ step438683
  decide +kernel

theorem step377893 : Forces 13 101 14 [1,4,10,0,3,8,0,6,12,13,7,2] [] Required := by
  refine advance 1 3 ?_ step418720
  decide +kernel

theorem step304818 : Forces 13 101 13 [1,4,10,0,3,8,0,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step377890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377891⟩, True.intro⟩, True.intro⟩, step377892⟩, True.intro⟩, True.intro⟩, step377893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377894 : Forces 13 101 14 [1,4,10,0,3,8,0,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step377895 : Forces 13 101 14 [1,4,10,13,3,8,0,6,0,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step377896 : Forces 13 101 14 [1,4,10,0,3,8,13,6,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step377897 : Forces 13 101 14 [1,4,10,0,3,8,0,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step304819 : Forces 13 101 13 [1,4,10,0,3,8,0,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step377894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377895⟩, True.intro⟩, True.intro⟩, step377896⟩, True.intro⟩, step377897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212194 : Forces 13 101 12 [1,4,10,0,3,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step304815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304816⟩, True.intro⟩, True.intro⟩, step304817⟩, True.intro⟩, step304818⟩, step304819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135551 : Forces 13 101 11 [1,4,10,0,3,8,0,6,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step212194
  decide +kernel

theorem step135552 : Forces 13 101 11 [1,4,0,10,3,8,0,6,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0992730839441c834618830c2),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step304820 : Forces 13 101 13 [1,4,0,0,3,8,10,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step304821 : Forces 13 101 13 [1,4,12,0,3,8,10,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step304822 : Forces 13 101 13 [1,4,0,12,3,8,10,6,0,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x65931281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step304823 : Forces 13 101 13 [1,4,0,0,3,8,10,6,12,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step304824 : Forces 13 101 13 [1,4,0,0,3,8,10,6,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step212195 : Forces 13 101 12 [1,4,0,0,3,8,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step304820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304821⟩, step304822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304823⟩, step304824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135553 : Forces 13 101 11 [1,4,0,0,3,8,10,6,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step212195
  decide +kernel

theorem step304825 : Forces 13 101 13 [1,4,0,0,3,8,0,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step304826 : Forces 13 101 13 [1,4,12,0,3,8,0,6,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step304827 : Forces 13 101 13 [1,4,0,12,3,8,0,6,10,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step377898 : Forces 13 101 14 [1,4,0,0,3,8,12,6,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step377899 : Forces 13 101 14 [1,4,13,0,3,8,12,6,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step377900 : Forces 13 101 14 [1,4,0,13,3,8,12,6,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step377901 : Forces 13 101 14 [1,4,0,0,3,8,12,6,10,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step304828 : Forces 13 101 13 [1,4,0,0,3,8,12,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step377898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377899⟩, step377900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377902 : Forces 13 101 14 [1,4,0,0,3,8,0,6,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step418721 : Forces 13 101 15 [1,4,13,0,3,8,0,6,10,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step418722 : Forces 13 101 15 [1,4,13,14,3,8,0,6,10,12,7,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step418723 : Forces 13 101 15 [1,4,13,0,3,8,14,6,10,12,7,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step377903 : Forces 13 101 14 [1,4,13,0,3,8,0,6,10,12,7,2] [] Required := by
  refine splitGap ?_ step418721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418722⟩, True.intro⟩, True.intro⟩, step418723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377904 : Forces 13 101 14 [1,4,0,13,3,8,0,6,10,12,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step377905 : Forces 13 101 14 [1,4,0,0,3,8,13,6,10,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step304829 : Forces 13 101 13 [1,4,0,0,3,8,0,6,10,12,7,2] [] Required := by
  refine splitGap ?_ step377902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377903⟩, step377904⟩, True.intro⟩, True.intro⟩, step377905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212196 : Forces 13 101 12 [1,4,0,0,3,8,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step304825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304826⟩, step304827⟩, True.intro⟩, True.intro⟩, step304828⟩, True.intro⟩, True.intro⟩, step304829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135554 : Forces 13 101 11 [1,4,0,0,3,8,0,6,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step212196
  decide +kernel

theorem step304830 : Forces 13 101 13 [1,4,0,0,3,8,0,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step304831 : Forces 13 101 13 [1,4,12,0,3,8,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step377906 : Forces 13 101 14 [1,4,0,12,3,8,0,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step377907 : Forces 13 101 14 [1,4,13,12,3,8,0,6,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step377908 : Forces 13 101 14 [1,4,0,12,3,8,13,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step377909 : Forces 13 101 14 [1,4,0,12,3,8,0,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step304832 : Forces 13 101 13 [1,4,0,12,3,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step377906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377908⟩, True.intro⟩, step377909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377910 : Forces 13 101 14 [1,4,0,0,3,8,12,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step377911 : Forces 13 101 14 [1,4,13,0,3,8,12,6,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step418724 : Forces 13 101 15 [1,4,0,13,3,8,12,6,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418725 : Forces 13 101 15 [1,4,14,13,3,8,12,6,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418726 : Forces 13 101 15 [1,4,0,13,3,8,12,6,14,10,7,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step377912 : Forces 13 101 14 [1,4,0,13,3,8,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step418724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377913 : Forces 13 101 14 [1,4,0,0,3,8,12,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step304833 : Forces 13 101 13 [1,4,0,0,3,8,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step377910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377911⟩, step377912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377914 : Forces 13 101 14 [1,4,0,0,3,8,0,6,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step377915 : Forces 13 101 14 [1,4,13,0,3,8,0,6,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step418727 : Forces 13 101 15 [1,4,0,13,3,8,0,6,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418728 : Forces 13 101 15 [1,4,14,13,3,8,0,6,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418729 : Forces 13 101 15 [1,4,0,13,3,8,14,6,12,10,7,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step377916 : Forces 13 101 14 [1,4,0,13,3,8,0,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step418727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377917 : Forces 13 101 14 [1,4,0,0,3,8,13,6,12,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step304834 : Forces 13 101 13 [1,4,0,0,3,8,0,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step377914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377915⟩, step377916⟩, True.intro⟩, True.intro⟩, step377917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212197 : Forces 13 101 12 [1,4,0,0,3,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step304830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304831⟩, step304832⟩, True.intro⟩, True.intro⟩, step304833⟩, True.intro⟩, step304834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135555 : Forces 13 101 11 [1,4,0,0,3,8,0,6,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step212197
  decide +kernel

theorem step75605 : Forces 13 101 10 [1,4,0,0,3,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step135550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135551⟩, step135552⟩, True.intro⟩, True.intro⟩, step135553⟩, True.intro⟩, step135554⟩, step135555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35569 : Forces 13 101 9 [1,4,0,0,3,8,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75605
  decide +kernel

theorem step135556 : Forces 13 101 11 [1,4,0,0,3,0,8,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step135557 : Forces 13 101 11 [1,4,10,0,3,0,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step212198 : Forces 13 101 12 [1,4,0,10,3,0,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step212199 : Forces 13 101 12 [1,4,11,10,3,0,8,6,0,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4483143188)] ?_
  decide +kernel

theorem step212200 : Forces 13 101 12 [1,4,0,10,3,11,8,6,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step304835 : Forces 13 101 13 [1,4,0,10,3,0,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304836 : Forces 13 101 13 [1,4,12,10,3,0,8,6,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step304837 : Forces 13 101 13 [1,4,0,10,3,12,8,6,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304838 : Forces 13 101 13 [1,4,0,10,3,0,8,6,11,12,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step212201 : Forces 13 101 12 [1,4,0,10,3,0,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step304835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304836⟩, True.intro⟩, True.intro⟩, step304837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304839 : Forces 13 101 13 [1,4,0,10,3,0,8,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step304840 : Forces 13 101 13 [1,4,12,10,3,0,8,6,0,11,7,2] [] Required := by
  refine priced 10003 [(714,p 0x64a4a04a4e4483143988),(715,p 0x64a4a04a4e4473143188)] ?_
  decide +kernel

theorem step304841 : Forces 13 101 13 [1,4,0,10,3,12,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step304842 : Forces 13 101 13 [1,4,0,10,3,0,8,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step212202 : Forces 13 101 12 [1,4,0,10,3,0,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step304839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304840⟩, True.intro⟩, True.intro⟩, step304841⟩, True.intro⟩, True.intro⟩, step304842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135558 : Forces 13 101 11 [1,4,0,10,3,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step212198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212199⟩, True.intro⟩, True.intro⟩, step212200⟩, True.intro⟩, True.intro⟩, step212201⟩, step212202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212203 : Forces 13 101 12 [1,4,0,0,3,10,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step212204 : Forces 13 101 12 [1,4,11,0,3,10,8,6,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a02908),(1,p 0x154c94a02908)] ?_
  decide +kernel

theorem step212205 : Forces 13 101 12 [1,4,0,11,3,10,8,6,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step304843 : Forces 13 101 13 [1,4,0,0,3,10,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step304844 : Forces 13 101 13 [1,4,12,0,3,10,8,6,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step304845 : Forces 13 101 13 [1,4,0,12,3,10,8,6,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304846 : Forces 13 101 13 [1,4,0,0,3,10,8,6,11,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step212206 : Forces 13 101 12 [1,4,0,0,3,10,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step304843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304844⟩, step304845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212207 : Forces 13 101 12 [1,4,0,0,3,10,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step135559 : Forces 13 101 11 [1,4,0,0,3,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step212203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212204⟩, step212205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212206⟩, step212207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212208 : Forces 13 101 12 [1,4,0,0,3,0,8,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step212209 : Forces 13 101 12 [1,4,11,0,3,0,8,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step212210 : Forces 13 101 12 [1,4,0,11,3,0,8,6,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step212211 : Forces 13 101 12 [1,4,0,0,3,11,8,6,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step212212 : Forces 13 101 12 [1,4,0,0,3,0,8,6,10,11,7,2] [] Required := by
  refine priced 10 [(1,p 0x992628f2c518828c2)] ?_
  decide +kernel

theorem step135560 : Forces 13 101 11 [1,4,0,0,3,0,8,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step212208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212209⟩, step212210⟩, True.intro⟩, step212211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212213 : Forces 13 101 12 [1,4,0,0,3,0,8,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step304847 : Forces 13 101 13 [1,4,11,0,3,0,8,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step304848 : Forces 13 101 13 [1,4,11,12,3,0,8,6,0,10,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step304849 : Forces 13 101 13 [1,4,11,0,3,12,8,6,0,10,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step377918 : Forces 13 101 14 [1,4,11,0,3,0,8,6,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step377919 : Forces 13 101 14 [1,4,11,13,3,0,8,6,12,10,7,2] [] Required := by
  refine collision 1 5 8 12 31 ?_
  decide +kernel

theorem step377920 : Forces 13 101 14 [1,4,11,0,3,13,8,6,12,10,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step304850 : Forces 13 101 13 [1,4,11,0,3,0,8,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step377918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377919⟩, True.intro⟩, step377920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212214 : Forces 13 101 12 [1,4,11,0,3,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step304847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304848⟩, True.intro⟩, step304849⟩, True.intro⟩, True.intro⟩, step304850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212215 : Forces 13 101 12 [1,4,0,11,3,0,8,6,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step212216 : Forces 13 101 12 [1,4,0,0,3,11,8,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step212217 : Forces 13 101 12 [1,4,0,0,3,0,8,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step135561 : Forces 13 101 11 [1,4,0,0,3,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step212213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212214⟩, step212215⟩, True.intro⟩, step212216⟩, True.intro⟩, True.intro⟩, step212217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75606 : Forces 13 101 10 [1,4,0,0,3,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step135556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135557⟩, step135558⟩, True.intro⟩, step135559⟩, True.intro⟩, True.intro⟩, step135560⟩, step135561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35570 : Forces 13 101 9 [1,4,0,0,3,0,8,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75606
  decide +kernel

theorem step135562 : Forces 13 101 11 [1,4,0,0,3,0,0,6,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step135563 : Forces 13 101 11 [1,4,10,0,3,0,0,6,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step212218 : Forces 13 101 12 [1,4,0,10,3,0,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step212219 : Forces 13 101 12 [1,4,11,10,3,0,0,6,8,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x32629229482689062863103186),(715,p 0x19314914a4134473143188)] ?_
  decide +kernel

theorem step212220 : Forces 13 101 12 [1,4,0,10,3,11,0,6,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step304851 : Forces 13 101 13 [1,4,0,10,3,0,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304852 : Forces 13 101 13 [1,4,12,10,3,0,11,6,8,0,7,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step304853 : Forces 13 101 13 [1,4,0,10,3,12,11,6,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304854 : Forces 13 101 13 [1,4,0,10,3,0,11,6,8,12,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step212221 : Forces 13 101 12 [1,4,0,10,3,0,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step304851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304852⟩, True.intro⟩, True.intro⟩, step304853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212222 : Forces 13 101 12 [1,4,0,10,3,0,0,6,8,11,7,2] [] Required := by
  refine priced 10000 [(741,p 0x154c831439882c518828c2),(370,p 0x1344831431882c518828c2)] ?_
  decide +kernel

theorem step135564 : Forces 13 101 11 [1,4,0,10,3,0,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step212218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212219⟩, True.intro⟩, True.intro⟩, step212220⟩, step212221⟩, True.intro⟩, True.intro⟩, step212222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212223 : Forces 13 101 12 [1,4,0,0,3,10,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step304855 : Forces 13 101 13 [1,4,11,0,3,10,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step304856 : Forces 13 101 13 [1,4,11,12,3,10,0,6,8,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step449931 : Forces 13 101 18 [1,4,11,0,3,10,12,6,8,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449932 : Forces 13 101 18 [1,4,11,17,3,10,12,6,8,0,7,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step449933 : Forces 13 101 18 [1,4,11,0,3,10,12,6,8,17,7,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step446758 : Forces 13 101 17 [1,4,11,0,3,10,12,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step449931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438684 : Forces 13 101 16 [1,4,11,0,3,10,12,6,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step446758
  decide +kernel

theorem step418730 : Forces 13 101 15 [1,4,11,0,3,10,12,6,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step438684
  decide +kernel

theorem step377921 : Forces 13 101 14 [1,4,11,0,3,10,12,6,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step418730
  decide +kernel

theorem step304857 : Forces 13 101 13 [1,4,11,0,3,10,12,6,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step377921
  decide +kernel

theorem step449934 : Forces 13 101 18 [1,4,11,0,3,10,0,6,8,12,7,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449935 : Forces 13 101 18 [1,4,11,17,3,10,0,6,8,12,7,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step449936 : Forces 13 101 18 [1,4,11,0,3,10,17,6,8,12,7,2] [] Required := by
  refine collision 5 7 8 11 27 ?_
  decide +kernel

theorem step446759 : Forces 13 101 17 [1,4,11,0,3,10,0,6,8,12,7,2] [] Required := by
  refine splitGap ?_ step449934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449935⟩, True.intro⟩, True.intro⟩, step449936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438685 : Forces 13 101 16 [1,4,11,0,3,10,0,6,8,12,7,2] [] Required := by
  refine advance 0 3 ?_ step446759
  decide +kernel

theorem step418731 : Forces 13 101 15 [1,4,11,0,3,10,0,6,8,12,7,2] [] Required := by
  refine advance 1 3 ?_ step438685
  decide +kernel

theorem step377922 : Forces 13 101 14 [1,4,11,0,3,10,0,6,8,12,7,2] [] Required := by
  refine advance 7 9 ?_ step418731
  decide +kernel

theorem step304858 : Forces 13 101 13 [1,4,11,0,3,10,0,6,8,12,7,2] [] Required := by
  refine advance 4 6 ?_ step377922
  decide +kernel

theorem step212224 : Forces 13 101 12 [1,4,11,0,3,10,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step304855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304856⟩, True.intro⟩, True.intro⟩, step304857⟩, True.intro⟩, True.intro⟩, step304858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212225 : Forces 13 101 12 [1,4,0,11,3,10,0,6,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step304859 : Forces 13 101 13 [1,4,0,0,3,10,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step304860 : Forces 13 101 13 [1,4,12,0,3,10,11,6,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step304861 : Forces 13 101 13 [1,4,0,12,3,10,11,6,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304862 : Forces 13 101 13 [1,4,0,0,3,10,11,6,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step212226 : Forces 13 101 12 [1,4,0,0,3,10,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step304859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304860⟩, step304861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304863 : Forces 13 101 13 [1,4,0,0,3,10,0,6,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step438686 : Forces 13 101 16 [1,4,12,0,3,10,0,6,8,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step438687 : Forces 13 101 16 [1,4,12,15,3,10,0,6,8,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step438688 : Forces 13 101 16 [1,4,12,0,3,10,15,6,8,11,7,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step418732 : Forces 13 101 15 [1,4,12,0,3,10,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step438686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438687⟩, True.intro⟩, True.intro⟩, step438688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377923 : Forces 13 101 14 [1,4,12,0,3,10,0,6,8,11,7,2] [] Required := by
  refine advance 7 9 ?_ step418732
  decide +kernel

theorem step304864 : Forces 13 101 13 [1,4,12,0,3,10,0,6,8,11,7,2] [] Required := by
  refine advance 4 6 ?_ step377923
  decide +kernel

theorem step304865 : Forces 13 101 13 [1,4,0,12,3,10,0,6,8,11,7,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step304866 : Forces 13 101 13 [1,4,0,0,3,10,12,6,8,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step212227 : Forces 13 101 12 [1,4,0,0,3,10,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step304863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304864⟩, step304865⟩, True.intro⟩, True.intro⟩, step304866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135565 : Forces 13 101 11 [1,4,0,0,3,10,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step212223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212224⟩, step212225⟩, True.intro⟩, True.intro⟩, step212226⟩, True.intro⟩, True.intro⟩, step212227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212228 : Forces 13 101 12 [1,4,0,0,3,0,10,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step212229 : Forces 13 101 12 [1,4,11,0,3,0,10,6,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step212230 : Forces 13 101 12 [1,4,0,11,3,0,10,6,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step212231 : Forces 13 101 12 [1,4,0,0,3,11,10,6,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step212232 : Forces 13 101 12 [1,4,0,0,3,0,10,6,8,11,7,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step135566 : Forces 13 101 11 [1,4,0,0,3,0,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step212228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212229⟩, step212230⟩, True.intro⟩, step212231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212233 : Forces 13 101 12 [1,4,0,0,3,0,0,6,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step212234 : Forces 13 101 12 [1,4,11,0,3,0,0,6,8,10,7,2] [] Required := by
  refine priced 10000 [(769,p 0x1344831468a41852082902),(1539,p 0x113c63142908)] ?_
  decide +kernel

theorem step212235 : Forces 13 101 12 [1,4,0,11,3,0,0,6,8,10,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step212236 : Forces 13 101 12 [1,4,0,0,3,11,0,6,8,10,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step212237 : Forces 13 101 12 [1,4,0,0,3,0,11,6,8,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step135567 : Forces 13 101 11 [1,4,0,0,3,0,0,6,8,10,7,2] [] Required := by
  refine splitGap ?_ step212233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212234⟩, step212235⟩, True.intro⟩, step212236⟩, step212237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75607 : Forces 13 101 10 [1,4,0,0,3,0,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step135562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135563⟩, step135564⟩, True.intro⟩, step135565⟩, step135566⟩, True.intro⟩, True.intro⟩, step135567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35571 : Forces 13 101 9 [1,4,0,0,3,0,0,6,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75607
  decide +kernel

theorem step135568 : Forces 13 101 11 [1,4,0,0,3,0,0,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step135569 : Forces 13 101 11 [1,4,10,0,3,0,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step212238 : Forces 13 101 12 [1,4,0,10,3,0,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step212239 : Forces 13 101 12 [1,4,11,10,3,0,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step304867 : Forces 13 101 13 [1,4,0,10,3,11,0,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step304868 : Forces 13 101 13 [1,4,12,10,3,11,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step446760 : Forces 13 101 17 [1,4,0,10,3,11,12,6,0,8,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446761 : Forces 13 101 17 [1,4,16,10,3,11,12,6,0,8,7,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step446762 : Forces 13 101 17 [1,4,0,10,3,11,12,6,16,8,7,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step438689 : Forces 13 101 16 [1,4,0,10,3,11,12,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step446760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418733 : Forces 13 101 15 [1,4,0,10,3,11,12,6,0,8,7,2] [] Required := by
  refine advance 9 11 ?_ step438689
  decide +kernel

theorem step377924 : Forces 13 101 14 [1,4,0,10,3,11,12,6,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step418733
  decide +kernel

theorem step304869 : Forces 13 101 13 [1,4,0,10,3,11,12,6,0,8,7,2] [] Required := by
  refine advance 3 5 ?_ step377924
  decide +kernel

theorem step446763 : Forces 13 101 17 [1,4,0,10,3,11,0,6,12,8,7,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step446764 : Forces 13 101 17 [1,4,16,10,3,11,0,6,12,8,7,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step446765 : Forces 13 101 17 [1,4,0,10,3,11,16,6,12,8,7,2] [] Required := by
  refine collision 5 7 8 11 27 ?_
  decide +kernel

theorem step438690 : Forces 13 101 16 [1,4,0,10,3,11,0,6,12,8,7,2] [] Required := by
  refine splitGap ?_ step446763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418734 : Forces 13 101 15 [1,4,0,10,3,11,0,6,12,8,7,2] [] Required := by
  refine advance 9 11 ?_ step438690
  decide +kernel

theorem step377925 : Forces 13 101 14 [1,4,0,10,3,11,0,6,12,8,7,2] [] Required := by
  refine advance 4 6 ?_ step418734
  decide +kernel

theorem step304870 : Forces 13 101 13 [1,4,0,10,3,11,0,6,12,8,7,2] [] Required := by
  refine advance 3 5 ?_ step377925
  decide +kernel

theorem step212240 : Forces 13 101 12 [1,4,0,10,3,11,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step304867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304869⟩, True.intro⟩, step304870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212241 : Forces 13 101 12 [1,4,0,10,3,0,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step212242 : Forces 13 101 12 [1,4,0,10,3,0,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step135570 : Forces 13 101 11 [1,4,0,10,3,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step212238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212239⟩, True.intro⟩, True.intro⟩, step212240⟩, step212241⟩, True.intro⟩, step212242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212243 : Forces 13 101 12 [1,4,0,0,3,10,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step212244 : Forces 13 101 12 [1,4,11,0,3,10,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step304871 : Forces 13 101 13 [1,4,0,11,3,10,0,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step304872 : Forces 13 101 13 [1,4,12,11,3,10,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step446766 : Forces 13 101 17 [1,4,0,11,3,10,12,6,0,8,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446767 : Forces 13 101 17 [1,4,16,11,3,10,12,6,0,8,7,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step446768 : Forces 13 101 17 [1,4,0,11,3,10,12,6,16,8,7,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step438691 : Forces 13 101 16 [1,4,0,11,3,10,12,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step446766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418735 : Forces 13 101 15 [1,4,0,11,3,10,12,6,0,8,7,2] [] Required := by
  refine advance 9 11 ?_ step438691
  decide +kernel

theorem step377926 : Forces 13 101 14 [1,4,0,11,3,10,12,6,0,8,7,2] [] Required := by
  refine advance 3 5 ?_ step418735
  decide +kernel

theorem step304873 : Forces 13 101 13 [1,4,0,11,3,10,12,6,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step377926
  decide +kernel

theorem step446769 : Forces 13 101 17 [1,4,0,11,3,10,0,6,12,8,7,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step446770 : Forces 13 101 17 [1,4,16,11,3,10,0,6,12,8,7,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step446771 : Forces 13 101 17 [1,4,0,11,3,10,16,6,12,8,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step438692 : Forces 13 101 16 [1,4,0,11,3,10,0,6,12,8,7,2] [] Required := by
  refine splitGap ?_ step446769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418736 : Forces 13 101 15 [1,4,0,11,3,10,0,6,12,8,7,2] [] Required := by
  refine advance 9 11 ?_ step438692
  decide +kernel

theorem step377927 : Forces 13 101 14 [1,4,0,11,3,10,0,6,12,8,7,2] [] Required := by
  refine advance 3 5 ?_ step418736
  decide +kernel

theorem step304874 : Forces 13 101 13 [1,4,0,11,3,10,0,6,12,8,7,2] [] Required := by
  refine advance 4 6 ?_ step377927
  decide +kernel

theorem step212245 : Forces 13 101 12 [1,4,0,11,3,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step304871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304873⟩, True.intro⟩, step304874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212246 : Forces 13 101 12 [1,4,0,0,3,10,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step212247 : Forces 13 101 12 [1,4,0,0,3,10,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step135571 : Forces 13 101 11 [1,4,0,0,3,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step212243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212244⟩, step212245⟩, True.intro⟩, True.intro⟩, step212246⟩, True.intro⟩, step212247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212248 : Forces 13 101 12 [1,4,0,0,3,0,10,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step212249 : Forces 13 101 12 [1,4,11,0,3,0,10,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step304875 : Forces 13 101 13 [1,4,0,11,3,0,10,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step304876 : Forces 13 101 13 [1,4,12,11,3,0,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step304877 : Forces 13 101 13 [1,4,0,11,3,12,10,6,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step304878 : Forces 13 101 13 [1,4,0,11,3,0,10,6,12,8,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step212250 : Forces 13 101 12 [1,4,0,11,3,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step304875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304876⟩, True.intro⟩, True.intro⟩, step304877⟩, True.intro⟩, True.intro⟩, step304878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304879 : Forces 13 101 13 [1,4,0,0,3,11,10,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step304880 : Forces 13 101 13 [1,4,12,0,3,11,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step304881 : Forces 13 101 13 [1,4,0,12,3,11,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step304882 : Forces 13 101 13 [1,4,0,0,3,11,10,6,12,8,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step212251 : Forces 13 101 12 [1,4,0,0,3,11,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step304879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304880⟩, step304881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212252 : Forces 13 101 12 [1,4,0,0,3,0,10,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step135572 : Forces 13 101 11 [1,4,0,0,3,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step212248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212249⟩, step212250⟩, True.intro⟩, step212251⟩, True.intro⟩, True.intro⟩, step212252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212253 : Forces 13 101 12 [1,4,0,0,3,0,0,6,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step212254 : Forces 13 101 12 [1,4,11,0,3,0,0,6,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step212255 : Forces 13 101 12 [1,4,0,11,3,0,0,6,10,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x1544831431882c518828c2),(1,p 0x79a318a)] ?_
  decide +kernel

theorem step304883 : Forces 13 101 13 [1,4,0,0,3,11,0,6,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step304884 : Forces 13 101 13 [1,4,12,0,3,11,0,6,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step304885 : Forces 13 101 13 [1,4,0,12,3,11,0,6,10,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step304886 : Forces 13 101 13 [1,4,0,0,3,11,12,6,10,8,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step212256 : Forces 13 101 12 [1,4,0,0,3,11,0,6,10,8,7,2] [] Required := by
  refine splitGap ?_ step304883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304884⟩, step304885⟩, True.intro⟩, True.intro⟩, step304886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212257 : Forces 13 101 12 [1,4,0,0,3,0,11,6,10,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step135573 : Forces 13 101 11 [1,4,0,0,3,0,0,6,10,8,7,2] [] Required := by
  refine splitGap ?_ step212253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212254⟩, step212255⟩, True.intro⟩, step212256⟩, step212257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75608 : Forces 13 101 10 [1,4,0,0,3,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step135568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135569⟩, step135570⟩, True.intro⟩, step135571⟩, step135572⟩, True.intro⟩, step135573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35572 : Forces 13 101 9 [1,4,0,0,3,0,0,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step75608
  decide +kernel

theorem step15864 : Forces 13 101 8 [1,4,0,0,3,0,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
