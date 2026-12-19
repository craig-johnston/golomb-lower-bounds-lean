import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step144469 : Forces 13 101 11 [1,4,0,0,0,7,0,9,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step222809 : Forces 13 101 12 [1,4,10,0,0,7,0,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step385912 : Forces 13 101 14 [1,4,10,11,0,7,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step447924 : Forces 13 101 17 [1,4,10,11,13,7,0,9,3,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447925 : Forces 13 101 17 [1,4,10,11,13,7,16,9,3,0,6,2] [] Required := by
  refine collision 1 4 6 8 25 ?_
  decide +kernel

theorem step447926 : Forces 13 101 17 [1,4,10,11,13,7,0,9,3,16,6,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step440631 : Forces 13 101 16 [1,4,10,11,13,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step447924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447925⟩, True.intro⟩, True.intro⟩, step447926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423173 : Forces 13 101 15 [1,4,10,11,13,7,0,9,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step440631
  decide +kernel

theorem step385913 : Forces 13 101 14 [1,4,10,11,13,7,0,9,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step423173
  decide +kernel

theorem step385914 : Forces 13 101 14 [1,4,10,11,0,7,13,9,3,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step385915 : Forces 13 101 14 [1,4,10,11,0,7,0,9,3,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step316298 : Forces 13 101 13 [1,4,10,11,0,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385913⟩, True.intro⟩, step385914⟩, True.intro⟩, True.intro⟩, step385915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222810 : Forces 13 101 12 [1,4,10,11,0,7,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316298
  decide +kernel

theorem step385916 : Forces 13 101 14 [1,4,10,0,11,7,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step447927 : Forces 13 101 17 [1,4,10,13,11,7,0,9,3,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447928 : Forces 13 101 17 [1,4,10,13,11,7,16,9,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step447929 : Forces 13 101 17 [1,4,10,13,11,7,0,9,3,16,6,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step440632 : Forces 13 101 16 [1,4,10,13,11,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step447927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447928⟩, True.intro⟩, True.intro⟩, step447929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423174 : Forces 13 101 15 [1,4,10,13,11,7,0,9,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step440632
  decide +kernel

theorem step385917 : Forces 13 101 14 [1,4,10,13,11,7,0,9,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step423174
  decide +kernel

theorem step447930 : Forces 13 101 17 [1,4,10,0,11,7,13,9,3,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447931 : Forces 13 101 17 [1,4,10,16,11,7,13,9,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step447932 : Forces 13 101 17 [1,4,10,0,11,7,13,9,3,16,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step440633 : Forces 13 101 16 [1,4,10,0,11,7,13,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step447930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423175 : Forces 13 101 15 [1,4,10,0,11,7,13,9,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step440633
  decide +kernel

theorem step385918 : Forces 13 101 14 [1,4,10,0,11,7,13,9,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step423175
  decide +kernel

theorem step385919 : Forces 13 101 14 [1,4,10,0,11,7,0,9,3,13,6,2] [] Required := by
  refine priced 4 [(1,p 0x111ce6122106),(1,p 0x1ce7122106)] ?_
  decide +kernel

theorem step316299 : Forces 13 101 13 [1,4,10,0,11,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385917⟩, True.intro⟩, True.intro⟩, step385918⟩, True.intro⟩, True.intro⟩, step385919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222811 : Forces 13 101 12 [1,4,10,0,11,7,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316299
  decide +kernel

theorem step385920 : Forces 13 101 14 [1,4,10,0,0,7,11,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step385921 : Forces 13 101 14 [1,4,10,13,0,7,11,9,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step385922 : Forces 13 101 14 [1,4,10,0,13,7,11,9,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step385923 : Forces 13 101 14 [1,4,10,0,0,7,11,9,3,13,6,2] [] Required := by
  refine priced 18 [(1,p 0x2278a41852082902),(1,p 0x1e68841842082102),(1,p 0x1a2908)] ?_
  decide +kernel

theorem step316300 : Forces 13 101 13 [1,4,10,0,0,7,11,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385921⟩, step385922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222812 : Forces 13 101 12 [1,4,10,0,0,7,11,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316300
  decide +kernel

theorem step222813 : Forces 13 101 12 [1,4,10,0,0,7,0,9,3,11,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144470 : Forces 13 101 11 [1,4,10,0,0,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222810⟩, step222811⟩, True.intro⟩, step222812⟩, True.intro⟩, True.intro⟩, step222813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222814 : Forces 13 101 12 [1,4,0,10,0,7,0,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385924 : Forces 13 101 14 [1,4,11,10,0,7,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step423176 : Forces 13 101 15 [1,4,11,10,13,7,0,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423177 : Forces 13 101 15 [1,4,11,10,13,7,14,9,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step423178 : Forces 13 101 15 [1,4,11,10,13,7,0,9,3,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step385925 : Forces 13 101 14 [1,4,11,10,13,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423177⟩, True.intro⟩, True.intro⟩, step423178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385926 : Forces 13 101 14 [1,4,11,10,0,7,13,9,3,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step385927 : Forces 13 101 14 [1,4,11,10,0,7,0,9,3,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step316301 : Forces 13 101 13 [1,4,11,10,0,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385925⟩, True.intro⟩, step385926⟩, True.intro⟩, True.intro⟩, step385927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222815 : Forces 13 101 12 [1,4,11,10,0,7,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316301
  decide +kernel

theorem step385928 : Forces 13 101 14 [1,4,0,10,11,7,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385929 : Forces 13 101 14 [1,4,13,10,11,7,0,9,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step423179 : Forces 13 101 15 [1,4,0,10,11,7,13,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423180 : Forces 13 101 15 [1,4,14,10,11,7,13,9,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step423181 : Forces 13 101 15 [1,4,0,10,11,7,13,9,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385930 : Forces 13 101 14 [1,4,0,10,11,7,13,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385931 : Forces 13 101 14 [1,4,0,10,11,7,0,9,3,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step316302 : Forces 13 101 13 [1,4,0,10,11,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385930⟩, True.intro⟩, True.intro⟩, step385931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222816 : Forces 13 101 12 [1,4,0,10,11,7,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316302
  decide +kernel

theorem step385932 : Forces 13 101 14 [1,4,0,10,0,7,11,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385933 : Forces 13 101 14 [1,4,13,10,0,7,11,9,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step385934 : Forces 13 101 14 [1,4,0,10,13,7,11,9,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step385935 : Forces 13 101 14 [1,4,0,10,0,7,11,9,3,13,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step316303 : Forces 13 101 13 [1,4,0,10,0,7,11,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385933⟩, True.intro⟩, step385934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222817 : Forces 13 101 12 [1,4,0,10,0,7,11,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316303
  decide +kernel

theorem step222818 : Forces 13 101 12 [1,4,0,10,0,7,0,9,3,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step144471 : Forces 13 101 11 [1,4,0,10,0,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222815⟩, True.intro⟩, step222816⟩, True.intro⟩, step222817⟩, True.intro⟩, True.intro⟩, step222818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222819 : Forces 13 101 12 [1,4,0,0,10,7,0,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step385936 : Forces 13 101 14 [1,4,11,0,10,7,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step423182 : Forces 13 101 15 [1,4,11,13,10,7,0,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423183 : Forces 13 101 15 [1,4,11,13,10,7,14,9,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step423184 : Forces 13 101 15 [1,4,11,13,10,7,0,9,3,14,6,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step385937 : Forces 13 101 14 [1,4,11,13,10,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423183⟩, True.intro⟩, True.intro⟩, step423184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423185 : Forces 13 101 15 [1,4,11,0,10,7,13,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423186 : Forces 13 101 15 [1,4,11,14,10,7,13,9,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step423187 : Forces 13 101 15 [1,4,11,0,10,7,13,9,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385938 : Forces 13 101 14 [1,4,11,0,10,7,13,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385939 : Forces 13 101 14 [1,4,11,0,10,7,0,9,3,13,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step316304 : Forces 13 101 13 [1,4,11,0,10,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385937⟩, True.intro⟩, True.intro⟩, step385938⟩, True.intro⟩, True.intro⟩, step385939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222820 : Forces 13 101 12 [1,4,11,0,10,7,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316304
  decide +kernel

theorem step385940 : Forces 13 101 14 [1,4,0,11,10,7,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385941 : Forces 13 101 14 [1,4,13,11,10,7,0,9,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step423188 : Forces 13 101 15 [1,4,0,11,10,7,13,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423189 : Forces 13 101 15 [1,4,14,11,10,7,13,9,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step423190 : Forces 13 101 15 [1,4,0,11,10,7,13,9,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385942 : Forces 13 101 14 [1,4,0,11,10,7,13,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385943 : Forces 13 101 14 [1,4,0,11,10,7,0,9,3,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step316305 : Forces 13 101 13 [1,4,0,11,10,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385942⟩, True.intro⟩, True.intro⟩, step385943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222821 : Forces 13 101 12 [1,4,0,11,10,7,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316305
  decide +kernel

theorem step385944 : Forces 13 101 14 [1,4,0,0,10,7,11,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step385945 : Forces 13 101 14 [1,4,13,0,10,7,11,9,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step385946 : Forces 13 101 14 [1,4,0,13,10,7,11,9,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step385947 : Forces 13 101 14 [1,4,0,0,10,7,11,9,3,13,6,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step316306 : Forces 13 101 13 [1,4,0,0,10,7,11,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385945⟩, step385946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222822 : Forces 13 101 12 [1,4,0,0,10,7,11,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316306
  decide +kernel

theorem step222823 : Forces 13 101 12 [1,4,0,0,10,7,0,9,3,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step144472 : Forces 13 101 11 [1,4,0,0,10,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222820⟩, step222821⟩, True.intro⟩, True.intro⟩, step222822⟩, True.intro⟩, True.intro⟩, step222823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222824 : Forces 13 101 12 [1,4,0,0,0,7,10,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step385948 : Forces 13 101 14 [1,4,11,0,0,7,10,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step385949 : Forces 13 101 14 [1,4,11,13,0,7,10,9,3,0,6,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step423191 : Forces 13 101 15 [1,4,11,0,13,7,10,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423192 : Forces 13 101 15 [1,4,11,14,13,7,10,9,3,0,6,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step423193 : Forces 13 101 15 [1,4,11,0,13,7,10,9,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385950 : Forces 13 101 14 [1,4,11,0,13,7,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385951 : Forces 13 101 14 [1,4,11,0,0,7,10,9,3,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step316307 : Forces 13 101 13 [1,4,11,0,0,7,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385949⟩, step385950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222825 : Forces 13 101 12 [1,4,11,0,0,7,10,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316307
  decide +kernel

theorem step385952 : Forces 13 101 14 [1,4,0,11,0,7,10,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385953 : Forces 13 101 14 [1,4,13,11,0,7,10,9,3,0,6,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step423194 : Forces 13 101 15 [1,4,0,11,13,7,10,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423195 : Forces 13 101 15 [1,4,14,11,13,7,10,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step423196 : Forces 13 101 15 [1,4,0,11,13,7,10,9,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385954 : Forces 13 101 14 [1,4,0,11,13,7,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385955 : Forces 13 101 14 [1,4,0,11,0,7,10,9,3,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step316308 : Forces 13 101 13 [1,4,0,11,0,7,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385953⟩, True.intro⟩, step385954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222826 : Forces 13 101 12 [1,4,0,11,0,7,10,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316308
  decide +kernel

theorem step385956 : Forces 13 101 14 [1,4,0,0,11,7,10,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step385957 : Forces 13 101 14 [1,4,13,0,11,7,10,9,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step423197 : Forces 13 101 15 [1,4,0,13,11,7,10,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423198 : Forces 13 101 15 [1,4,14,13,11,7,10,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step423199 : Forces 13 101 15 [1,4,0,13,11,7,10,9,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385958 : Forces 13 101 14 [1,4,0,13,11,7,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385959 : Forces 13 101 14 [1,4,0,0,11,7,10,9,3,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step316309 : Forces 13 101 13 [1,4,0,0,11,7,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385957⟩, step385958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222827 : Forces 13 101 12 [1,4,0,0,11,7,10,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316309
  decide +kernel

theorem step222828 : Forces 13 101 12 [1,4,0,0,0,7,10,9,3,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step144473 : Forces 13 101 11 [1,4,0,0,0,7,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222825⟩, step222826⟩, step222827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144474 : Forces 13 101 11 [1,4,0,0,0,7,0,9,3,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step83501 : Forces 13 101 10 [1,4,0,0,0,7,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step144469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144470⟩, step144471⟩, step144472⟩, True.intro⟩, step144473⟩, True.intro⟩, True.intro⟩, step144474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83502 : Forces 13 101 10 [1,4,0,0,0,7,0,0,3,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
