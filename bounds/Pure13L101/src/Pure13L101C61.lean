import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22837 : Forces 13 101 9 [1,2,0,0,6,0,0,0,0,7,4,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step22838 : Forces 13 101 9 [1,2,8,0,6,0,0,0,0,7,4,5] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step22839 : Forces 13 101 9 [1,2,0,8,6,0,0,0,0,7,4,5] [] Required := by
  refine priced 9 [(1,p 0x195d344731439882c518828c2),(1,p 0x2689e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step101642 : Forces 13 101 11 [1,2,0,0,6,8,0,0,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step101643 : Forces 13 101 11 [1,2,10,0,6,8,0,0,0,7,4,5] [] Required := by
  refine priced 10000 [(10000,p 0x9a239ce)] ?_
  decide +kernel

theorem step101644 : Forces 13 101 11 [1,2,0,10,6,8,0,0,0,7,4,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step101645 : Forces 13 101 11 [1,2,0,0,6,8,10,0,0,7,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x2e990838d1c318818c2),(1666,p 0x2a890838b1c318818c2),(1667,p 0x84202108)] ?_
  decide +kernel

theorem step254205 : Forces 13 101 13 [1,2,0,0,6,8,0,10,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step254206 : Forces 13 101 13 [1,2,12,0,6,8,0,10,0,7,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step349669 : Forces 13 101 14 [1,2,0,12,6,8,0,10,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349670 : Forces 13 101 14 [1,2,13,12,6,8,0,10,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432311 : Forces 13 101 16 [1,2,0,12,6,8,13,10,0,7,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432312 : Forces 13 101 16 [1,2,15,12,6,8,13,10,0,7,4,5] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step432313 : Forces 13 101 16 [1,2,0,12,6,8,13,10,15,7,4,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step404226 : Forces 13 101 15 [1,2,0,12,6,8,13,10,0,7,4,5] [] Required := by
  refine splitGap ?_ step432311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349671 : Forces 13 101 14 [1,2,0,12,6,8,13,10,0,7,4,5] [] Required := by
  refine advance 4 6 ?_ step404226
  decide +kernel

theorem step349672 : Forces 13 101 14 [1,2,0,12,6,8,0,10,13,7,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x39ce1c318818c2),(6667,p 0x39ce)] ?_
  decide +kernel

theorem step254207 : Forces 13 101 13 [1,2,0,12,6,8,0,10,0,7,4,5] [] Required := by
  refine splitGap ?_ step349669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349671⟩, True.intro⟩, step349672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254208 : Forces 13 101 13 [1,2,0,0,6,8,12,10,0,7,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step254209 : Forces 13 101 13 [1,2,0,0,6,8,0,10,12,7,4,5] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step167071 : Forces 13 101 12 [1,2,0,0,6,8,0,10,0,7,4,5] [] Required := by
  refine splitGap ?_ step254205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254206⟩, step254207⟩, True.intro⟩, True.intro⟩, step254208⟩, True.intro⟩, step254209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101646 : Forces 13 101 11 [1,2,0,0,6,8,0,10,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step167071
  decide +kernel

theorem step101647 : Forces 13 101 11 [1,2,0,0,6,8,0,0,10,7,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x2688e730d1c318818c2),(1666,p 0x2678e730b1c318818c2),(1667,p 0x44739c2108)] ?_
  decide +kernel

theorem step51272 : Forces 13 101 10 [1,2,0,0,6,8,0,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step101642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101643⟩, step101644⟩, True.intro⟩, True.intro⟩, step101645⟩, step101646⟩, step101647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22840 : Forces 13 101 9 [1,2,0,0,6,8,0,0,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51272
  decide +kernel

theorem step101648 : Forces 13 101 11 [1,2,0,0,6,0,8,0,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step101649 : Forces 13 101 11 [1,2,10,0,6,0,8,0,0,7,4,5] [] Required := by
  refine priced 2 [(1,p 0x99084063142108),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step101650 : Forces 13 101 11 [1,2,0,10,6,0,8,0,0,7,4,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step101651 : Forces 13 101 11 [1,2,0,0,6,10,8,0,0,7,4,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step254210 : Forces 13 101 13 [1,2,0,0,6,0,8,10,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step254211 : Forces 13 101 13 [1,2,12,0,6,0,8,10,0,7,4,5] [] Required := by
  refine priced 4 [(1,p 0x2a4a503c63142908),(1,p 0x1294863182908)] ?_
  decide +kernel

theorem step254212 : Forces 13 101 13 [1,2,0,12,6,0,8,10,0,7,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254213 : Forces 13 101 13 [1,2,0,0,6,12,8,10,0,7,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254214 : Forces 13 101 13 [1,2,0,0,6,0,8,10,12,7,4,5] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step167072 : Forces 13 101 12 [1,2,0,0,6,0,8,10,0,7,4,5] [] Required := by
  refine splitGap ?_ step254210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254211⟩, step254212⟩, True.intro⟩, step254213⟩, True.intro⟩, True.intro⟩, step254214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101652 : Forces 13 101 11 [1,2,0,0,6,0,8,10,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step167072
  decide +kernel

theorem step101653 : Forces 13 101 11 [1,2,0,0,6,0,8,0,10,7,4,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51273 : Forces 13 101 10 [1,2,0,0,6,0,8,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step101648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101649⟩, step101650⟩, True.intro⟩, step101651⟩, True.intro⟩, step101652⟩, step101653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22841 : Forces 13 101 9 [1,2,0,0,6,0,8,0,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51273
  decide +kernel

theorem step101654 : Forces 13 101 11 [1,2,0,0,6,0,0,8,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step101655 : Forces 13 101 11 [1,2,10,0,6,0,0,8,0,7,4,5] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step101656 : Forces 13 101 11 [1,2,0,10,6,0,0,8,0,7,4,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step101657 : Forces 13 101 11 [1,2,0,0,6,10,0,8,0,7,4,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step254215 : Forces 13 101 13 [1,2,0,0,6,0,10,8,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step254216 : Forces 13 101 13 [1,2,12,0,6,0,10,8,0,7,4,5] [] Required := by
  refine priced 10003 [(667,p 0x64c4a0524e44831468a41852082902),(1333,p 0x264a503c63142908),(667,p 0x4a523463142908)] ?_
  decide +kernel

theorem step254217 : Forces 13 101 13 [1,2,0,12,6,0,10,8,0,7,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254218 : Forces 13 101 13 [1,2,0,0,6,12,10,8,0,7,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254219 : Forces 13 101 13 [1,2,0,0,6,0,10,8,12,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step167073 : Forces 13 101 12 [1,2,0,0,6,0,10,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step254215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254216⟩, step254217⟩, True.intro⟩, step254218⟩, True.intro⟩, True.intro⟩, step254219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101658 : Forces 13 101 11 [1,2,0,0,6,0,10,8,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step167073
  decide +kernel

theorem step101659 : Forces 13 101 11 [1,2,0,0,6,0,0,8,10,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step51274 : Forces 13 101 10 [1,2,0,0,6,0,0,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step101654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101655⟩, step101656⟩, True.intro⟩, step101657⟩, step101658⟩, True.intro⟩, step101659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22842 : Forces 13 101 9 [1,2,0,0,6,0,0,8,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51274
  decide +kernel

theorem step22843 : Forces 13 101 9 [1,2,0,0,6,0,0,0,8,7,4,5] [] Required := by
  refine priced 9998 [(533,p 0xcaa990628f2c518828c2),(400,p 0xaa678e628d2c418820c2),(267,p 0x9a278e628d1c318818c2),(267,p 0x9a278e628b1c318818c2),(266,p 0x99e78c628b1c318818c2)] ?_
  decide +kernel

theorem step10636 : Forces 13 101 8 [1,2,0,0,6,0,0,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step22837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22838⟩, step22839⟩, True.intro⟩, step22840⟩, step22841⟩, step22842⟩, step22843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10637 : Forces 13 101 8 [1,2,0,0,0,6,0,0,0,0,4,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10638 : Forces 13 101 8 [1,2,7,0,0,6,0,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

end Pure13L101
