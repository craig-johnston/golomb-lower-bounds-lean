import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step110718 : Forces 13 101 11 [1,5,0,9,0,2,0,8,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177831 : Forces 13 101 12 [1,5,10,9,0,2,0,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step177832 : Forces 13 101 12 [1,5,10,9,11,2,0,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step177833 : Forces 13 101 12 [1,5,10,9,0,2,11,8,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step177834 : Forces 13 101 12 [1,5,10,9,0,2,0,8,11,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step177835 : Forces 13 101 12 [1,5,10,9,0,2,0,8,0,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step110719 : Forces 13 101 11 [1,5,10,9,0,2,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step177831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177832⟩, True.intro⟩, step177833⟩, True.intro⟩, step177834⟩, step177835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177836 : Forces 13 101 12 [1,5,0,9,10,2,0,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step177837 : Forces 13 101 12 [1,5,11,9,10,2,0,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step177838 : Forces 13 101 12 [1,5,0,9,10,2,11,8,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step177839 : Forces 13 101 12 [1,5,0,9,10,2,0,8,11,0,4,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step355572 : Forces 13 101 14 [1,5,0,9,10,2,0,8,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step355573 : Forces 13 101 14 [1,5,13,9,10,2,0,8,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355574 : Forces 13 101 14 [1,5,0,9,10,2,13,8,0,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step355575 : Forces 13 101 14 [1,5,0,9,10,2,0,8,13,11,4,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step265798 : Forces 13 101 13 [1,5,0,9,10,2,0,8,0,11,4,3] [] Required := by
  refine splitGap ?_ step355572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355574⟩, True.intro⟩, step355575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177840 : Forces 13 101 12 [1,5,0,9,10,2,0,8,0,11,4,3] [] Required := by
  refine advance 4 6 ?_ step265798
  decide +kernel

theorem step110720 : Forces 13 101 11 [1,5,0,9,10,2,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step177836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177838⟩, True.intro⟩, step177839⟩, step177840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177841 : Forces 13 101 12 [1,5,0,9,0,2,10,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step177842 : Forces 13 101 12 [1,5,11,9,0,2,10,8,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step177843 : Forces 13 101 12 [1,5,0,9,11,2,10,8,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step355576 : Forces 13 101 14 [1,5,0,9,0,2,10,8,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355577 : Forces 13 101 14 [1,5,13,9,0,2,10,8,11,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step407163 : Forces 13 101 15 [1,5,0,9,13,2,10,8,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407164 : Forces 13 101 15 [1,5,14,9,13,2,10,8,11,0,4,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step407165 : Forces 13 101 15 [1,5,0,9,13,2,10,8,11,14,4,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step355578 : Forces 13 101 14 [1,5,0,9,13,2,10,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step407163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355579 : Forces 13 101 14 [1,5,0,9,0,2,10,8,11,13,4,3] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step265799 : Forces 13 101 13 [1,5,0,9,0,2,10,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step355576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355577⟩, True.intro⟩, step355578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177844 : Forces 13 101 12 [1,5,0,9,0,2,10,8,11,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265799
  decide +kernel

theorem step177845 : Forces 13 101 12 [1,5,0,9,0,2,10,8,0,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step110721 : Forces 13 101 11 [1,5,0,9,0,2,10,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step177841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177842⟩, True.intro⟩, step177843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177844⟩, step177845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177846 : Forces 13 101 12 [1,5,0,9,0,2,0,8,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265800 : Forces 13 101 13 [1,5,11,9,0,2,0,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265801 : Forces 13 101 13 [1,5,11,9,12,2,0,8,10,0,4,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730939439c8),(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step265802 : Forces 13 101 13 [1,5,11,9,0,2,12,8,10,0,4,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step265803 : Forces 13 101 13 [1,5,11,9,0,2,0,8,10,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step177847 : Forces 13 101 12 [1,5,11,9,0,2,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step265800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265801⟩, True.intro⟩, step265802⟩, True.intro⟩, True.intro⟩, step265803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265804 : Forces 13 101 13 [1,5,0,9,11,2,0,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step265805 : Forces 13 101 13 [1,5,12,9,11,2,0,8,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step265806 : Forces 13 101 13 [1,5,0,9,11,2,12,8,10,0,4,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step265807 : Forces 13 101 13 [1,5,0,9,11,2,0,8,10,12,4,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step177848 : Forces 13 101 12 [1,5,0,9,11,2,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step265804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265806⟩, True.intro⟩, True.intro⟩, step265807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265808 : Forces 13 101 13 [1,5,0,9,0,2,11,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step265809 : Forces 13 101 13 [1,5,12,9,0,2,11,8,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step265810 : Forces 13 101 13 [1,5,0,9,12,2,11,8,10,0,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step265811 : Forces 13 101 13 [1,5,0,9,0,2,11,8,10,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step177849 : Forces 13 101 12 [1,5,0,9,0,2,11,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step265808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265809⟩, True.intro⟩, step265810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177850 : Forces 13 101 12 [1,5,0,9,0,2,0,8,10,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step110722 : Forces 13 101 11 [1,5,0,9,0,2,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step177846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177847⟩, True.intro⟩, step177848⟩, True.intro⟩, step177849⟩, True.intro⟩, True.intro⟩, step177850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177851 : Forces 13 101 12 [1,5,0,9,0,2,0,8,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177852 : Forces 13 101 12 [1,5,11,9,0,2,0,8,0,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step265812 : Forces 13 101 13 [1,5,0,9,11,2,0,8,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step265813 : Forces 13 101 13 [1,5,12,9,11,2,0,8,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265814 : Forces 13 101 13 [1,5,0,9,11,2,12,8,0,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step265815 : Forces 13 101 13 [1,5,0,9,11,2,0,8,12,10,4,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step177853 : Forces 13 101 12 [1,5,0,9,11,2,0,8,0,10,4,3] [] Required := by
  refine splitGap ?_ step265812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265814⟩, True.intro⟩, step265815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265816 : Forces 13 101 13 [1,5,0,9,0,2,11,8,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step265817 : Forces 13 101 13 [1,5,12,9,0,2,11,8,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265818 : Forces 13 101 13 [1,5,0,9,12,2,11,8,0,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265819 : Forces 13 101 13 [1,5,0,9,0,2,11,8,12,10,4,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step177854 : Forces 13 101 12 [1,5,0,9,0,2,11,8,0,10,4,3] [] Required := by
  refine splitGap ?_ step265816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265817⟩, True.intro⟩, step265818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265820 : Forces 13 101 13 [1,5,0,9,0,2,0,8,11,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265821 : Forces 13 101 13 [1,5,12,9,0,2,0,8,11,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265822 : Forces 13 101 13 [1,5,0,9,12,2,0,8,11,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265823 : Forces 13 101 13 [1,5,0,9,0,2,12,8,11,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step177855 : Forces 13 101 12 [1,5,0,9,0,2,0,8,11,10,4,3] [] Required := by
  refine splitGap ?_ step265820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265821⟩, True.intro⟩, step265822⟩, True.intro⟩, step265823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110723 : Forces 13 101 11 [1,5,0,9,0,2,0,8,0,10,4,3] [] Required := by
  refine splitGap ?_ step177851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177852⟩, True.intro⟩, step177853⟩, True.intro⟩, step177854⟩, True.intro⟩, step177855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58388 : Forces 13 101 10 [1,5,0,9,0,2,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step110718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110719⟩, True.intro⟩, step110720⟩, True.intro⟩, step110721⟩, True.intro⟩, step110722⟩, step110723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110724 : Forces 13 101 11 [1,5,0,0,9,2,0,8,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step265824 : Forces 13 101 13 [1,5,10,0,9,2,0,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step265825 : Forces 13 101 13 [1,5,10,12,9,2,0,8,0,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step265826 : Forces 13 101 13 [1,5,10,0,9,2,12,8,0,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step355580 : Forces 13 101 14 [1,5,10,0,9,2,0,8,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355581 : Forces 13 101 14 [1,5,10,13,9,2,0,8,12,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step355582 : Forces 13 101 14 [1,5,10,0,9,2,13,8,12,0,4,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step355583 : Forces 13 101 14 [1,5,10,0,9,2,0,8,12,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265827 : Forces 13 101 13 [1,5,10,0,9,2,0,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step355580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355581⟩, True.intro⟩, True.intro⟩, step355582⟩, True.intro⟩, True.intro⟩, step355583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265828 : Forces 13 101 13 [1,5,10,0,9,2,0,8,0,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177856 : Forces 13 101 12 [1,5,10,0,9,2,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step265824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265825⟩, True.intro⟩, True.intro⟩, step265826⟩, True.intro⟩, step265827⟩, step265828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110725 : Forces 13 101 11 [1,5,10,0,9,2,0,8,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step177856
  decide +kernel

theorem step265829 : Forces 13 101 13 [1,5,0,10,9,2,0,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step265830 : Forces 13 101 13 [1,5,12,10,9,2,0,8,0,0,4,3] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step355584 : Forces 13 101 14 [1,5,0,10,9,2,12,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step355585 : Forces 13 101 14 [1,5,13,10,9,2,12,8,0,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step355586 : Forces 13 101 14 [1,5,0,10,9,2,12,8,13,0,4,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step355587 : Forces 13 101 14 [1,5,0,10,9,2,12,8,0,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step265831 : Forces 13 101 13 [1,5,0,10,9,2,12,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step355584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355586⟩, step355587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355588 : Forces 13 101 14 [1,5,0,10,9,2,0,8,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step355589 : Forces 13 101 14 [1,5,13,10,9,2,0,8,12,0,4,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step355590 : Forces 13 101 14 [1,5,0,10,9,2,13,8,12,0,4,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step355591 : Forces 13 101 14 [1,5,0,10,9,2,0,8,12,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265832 : Forces 13 101 13 [1,5,0,10,9,2,0,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step355588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355590⟩, True.intro⟩, True.intro⟩, step355591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265833 : Forces 13 101 13 [1,5,0,10,9,2,0,8,0,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step177857 : Forces 13 101 12 [1,5,0,10,9,2,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step265829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265831⟩, True.intro⟩, step265832⟩, step265833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110726 : Forces 13 101 11 [1,5,0,10,9,2,0,8,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step177857
  decide +kernel

theorem step110727 : Forces 13 101 11 [1,5,0,0,9,2,10,8,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x32992940d1c318818c2)] ?_
  decide +kernel

theorem step265834 : Forces 13 101 13 [1,5,0,0,9,2,0,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step265835 : Forces 13 101 13 [1,5,12,0,9,2,0,8,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step355592 : Forces 13 101 14 [1,5,0,12,9,2,0,8,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step355593 : Forces 13 101 14 [1,5,13,12,9,2,0,8,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step355594 : Forces 13 101 14 [1,5,0,12,9,2,13,8,10,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step355595 : Forces 13 101 14 [1,5,0,12,9,2,0,8,10,13,4,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step265836 : Forces 13 101 13 [1,5,0,12,9,2,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step355592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355594⟩, True.intro⟩, True.intro⟩, step355595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355596 : Forces 13 101 14 [1,5,0,0,9,2,12,8,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step355597 : Forces 13 101 14 [1,5,13,0,9,2,12,8,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step355598 : Forces 13 101 14 [1,5,0,13,9,2,12,8,10,0,4,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step355599 : Forces 13 101 14 [1,5,0,0,9,2,12,8,10,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step265837 : Forces 13 101 13 [1,5,0,0,9,2,12,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step355596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355597⟩, step355598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355600 : Forces 13 101 14 [1,5,0,0,9,2,0,8,10,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step355601 : Forces 13 101 14 [1,5,13,0,9,2,0,8,10,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step355602 : Forces 13 101 14 [1,5,0,13,9,2,0,8,10,12,4,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step355603 : Forces 13 101 14 [1,5,0,0,9,2,13,8,10,12,4,3] [] Required := by
  refine priced 4 [(1,p 0xd24318818c2)] ?_
  decide +kernel

theorem step265838 : Forces 13 101 13 [1,5,0,0,9,2,0,8,10,12,4,3] [] Required := by
  refine splitGap ?_ step355600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355601⟩, step355602⟩, True.intro⟩, True.intro⟩, step355603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177858 : Forces 13 101 12 [1,5,0,0,9,2,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step265834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265835⟩, step265836⟩, True.intro⟩, True.intro⟩, step265837⟩, True.intro⟩, True.intro⟩, step265838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110728 : Forces 13 101 11 [1,5,0,0,9,2,0,8,10,0,4,3] [] Required := by
  refine advance 4 6 ?_ step177858
  decide +kernel

theorem step265839 : Forces 13 101 13 [1,5,0,0,9,2,0,8,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step265840 : Forces 13 101 13 [1,5,12,0,9,2,0,8,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step355604 : Forces 13 101 14 [1,5,0,12,9,2,0,8,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step433495 : Forces 13 101 16 [1,5,13,12,9,2,0,8,0,10,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433496 : Forces 13 101 16 [1,5,13,12,9,2,15,8,0,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step433497 : Forces 13 101 16 [1,5,13,12,9,2,0,8,15,10,4,3] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step407166 : Forces 13 101 15 [1,5,13,12,9,2,0,8,0,10,4,3] [] Required := by
  refine splitGap ?_ step433495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433496⟩, True.intro⟩, step433497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355605 : Forces 13 101 14 [1,5,13,12,9,2,0,8,0,10,4,3] [] Required := by
  refine advance 9 11 ?_ step407166
  decide +kernel

theorem step355606 : Forces 13 101 14 [1,5,0,12,9,2,13,8,0,10,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step355607 : Forces 13 101 14 [1,5,0,12,9,2,0,8,13,10,4,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step265841 : Forces 13 101 13 [1,5,0,12,9,2,0,8,0,10,4,3] [] Required := by
  refine splitGap ?_ step355604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355606⟩, True.intro⟩, step355607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265842 : Forces 13 101 13 [1,5,0,0,9,2,12,8,0,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step355608 : Forces 13 101 14 [1,5,0,0,9,2,0,8,12,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step433498 : Forces 13 101 16 [1,5,13,0,9,2,0,8,12,10,4,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step433499 : Forces 13 101 16 [1,5,13,15,9,2,0,8,12,10,4,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step433500 : Forces 13 101 16 [1,5,13,0,9,2,15,8,12,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step407167 : Forces 13 101 15 [1,5,13,0,9,2,0,8,12,10,4,3] [] Required := by
  refine splitGap ?_ step433498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433499⟩, True.intro⟩, True.intro⟩, step433500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355609 : Forces 13 101 14 [1,5,13,0,9,2,0,8,12,10,4,3] [] Required := by
  refine advance 9 11 ?_ step407167
  decide +kernel

theorem step355610 : Forces 13 101 14 [1,5,0,13,9,2,0,8,12,10,4,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step355611 : Forces 13 101 14 [1,5,0,0,9,2,13,8,12,10,4,3] [] Required := by
  refine priced 4 [(1,p 0xd24318818c2)] ?_
  decide +kernel

theorem step265843 : Forces 13 101 13 [1,5,0,0,9,2,0,8,12,10,4,3] [] Required := by
  refine splitGap ?_ step355608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355609⟩, step355610⟩, True.intro⟩, True.intro⟩, step355611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177859 : Forces 13 101 12 [1,5,0,0,9,2,0,8,0,10,4,3] [] Required := by
  refine splitGap ?_ step265839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265840⟩, step265841⟩, True.intro⟩, True.intro⟩, step265842⟩, True.intro⟩, step265843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110729 : Forces 13 101 11 [1,5,0,0,9,2,0,8,0,10,4,3] [] Required := by
  refine advance 4 6 ?_ step177859
  decide +kernel

theorem step58389 : Forces 13 101 10 [1,5,0,0,9,2,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step110724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110725⟩, step110726⟩, True.intro⟩, True.intro⟩, step110727⟩, True.intro⟩, step110728⟩, step110729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110730 : Forces 13 101 11 [1,5,0,0,0,2,9,8,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step110731 : Forces 13 101 11 [1,5,10,0,0,2,9,8,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x194c94a06922106),(1,p 0x154c94a06922106)] ?_
  decide +kernel

theorem step265844 : Forces 13 101 13 [1,5,0,10,0,2,9,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step265845 : Forces 13 101 13 [1,5,12,10,0,2,9,8,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step355612 : Forces 13 101 14 [1,5,0,10,12,2,9,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step355613 : Forces 13 101 14 [1,5,13,10,12,2,9,8,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step433501 : Forces 13 101 16 [1,5,0,10,12,2,9,8,13,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433502 : Forces 13 101 16 [1,5,15,10,12,2,9,8,13,0,4,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step433503 : Forces 13 101 16 [1,5,0,10,12,2,9,8,13,15,4,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step407168 : Forces 13 101 15 [1,5,0,10,12,2,9,8,13,0,4,3] [] Required := by
  refine splitGap ?_ step433501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355614 : Forces 13 101 14 [1,5,0,10,12,2,9,8,13,0,4,3] [] Required := by
  refine advance 4 6 ?_ step407168
  decide +kernel

theorem step355615 : Forces 13 101 14 [1,5,0,10,12,2,9,8,0,13,4,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step265846 : Forces 13 101 13 [1,5,0,10,12,2,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step355612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355614⟩, step355615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355616 : Forces 13 101 14 [1,5,0,10,0,2,9,8,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355617 : Forces 13 101 14 [1,5,13,10,0,2,9,8,12,0,4,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step407169 : Forces 13 101 15 [1,5,0,10,13,2,9,8,12,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407170 : Forces 13 101 15 [1,5,14,10,13,2,9,8,12,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step407171 : Forces 13 101 15 [1,5,0,10,13,2,9,8,12,14,4,3] [] Required := by
  refine collision 3 7 7 10 34 ?_
  decide +kernel

theorem step355618 : Forces 13 101 14 [1,5,0,10,13,2,9,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step407169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355619 : Forces 13 101 14 [1,5,0,10,0,2,9,8,12,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265847 : Forces 13 101 13 [1,5,0,10,0,2,9,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step355616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355617⟩, True.intro⟩, step355618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265848 : Forces 13 101 13 [1,5,0,10,0,2,9,8,0,12,4,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step177860 : Forces 13 101 12 [1,5,0,10,0,2,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step265844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265845⟩, True.intro⟩, step265846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265847⟩, step265848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110732 : Forces 13 101 11 [1,5,0,10,0,2,9,8,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step177860
  decide +kernel

theorem step110733 : Forces 13 101 11 [1,5,0,0,10,2,9,8,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x32992940d1c318818c2)] ?_
  decide +kernel

theorem step265849 : Forces 13 101 13 [1,5,0,0,0,2,9,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step265850 : Forces 13 101 13 [1,5,12,0,0,2,9,8,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step355620 : Forces 13 101 14 [1,5,0,12,0,2,9,8,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355621 : Forces 13 101 14 [1,5,13,12,0,2,9,8,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step355622 : Forces 13 101 14 [1,5,0,12,13,2,9,8,10,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step355623 : Forces 13 101 14 [1,5,0,12,0,2,9,8,10,13,4,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step265851 : Forces 13 101 13 [1,5,0,12,0,2,9,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step355620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355621⟩, True.intro⟩, step355622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355624 : Forces 13 101 14 [1,5,0,0,12,2,9,8,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step355625 : Forces 13 101 14 [1,5,13,0,12,2,9,8,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step355626 : Forces 13 101 14 [1,5,0,13,12,2,9,8,10,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step355627 : Forces 13 101 14 [1,5,0,0,12,2,9,8,10,13,4,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step265852 : Forces 13 101 13 [1,5,0,0,12,2,9,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step355624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355625⟩, step355626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265853 : Forces 13 101 13 [1,5,0,0,0,2,9,8,10,12,4,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step177861 : Forces 13 101 12 [1,5,0,0,0,2,9,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step265849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265850⟩, step265851⟩, step265852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110734 : Forces 13 101 11 [1,5,0,0,0,2,9,8,10,0,4,3] [] Required := by
  refine advance 5 7 ?_ step177861
  decide +kernel

theorem step110735 : Forces 13 101 11 [1,5,0,0,0,2,9,8,0,10,4,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step58390 : Forces 13 101 10 [1,5,0,0,0,2,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step110730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110731⟩, step110732⟩, step110733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110734⟩, step110735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110736 : Forces 13 101 11 [1,5,0,0,0,2,0,8,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step177862 : Forces 13 101 12 [1,5,10,0,0,2,0,8,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step265854 : Forces 13 101 13 [1,5,10,11,0,2,0,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265855 : Forces 13 101 13 [1,5,10,11,12,2,0,8,9,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step355628 : Forces 13 101 14 [1,5,10,11,0,2,12,8,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step355629 : Forces 13 101 14 [1,5,10,11,13,2,12,8,9,0,4,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step355630 : Forces 13 101 14 [1,5,10,11,0,2,12,8,9,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step265856 : Forces 13 101 13 [1,5,10,11,0,2,12,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step355628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265857 : Forces 13 101 13 [1,5,10,11,0,2,0,8,9,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177863 : Forces 13 101 12 [1,5,10,11,0,2,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step265854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265855⟩, True.intro⟩, step265856⟩, True.intro⟩, True.intro⟩, step265857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265858 : Forces 13 101 13 [1,5,10,0,11,2,0,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step265859 : Forces 13 101 13 [1,5,10,12,11,2,0,8,9,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step265860 : Forces 13 101 13 [1,5,10,0,11,2,12,8,9,0,4,3] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step265861 : Forces 13 101 13 [1,5,10,0,11,2,0,8,9,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177864 : Forces 13 101 12 [1,5,10,0,11,2,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step265858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265859⟩, True.intro⟩, True.intro⟩, step265860⟩, True.intro⟩, True.intro⟩, step265861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265862 : Forces 13 101 13 [1,5,10,0,0,2,11,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step265863 : Forces 13 101 13 [1,5,10,12,0,2,11,8,9,0,4,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step265864 : Forces 13 101 13 [1,5,10,0,12,2,11,8,9,0,4,3] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step265865 : Forces 13 101 13 [1,5,10,0,0,2,11,8,9,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step177865 : Forces 13 101 12 [1,5,10,0,0,2,11,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step265862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265863⟩, step265864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177866 : Forces 13 101 12 [1,5,10,0,0,2,0,8,9,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step110737 : Forces 13 101 11 [1,5,10,0,0,2,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step177862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177863⟩, step177864⟩, True.intro⟩, step177865⟩, True.intro⟩, True.intro⟩, step177866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177867 : Forces 13 101 12 [1,5,0,10,0,2,0,8,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177868 : Forces 13 101 12 [1,5,11,10,0,2,0,8,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step265866 : Forces 13 101 13 [1,5,0,10,11,2,0,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step265867 : Forces 13 101 13 [1,5,12,10,11,2,0,8,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step433504 : Forces 13 101 16 [1,5,0,10,11,2,12,8,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433505 : Forces 13 101 16 [1,5,15,10,11,2,12,8,9,0,4,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step433506 : Forces 13 101 16 [1,5,0,10,11,2,12,8,9,15,4,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step407172 : Forces 13 101 15 [1,5,0,10,11,2,12,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step433504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355631 : Forces 13 101 14 [1,5,0,10,11,2,12,8,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step407172
  decide +kernel

theorem step265868 : Forces 13 101 13 [1,5,0,10,11,2,12,8,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step355631
  decide +kernel

theorem step265869 : Forces 13 101 13 [1,5,0,10,11,2,0,8,9,12,4,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step177869 : Forces 13 101 12 [1,5,0,10,11,2,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step265866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265868⟩, True.intro⟩, True.intro⟩, step265869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265870 : Forces 13 101 13 [1,5,0,10,0,2,11,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step265871 : Forces 13 101 13 [1,5,12,10,0,2,11,8,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step433507 : Forces 13 101 16 [1,5,0,10,12,2,11,8,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433508 : Forces 13 101 16 [1,5,15,10,12,2,11,8,9,0,4,3] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step433509 : Forces 13 101 16 [1,5,0,10,12,2,11,8,9,15,4,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step407173 : Forces 13 101 15 [1,5,0,10,12,2,11,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step433507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355632 : Forces 13 101 14 [1,5,0,10,12,2,11,8,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step407173
  decide +kernel

theorem step265872 : Forces 13 101 13 [1,5,0,10,12,2,11,8,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step355632
  decide +kernel

theorem step265873 : Forces 13 101 13 [1,5,0,10,0,2,11,8,9,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step177870 : Forces 13 101 12 [1,5,0,10,0,2,11,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step265870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265871⟩, True.intro⟩, step265872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265874 : Forces 13 101 13 [1,5,0,10,0,2,0,8,9,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265875 : Forces 13 101 13 [1,5,12,10,0,2,0,8,9,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step265876 : Forces 13 101 13 [1,5,0,10,12,2,0,8,9,11,4,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step265877 : Forces 13 101 13 [1,5,0,10,0,2,12,8,9,11,4,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step177871 : Forces 13 101 12 [1,5,0,10,0,2,0,8,9,11,4,3] [] Required := by
  refine splitGap ?_ step265874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265875⟩, True.intro⟩, step265876⟩, True.intro⟩, step265877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110738 : Forces 13 101 11 [1,5,0,10,0,2,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step177867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177868⟩, True.intro⟩, step177869⟩, True.intro⟩, step177870⟩, True.intro⟩, True.intro⟩, step177871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177872 : Forces 13 101 12 [1,5,0,0,10,2,0,8,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step177873 : Forces 13 101 12 [1,5,11,0,10,2,0,8,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step355633 : Forces 13 101 14 [1,5,0,11,10,2,0,8,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step355634 : Forces 13 101 14 [1,5,13,11,10,2,0,8,9,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step355635 : Forces 13 101 14 [1,5,0,11,10,2,13,8,9,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step355636 : Forces 13 101 14 [1,5,0,11,10,2,0,8,9,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step265878 : Forces 13 101 13 [1,5,0,11,10,2,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step355633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355635⟩, True.intro⟩, True.intro⟩, step355636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177874 : Forces 13 101 12 [1,5,0,11,10,2,0,8,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step265878
  decide +kernel

theorem step407174 : Forces 13 101 15 [1,5,0,0,10,2,11,8,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step407175 : Forces 13 101 15 [1,5,14,0,10,2,11,8,9,0,4,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step433510 : Forces 13 101 16 [1,5,0,14,10,2,11,8,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433511 : Forces 13 101 16 [1,5,15,14,10,2,11,8,9,0,4,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step433512 : Forces 13 101 16 [1,5,0,14,10,2,11,8,9,15,4,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step407176 : Forces 13 101 15 [1,5,0,14,10,2,11,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step433510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407177 : Forces 13 101 15 [1,5,0,0,10,2,11,8,9,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step355637 : Forces 13 101 14 [1,5,0,0,10,2,11,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step407174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407175⟩, step407176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265879 : Forces 13 101 13 [1,5,0,0,10,2,11,8,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step355637
  decide +kernel

theorem step177875 : Forces 13 101 12 [1,5,0,0,10,2,11,8,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step265879
  decide +kernel

theorem step355638 : Forces 13 101 14 [1,5,0,0,10,2,0,8,9,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step355639 : Forces 13 101 14 [1,5,13,0,10,2,0,8,9,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step407178 : Forces 13 101 15 [1,5,0,13,10,2,0,8,9,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step407179 : Forces 13 101 15 [1,5,14,13,10,2,0,8,9,11,4,3] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step407180 : Forces 13 101 15 [1,5,0,13,10,2,14,8,9,11,4,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step355640 : Forces 13 101 14 [1,5,0,13,10,2,0,8,9,11,4,3] [] Required := by
  refine splitGap ?_ step407178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355641 : Forces 13 101 14 [1,5,0,0,10,2,13,8,9,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step265880 : Forces 13 101 13 [1,5,0,0,10,2,0,8,9,11,4,3] [] Required := by
  refine splitGap ?_ step355638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355639⟩, step355640⟩, True.intro⟩, True.intro⟩, step355641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177876 : Forces 13 101 12 [1,5,0,0,10,2,0,8,9,11,4,3] [] Required := by
  refine advance 4 6 ?_ step265880
  decide +kernel

theorem step110739 : Forces 13 101 11 [1,5,0,0,10,2,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step177872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177873⟩, step177874⟩, True.intro⟩, True.intro⟩, step177875⟩, True.intro⟩, True.intro⟩, step177876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177877 : Forces 13 101 12 [1,5,0,0,0,2,10,8,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step177878 : Forces 13 101 12 [1,5,11,0,0,2,10,8,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step355642 : Forces 13 101 14 [1,5,0,11,0,2,10,8,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355643 : Forces 13 101 14 [1,5,13,11,0,2,10,8,9,0,4,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step407181 : Forces 13 101 15 [1,5,0,11,13,2,10,8,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407182 : Forces 13 101 15 [1,5,14,11,13,2,10,8,9,0,4,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step407183 : Forces 13 101 15 [1,5,0,11,13,2,10,8,9,14,4,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step355644 : Forces 13 101 14 [1,5,0,11,13,2,10,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step407181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355645 : Forces 13 101 14 [1,5,0,11,0,2,10,8,9,13,4,3] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step265881 : Forces 13 101 13 [1,5,0,11,0,2,10,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step355642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355643⟩, True.intro⟩, step355644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177879 : Forces 13 101 12 [1,5,0,11,0,2,10,8,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265881
  decide +kernel

theorem step407184 : Forces 13 101 15 [1,5,0,0,11,2,10,8,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step407185 : Forces 13 101 15 [1,5,14,0,11,2,10,8,9,0,4,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step407186 : Forces 13 101 15 [1,5,0,14,11,2,10,8,9,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step407187 : Forces 13 101 15 [1,5,0,0,11,2,10,8,9,14,4,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step355646 : Forces 13 101 14 [1,5,0,0,11,2,10,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step407184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407185⟩, step407186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265882 : Forces 13 101 13 [1,5,0,0,11,2,10,8,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step355646
  decide +kernel

theorem step177880 : Forces 13 101 12 [1,5,0,0,11,2,10,8,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265882
  decide +kernel

theorem step177881 : Forces 13 101 12 [1,5,0,0,0,2,10,8,9,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step110740 : Forces 13 101 11 [1,5,0,0,0,2,10,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step177877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177878⟩, step177879⟩, step177880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110741 : Forces 13 101 11 [1,5,0,0,0,2,0,8,9,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step58391 : Forces 13 101 10 [1,5,0,0,0,2,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step110736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110737⟩, step110738⟩, step110739⟩, True.intro⟩, step110740⟩, True.intro⟩, True.intro⟩, step110741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110742 : Forces 13 101 11 [1,5,0,0,0,2,0,8,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110743 : Forces 13 101 11 [1,5,10,0,0,2,0,8,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step177882 : Forces 13 101 12 [1,5,0,10,0,2,0,8,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177883 : Forces 13 101 12 [1,5,11,10,0,2,0,8,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step177884 : Forces 13 101 12 [1,5,0,10,11,2,0,8,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step177885 : Forces 13 101 12 [1,5,0,10,0,2,11,8,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step265883 : Forces 13 101 13 [1,5,0,10,0,2,0,8,11,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265884 : Forces 13 101 13 [1,5,12,10,0,2,0,8,11,9,4,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step265885 : Forces 13 101 13 [1,5,0,10,12,2,0,8,11,9,4,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step265886 : Forces 13 101 13 [1,5,0,10,0,2,12,8,11,9,4,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step177886 : Forces 13 101 12 [1,5,0,10,0,2,0,8,11,9,4,3] [] Required := by
  refine splitGap ?_ step265883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265884⟩, True.intro⟩, step265885⟩, True.intro⟩, step265886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110744 : Forces 13 101 11 [1,5,0,10,0,2,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step177882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177883⟩, True.intro⟩, step177884⟩, True.intro⟩, step177885⟩, True.intro⟩, step177886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177887 : Forces 13 101 12 [1,5,0,0,10,2,0,8,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177888 : Forces 13 101 12 [1,5,11,0,10,2,0,8,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step407188 : Forces 13 101 15 [1,5,0,11,10,2,0,8,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step433513 : Forces 13 101 16 [1,5,14,11,10,2,0,8,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433514 : Forces 13 101 16 [1,5,14,11,10,2,15,8,0,9,4,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step433515 : Forces 13 101 16 [1,5,14,11,10,2,0,8,15,9,4,3] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step407189 : Forces 13 101 15 [1,5,14,11,10,2,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step433513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433514⟩, True.intro⟩, step433515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407190 : Forces 13 101 15 [1,5,0,11,10,2,14,8,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407191 : Forces 13 101 15 [1,5,0,11,10,2,0,8,14,9,4,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step355647 : Forces 13 101 14 [1,5,0,11,10,2,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step407188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407190⟩, True.intro⟩, step407191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265887 : Forces 13 101 13 [1,5,0,11,10,2,0,8,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step355647
  decide +kernel

theorem step177889 : Forces 13 101 12 [1,5,0,11,10,2,0,8,0,9,4,3] [] Required := by
  refine advance 4 6 ?_ step265887
  decide +kernel

theorem step177890 : Forces 13 101 12 [1,5,0,0,10,2,11,8,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step407192 : Forces 13 101 15 [1,5,0,0,10,2,0,8,11,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step407193 : Forces 13 101 15 [1,5,14,0,10,2,0,8,11,9,4,3] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step407194 : Forces 13 101 15 [1,5,0,14,10,2,0,8,11,9,4,3] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step407195 : Forces 13 101 15 [1,5,0,0,10,2,14,8,11,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step355648 : Forces 13 101 14 [1,5,0,0,10,2,0,8,11,9,4,3] [] Required := by
  refine splitGap ?_ step407192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407193⟩, step407194⟩, True.intro⟩, True.intro⟩, step407195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265888 : Forces 13 101 13 [1,5,0,0,10,2,0,8,11,9,4,3] [] Required := by
  refine advance 9 11 ?_ step355648
  decide +kernel

theorem step177891 : Forces 13 101 12 [1,5,0,0,10,2,0,8,11,9,4,3] [] Required := by
  refine advance 4 6 ?_ step265888
  decide +kernel

theorem step110745 : Forces 13 101 11 [1,5,0,0,10,2,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step177887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177888⟩, step177889⟩, True.intro⟩, True.intro⟩, step177890⟩, True.intro⟩, step177891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177892 : Forces 13 101 12 [1,5,0,0,0,2,10,8,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step177893 : Forces 13 101 12 [1,5,11,0,0,2,10,8,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step407196 : Forces 13 101 15 [1,5,0,11,0,2,10,8,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step407197 : Forces 13 101 15 [1,5,14,11,0,2,10,8,0,9,4,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step407198 : Forces 13 101 15 [1,5,0,11,14,2,10,8,0,9,4,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step433516 : Forces 13 101 16 [1,5,0,11,0,2,10,8,14,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433517 : Forces 13 101 16 [1,5,15,11,0,2,10,8,14,9,4,3] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step433518 : Forces 13 101 16 [1,5,0,11,15,2,10,8,14,9,4,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step407199 : Forces 13 101 15 [1,5,0,11,0,2,10,8,14,9,4,3] [] Required := by
  refine splitGap ?_ step433516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433517⟩, True.intro⟩, step433518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355649 : Forces 13 101 14 [1,5,0,11,0,2,10,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step407196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407197⟩, True.intro⟩, step407198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265889 : Forces 13 101 13 [1,5,0,11,0,2,10,8,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step355649
  decide +kernel

theorem step177894 : Forces 13 101 12 [1,5,0,11,0,2,10,8,0,9,4,3] [] Required := by
  refine advance 5 7 ?_ step265889
  decide +kernel

theorem step177895 : Forces 13 101 12 [1,5,0,0,11,2,10,8,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step177896 : Forces 13 101 12 [1,5,0,0,0,2,10,8,11,9,4,3] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step110746 : Forces 13 101 11 [1,5,0,0,0,2,10,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step177892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177893⟩, step177894⟩, step177895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110747 : Forces 13 101 11 [1,5,0,0,0,2,0,8,10,9,4,3] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step58392 : Forces 13 101 10 [1,5,0,0,0,2,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step110742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110743⟩, step110744⟩, step110745⟩, True.intro⟩, step110746⟩, True.intro⟩, step110747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58393 : Forces 13 101 10 [1,5,0,0,0,2,0,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
