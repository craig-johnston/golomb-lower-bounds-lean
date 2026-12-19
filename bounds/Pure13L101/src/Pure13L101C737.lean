import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step121580 : Forces 13 101 11 [1,6,0,0,8,9,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step121581 : Forces 13 101 11 [1,6,10,0,8,9,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step193965 : Forces 13 101 12 [1,6,0,10,8,9,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step193966 : Forces 13 101 12 [1,6,11,10,8,9,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step282665 : Forces 13 101 13 [1,6,0,10,8,9,11,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step282666 : Forces 13 101 13 [1,6,12,10,8,9,11,4,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step282667 : Forces 13 101 13 [1,6,0,10,8,9,11,4,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step282668 : Forces 13 101 13 [1,6,0,10,8,9,11,4,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193967 : Forces 13 101 12 [1,6,0,10,8,9,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282667⟩, step282668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282669 : Forces 13 101 13 [1,6,0,10,8,9,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282670 : Forces 13 101 13 [1,6,12,10,8,9,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step282671 : Forces 13 101 13 [1,6,0,10,8,9,12,4,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step282672 : Forces 13 101 13 [1,6,0,10,8,9,0,4,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193968 : Forces 13 101 12 [1,6,0,10,8,9,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282671⟩, True.intro⟩, True.intro⟩, step282672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282673 : Forces 13 101 13 [1,6,0,10,8,9,0,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step282674 : Forces 13 101 13 [1,6,12,10,8,9,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step282675 : Forces 13 101 13 [1,6,0,10,8,9,12,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step282676 : Forces 13 101 13 [1,6,0,10,8,9,0,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step193969 : Forces 13 101 12 [1,6,0,10,8,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step282673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282675⟩, True.intro⟩, step282676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121582 : Forces 13 101 11 [1,6,0,10,8,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193967⟩, True.intro⟩, step193968⟩, step193969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193970 : Forces 13 101 12 [1,6,0,0,8,9,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step193971 : Forces 13 101 12 [1,6,11,0,8,9,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step193972 : Forces 13 101 12 [1,6,0,11,8,9,10,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step282677 : Forces 13 101 13 [1,6,0,0,8,9,10,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step282678 : Forces 13 101 13 [1,6,12,0,8,9,10,4,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step365280 : Forces 13 101 14 [1,6,0,12,8,9,10,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365281 : Forces 13 101 14 [1,6,13,12,8,9,10,4,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step365282 : Forces 13 101 14 [1,6,0,12,8,9,10,4,11,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step282679 : Forces 13 101 13 [1,6,0,12,8,9,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282680 : Forces 13 101 13 [1,6,0,0,8,9,10,4,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193973 : Forces 13 101 12 [1,6,0,0,8,9,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282678⟩, step282679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282681 : Forces 13 101 13 [1,6,0,0,8,9,10,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step282682 : Forces 13 101 13 [1,6,12,0,8,9,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step435861 : Forces 13 101 16 [1,6,0,12,8,9,10,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435862 : Forces 13 101 16 [1,6,15,12,8,9,10,4,0,11,2,3] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step435863 : Forces 13 101 16 [1,6,0,12,8,9,10,4,15,11,2,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step412249 : Forces 13 101 15 [1,6,0,12,8,9,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365283 : Forces 13 101 14 [1,6,0,12,8,9,10,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step412249
  decide +kernel

theorem step282683 : Forces 13 101 13 [1,6,0,12,8,9,10,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365283
  decide +kernel

theorem step282684 : Forces 13 101 13 [1,6,0,0,8,9,10,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step193974 : Forces 13 101 12 [1,6,0,0,8,9,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step282681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282682⟩, step282683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121583 : Forces 13 101 11 [1,6,0,0,8,9,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193971⟩, step193972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193973⟩, step193974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193975 : Forces 13 101 12 [1,6,0,0,8,9,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step193976 : Forces 13 101 12 [1,6,11,0,8,9,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step282685 : Forces 13 101 13 [1,6,0,11,8,9,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282686 : Forces 13 101 13 [1,6,12,11,8,9,0,4,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step365284 : Forces 13 101 14 [1,6,0,11,8,9,12,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365285 : Forces 13 101 14 [1,6,13,11,8,9,12,4,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step365286 : Forces 13 101 14 [1,6,0,11,8,9,12,4,10,13,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step282687 : Forces 13 101 13 [1,6,0,11,8,9,12,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282688 : Forces 13 101 13 [1,6,0,11,8,9,0,4,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193977 : Forces 13 101 12 [1,6,0,11,8,9,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282687⟩, True.intro⟩, True.intro⟩, step282688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282689 : Forces 13 101 13 [1,6,0,0,8,9,11,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step365287 : Forces 13 101 14 [1,6,12,0,8,9,11,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step365288 : Forces 13 101 14 [1,6,12,13,8,9,11,4,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step365289 : Forces 13 101 14 [1,6,12,0,8,9,11,4,10,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step282690 : Forces 13 101 13 [1,6,12,0,8,9,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282691 : Forces 13 101 13 [1,6,0,12,8,9,11,4,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step282692 : Forces 13 101 13 [1,6,0,0,8,9,11,4,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193978 : Forces 13 101 12 [1,6,0,0,8,9,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282690⟩, step282691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193979 : Forces 13 101 12 [1,6,0,0,8,9,0,4,10,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step121584 : Forces 13 101 11 [1,6,0,0,8,9,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step193975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193976⟩, step193977⟩, True.intro⟩, True.intro⟩, step193978⟩, True.intro⟩, True.intro⟩, step193979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193980 : Forces 13 101 12 [1,6,0,0,8,9,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step193981 : Forces 13 101 12 [1,6,11,0,8,9,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step365290 : Forces 13 101 14 [1,6,0,11,8,9,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step365291 : Forces 13 101 14 [1,6,13,11,8,9,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step365292 : Forces 13 101 14 [1,6,0,11,8,9,13,4,0,10,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step365293 : Forces 13 101 14 [1,6,0,11,8,9,0,4,13,10,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step282693 : Forces 13 101 13 [1,6,0,11,8,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365292⟩, True.intro⟩, step365293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193982 : Forces 13 101 12 [1,6,0,11,8,9,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step282693
  decide +kernel

theorem step193983 : Forces 13 101 12 [1,6,0,0,8,9,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step193984 : Forces 13 101 12 [1,6,0,0,8,9,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121585 : Forces 13 101 11 [1,6,0,0,8,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step193980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193981⟩, step193982⟩, True.intro⟩, True.intro⟩, step193983⟩, True.intro⟩, step193984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66366 : Forces 13 101 10 [1,6,0,0,8,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121581⟩, step121582⟩, True.intro⟩, True.intro⟩, step121583⟩, True.intro⟩, step121584⟩, step121585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121586 : Forces 13 101 11 [1,6,0,0,8,0,9,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step193985 : Forces 13 101 12 [1,6,10,0,8,0,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step282694 : Forces 13 101 13 [1,6,10,11,8,0,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step282695 : Forces 13 101 13 [1,6,10,11,8,12,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step282696 : Forces 13 101 13 [1,6,10,11,8,0,9,4,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step282697 : Forces 13 101 13 [1,6,10,11,8,0,9,4,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193986 : Forces 13 101 12 [1,6,10,11,8,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282695⟩, True.intro⟩, True.intro⟩, step282696⟩, step282697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282698 : Forces 13 101 13 [1,6,10,0,8,11,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step282699 : Forces 13 101 13 [1,6,10,12,8,11,9,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step282700 : Forces 13 101 13 [1,6,10,0,8,11,9,4,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step282701 : Forces 13 101 13 [1,6,10,0,8,11,9,4,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193987 : Forces 13 101 12 [1,6,10,0,8,11,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282700⟩, step282701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282702 : Forces 13 101 13 [1,6,10,0,8,0,9,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step412250 : Forces 13 101 15 [1,6,10,12,8,0,9,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412251 : Forces 13 101 15 [1,6,10,12,8,14,9,4,11,0,2,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step412252 : Forces 13 101 15 [1,6,10,12,8,0,9,4,11,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365294 : Forces 13 101 14 [1,6,10,12,8,0,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282703 : Forces 13 101 13 [1,6,10,12,8,0,9,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365294
  decide +kernel

theorem step412253 : Forces 13 101 15 [1,6,10,0,8,12,9,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412254 : Forces 13 101 15 [1,6,10,14,8,12,9,4,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step412255 : Forces 13 101 15 [1,6,10,0,8,12,9,4,11,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365295 : Forces 13 101 14 [1,6,10,0,8,12,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282704 : Forces 13 101 13 [1,6,10,0,8,12,9,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365295
  decide +kernel

theorem step282705 : Forces 13 101 13 [1,6,10,0,8,0,9,4,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193988 : Forces 13 101 12 [1,6,10,0,8,0,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282703⟩, True.intro⟩, step282704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193989 : Forces 13 101 12 [1,6,10,0,8,0,9,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121587 : Forces 13 101 11 [1,6,10,0,8,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193986⟩, True.intro⟩, step193987⟩, True.intro⟩, True.intro⟩, step193988⟩, step193989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193990 : Forces 13 101 12 [1,6,0,10,8,0,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step193991 : Forces 13 101 12 [1,6,11,10,8,0,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step282706 : Forces 13 101 13 [1,6,0,10,8,11,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step282707 : Forces 13 101 13 [1,6,12,10,8,11,9,4,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step412256 : Forces 13 101 15 [1,6,0,10,8,11,9,4,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412257 : Forces 13 101 15 [1,6,14,10,8,11,9,4,12,0,2,3] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step412258 : Forces 13 101 15 [1,6,0,10,8,11,9,4,12,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365296 : Forces 13 101 14 [1,6,0,10,8,11,9,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step412256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282708 : Forces 13 101 13 [1,6,0,10,8,11,9,4,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365296
  decide +kernel

theorem step435864 : Forces 13 101 16 [1,6,0,10,8,11,9,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435865 : Forces 13 101 16 [1,6,15,10,8,11,9,4,0,12,2,3] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step435866 : Forces 13 101 16 [1,6,0,10,8,11,9,4,15,12,2,3] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step412259 : Forces 13 101 15 [1,6,0,10,8,11,9,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step435864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365297 : Forces 13 101 14 [1,6,0,10,8,11,9,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412259
  decide +kernel

theorem step282709 : Forces 13 101 13 [1,6,0,10,8,11,9,4,0,12,2,3] [] Required := by
  refine advance 6 8 ?_ step365297
  decide +kernel

theorem step193992 : Forces 13 101 12 [1,6,0,10,8,11,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282708⟩, step282709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282710 : Forces 13 101 13 [1,6,0,10,8,0,9,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step282711 : Forces 13 101 13 [1,6,12,10,8,0,9,4,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step412260 : Forces 13 101 15 [1,6,0,10,8,12,9,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412261 : Forces 13 101 15 [1,6,14,10,8,12,9,4,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step412262 : Forces 13 101 15 [1,6,0,10,8,12,9,4,11,14,2,3] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step365298 : Forces 13 101 14 [1,6,0,10,8,12,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282712 : Forces 13 101 13 [1,6,0,10,8,12,9,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365298
  decide +kernel

theorem step282713 : Forces 13 101 13 [1,6,0,10,8,0,9,4,11,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step193993 : Forces 13 101 12 [1,6,0,10,8,0,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282711⟩, True.intro⟩, True.intro⟩, step282712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193994 : Forces 13 101 12 [1,6,0,10,8,0,9,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121588 : Forces 13 101 11 [1,6,0,10,8,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193991⟩, True.intro⟩, True.intro⟩, step193992⟩, True.intro⟩, True.intro⟩, step193993⟩, step193994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193995 : Forces 13 101 12 [1,6,0,0,8,10,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step193996 : Forces 13 101 12 [1,6,11,0,8,10,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step193997 : Forces 13 101 12 [1,6,0,11,8,10,9,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step282714 : Forces 13 101 13 [1,6,0,0,8,10,9,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step282715 : Forces 13 101 13 [1,6,12,0,8,10,9,4,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step412263 : Forces 13 101 15 [1,6,0,12,8,10,9,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412264 : Forces 13 101 15 [1,6,14,12,8,10,9,4,11,0,2,3] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step412265 : Forces 13 101 15 [1,6,0,12,8,10,9,4,11,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365299 : Forces 13 101 14 [1,6,0,12,8,10,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282716 : Forces 13 101 13 [1,6,0,12,8,10,9,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365299
  decide +kernel

theorem step282717 : Forces 13 101 13 [1,6,0,0,8,10,9,4,11,12,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step193998 : Forces 13 101 12 [1,6,0,0,8,10,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282715⟩, step282716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193999 : Forces 13 101 12 [1,6,0,0,8,10,9,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121589 : Forces 13 101 11 [1,6,0,0,8,10,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193996⟩, step193997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193998⟩, step193999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194000 : Forces 13 101 12 [1,6,0,0,8,0,9,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step282718 : Forces 13 101 13 [1,6,11,0,8,0,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step282719 : Forces 13 101 13 [1,6,11,12,8,0,9,4,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step435867 : Forces 13 101 16 [1,6,11,0,8,12,9,4,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435868 : Forces 13 101 16 [1,6,11,15,8,12,9,4,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step435869 : Forces 13 101 16 [1,6,11,0,8,12,9,4,10,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step412266 : Forces 13 101 15 [1,6,11,0,8,12,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step435867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365300 : Forces 13 101 14 [1,6,11,0,8,12,9,4,10,0,2,3] [] Required := by
  refine advance 7 9 ?_ step412266
  decide +kernel

theorem step282720 : Forces 13 101 13 [1,6,11,0,8,12,9,4,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365300
  decide +kernel

theorem step282721 : Forces 13 101 13 [1,6,11,0,8,0,9,4,10,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194001 : Forces 13 101 12 [1,6,11,0,8,0,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282719⟩, True.intro⟩, step282720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282722 : Forces 13 101 13 [1,6,0,11,8,0,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step282723 : Forces 13 101 13 [1,6,12,11,8,0,9,4,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step282724 : Forces 13 101 13 [1,6,0,11,8,12,9,4,10,0,2,3] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e34518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step282725 : Forces 13 101 13 [1,6,0,11,8,0,9,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194002 : Forces 13 101 12 [1,6,0,11,8,0,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282723⟩, True.intro⟩, True.intro⟩, step282724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282726 : Forces 13 101 13 [1,6,0,0,8,11,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step282727 : Forces 13 101 13 [1,6,12,0,8,11,9,4,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step282728 : Forces 13 101 13 [1,6,0,12,8,11,9,4,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step282729 : Forces 13 101 13 [1,6,0,0,8,11,9,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194003 : Forces 13 101 12 [1,6,0,0,8,11,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282727⟩, step282728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194004 : Forces 13 101 12 [1,6,0,0,8,0,9,4,10,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121590 : Forces 13 101 11 [1,6,0,0,8,0,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194001⟩, step194002⟩, True.intro⟩, step194003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121591 : Forces 13 101 11 [1,6,0,0,8,0,9,4,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step66367 : Forces 13 101 10 [1,6,0,0,8,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121587⟩, step121588⟩, True.intro⟩, step121589⟩, True.intro⟩, True.intro⟩, step121590⟩, step121591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121592 : Forces 13 101 11 [1,6,0,0,8,0,0,4,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step194005 : Forces 13 101 12 [1,6,10,0,8,0,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step282730 : Forces 13 101 13 [1,6,10,11,8,0,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step412267 : Forces 13 101 15 [1,6,10,11,8,12,0,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412268 : Forces 13 101 15 [1,6,10,11,8,12,14,4,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step412269 : Forces 13 101 15 [1,6,10,11,8,12,0,4,9,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step365301 : Forces 13 101 14 [1,6,10,11,8,12,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412268⟩, True.intro⟩, True.intro⟩, step412269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282731 : Forces 13 101 13 [1,6,10,11,8,12,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365301
  decide +kernel

theorem step282732 : Forces 13 101 13 [1,6,10,11,8,0,12,4,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282733 : Forces 13 101 13 [1,6,10,11,8,0,0,4,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194006 : Forces 13 101 12 [1,6,10,11,8,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282731⟩, step282732⟩, True.intro⟩, True.intro⟩, step282733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282734 : Forces 13 101 13 [1,6,10,0,8,11,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412270 : Forces 13 101 15 [1,6,10,12,8,11,0,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412271 : Forces 13 101 15 [1,6,10,12,8,11,14,4,9,0,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step412272 : Forces 13 101 15 [1,6,10,12,8,11,0,4,9,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365302 : Forces 13 101 14 [1,6,10,12,8,11,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412271⟩, True.intro⟩, True.intro⟩, step412272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282735 : Forces 13 101 13 [1,6,10,12,8,11,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365302
  decide +kernel

theorem step282736 : Forces 13 101 13 [1,6,10,0,8,11,12,4,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282737 : Forces 13 101 13 [1,6,10,0,8,11,0,4,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194007 : Forces 13 101 12 [1,6,10,0,8,11,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282735⟩, True.intro⟩, True.intro⟩, step282736⟩, True.intro⟩, True.intro⟩, step282737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282738 : Forces 13 101 13 [1,6,10,0,8,0,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step412273 : Forces 13 101 15 [1,6,10,12,8,0,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412274 : Forces 13 101 15 [1,6,10,12,8,14,11,4,9,0,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step412275 : Forces 13 101 15 [1,6,10,12,8,0,11,4,9,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365303 : Forces 13 101 14 [1,6,10,12,8,0,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282739 : Forces 13 101 13 [1,6,10,12,8,0,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365303
  decide +kernel

theorem step412276 : Forces 13 101 15 [1,6,10,0,8,12,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412277 : Forces 13 101 15 [1,6,10,14,8,12,11,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step412278 : Forces 13 101 15 [1,6,10,0,8,12,11,4,9,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365304 : Forces 13 101 14 [1,6,10,0,8,12,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282740 : Forces 13 101 13 [1,6,10,0,8,12,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365304
  decide +kernel

theorem step282741 : Forces 13 101 13 [1,6,10,0,8,0,11,4,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194008 : Forces 13 101 12 [1,6,10,0,8,0,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282739⟩, True.intro⟩, step282740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194009 : Forces 13 101 12 [1,6,10,0,8,0,0,4,9,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121593 : Forces 13 101 11 [1,6,10,0,8,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194006⟩, True.intro⟩, step194007⟩, step194008⟩, True.intro⟩, True.intro⟩, step194009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194010 : Forces 13 101 12 [1,6,0,10,8,0,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step194011 : Forces 13 101 12 [1,6,11,10,8,0,0,4,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step282742 : Forces 13 101 13 [1,6,0,10,8,11,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282743 : Forces 13 101 13 [1,6,12,10,8,11,0,4,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step412279 : Forces 13 101 15 [1,6,0,10,8,11,12,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412280 : Forces 13 101 15 [1,6,14,10,8,11,12,4,9,0,2,3] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step412281 : Forces 13 101 15 [1,6,0,10,8,11,12,4,9,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365305 : Forces 13 101 14 [1,6,0,10,8,11,12,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282744 : Forces 13 101 13 [1,6,0,10,8,11,12,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365305
  decide +kernel

theorem step282745 : Forces 13 101 13 [1,6,0,10,8,11,0,4,9,12,2,3] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step194012 : Forces 13 101 12 [1,6,0,10,8,11,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282744⟩, True.intro⟩, True.intro⟩, step282745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282746 : Forces 13 101 13 [1,6,0,10,8,0,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step282747 : Forces 13 101 13 [1,6,12,10,8,0,11,4,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step412282 : Forces 13 101 15 [1,6,0,10,8,12,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412283 : Forces 13 101 15 [1,6,14,10,8,12,11,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step412284 : Forces 13 101 15 [1,6,0,10,8,12,11,4,9,14,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step365306 : Forces 13 101 14 [1,6,0,10,8,12,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282748 : Forces 13 101 13 [1,6,0,10,8,12,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365306
  decide +kernel

theorem step282749 : Forces 13 101 13 [1,6,0,10,8,0,11,4,9,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step194013 : Forces 13 101 12 [1,6,0,10,8,0,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282747⟩, True.intro⟩, True.intro⟩, step282748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194014 : Forces 13 101 12 [1,6,0,10,8,0,0,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121594 : Forces 13 101 11 [1,6,0,10,8,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194011⟩, True.intro⟩, True.intro⟩, step194012⟩, step194013⟩, True.intro⟩, True.intro⟩, step194014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194015 : Forces 13 101 12 [1,6,0,0,8,10,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step194016 : Forces 13 101 12 [1,6,11,0,8,10,0,4,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step282750 : Forces 13 101 13 [1,6,0,11,8,10,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282751 : Forces 13 101 13 [1,6,12,11,8,10,0,4,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step412285 : Forces 13 101 15 [1,6,0,11,8,10,12,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412286 : Forces 13 101 15 [1,6,14,11,8,10,12,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step412287 : Forces 13 101 15 [1,6,0,11,8,10,12,4,9,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step365307 : Forces 13 101 14 [1,6,0,11,8,10,12,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282752 : Forces 13 101 13 [1,6,0,11,8,10,12,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365307
  decide +kernel

theorem step282753 : Forces 13 101 13 [1,6,0,11,8,10,0,4,9,12,2,3] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step194017 : Forces 13 101 12 [1,6,0,11,8,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282752⟩, True.intro⟩, True.intro⟩, step282753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282754 : Forces 13 101 13 [1,6,0,0,8,10,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step282755 : Forces 13 101 13 [1,6,12,0,8,10,11,4,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step412288 : Forces 13 101 15 [1,6,0,12,8,10,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412289 : Forces 13 101 15 [1,6,14,12,8,10,11,4,9,0,2,3] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step412290 : Forces 13 101 15 [1,6,0,12,8,10,11,4,9,14,2,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step365308 : Forces 13 101 14 [1,6,0,12,8,10,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282756 : Forces 13 101 13 [1,6,0,12,8,10,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365308
  decide +kernel

theorem step282757 : Forces 13 101 13 [1,6,0,0,8,10,11,4,9,12,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step194018 : Forces 13 101 12 [1,6,0,0,8,10,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282755⟩, step282756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194019 : Forces 13 101 12 [1,6,0,0,8,10,0,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121595 : Forces 13 101 11 [1,6,0,0,8,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194016⟩, step194017⟩, True.intro⟩, True.intro⟩, step194018⟩, True.intro⟩, True.intro⟩, step194019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194020 : Forces 13 101 12 [1,6,0,0,8,0,10,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step282758 : Forces 13 101 13 [1,6,11,0,8,0,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step282759 : Forces 13 101 13 [1,6,11,12,8,0,10,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step435870 : Forces 13 101 16 [1,6,11,0,8,12,10,4,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435871 : Forces 13 101 16 [1,6,11,15,8,12,10,4,9,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step435872 : Forces 13 101 16 [1,6,11,0,8,12,10,4,9,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step412291 : Forces 13 101 15 [1,6,11,0,8,12,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step435870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365309 : Forces 13 101 14 [1,6,11,0,8,12,10,4,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step412291
  decide +kernel

theorem step282760 : Forces 13 101 13 [1,6,11,0,8,12,10,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365309
  decide +kernel

theorem step282761 : Forces 13 101 13 [1,6,11,0,8,0,10,4,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194021 : Forces 13 101 12 [1,6,11,0,8,0,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282759⟩, True.intro⟩, step282760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282762 : Forces 13 101 13 [1,6,0,11,8,0,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step282763 : Forces 13 101 13 [1,6,12,11,8,0,10,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step282764 : Forces 13 101 13 [1,6,0,11,8,12,10,4,9,0,2,3] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e34518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step282765 : Forces 13 101 13 [1,6,0,11,8,0,10,4,9,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194022 : Forces 13 101 12 [1,6,0,11,8,0,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282763⟩, True.intro⟩, True.intro⟩, step282764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282766 : Forces 13 101 13 [1,6,0,0,8,11,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step282767 : Forces 13 101 13 [1,6,12,0,8,11,10,4,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step282768 : Forces 13 101 13 [1,6,0,12,8,11,10,4,9,0,2,3] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e34518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step282769 : Forces 13 101 13 [1,6,0,0,8,11,10,4,9,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194023 : Forces 13 101 12 [1,6,0,0,8,11,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282767⟩, step282768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194024 : Forces 13 101 12 [1,6,0,0,8,0,10,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121596 : Forces 13 101 11 [1,6,0,0,8,0,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194021⟩, step194022⟩, True.intro⟩, step194023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121597 : Forces 13 101 11 [1,6,0,0,8,0,0,4,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step66368 : Forces 13 101 10 [1,6,0,0,8,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step121592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121593⟩, step121594⟩, True.intro⟩, step121595⟩, step121596⟩, True.intro⟩, True.intro⟩, step121597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121598 : Forces 13 101 11 [1,6,0,0,8,0,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step121599 : Forces 13 101 11 [1,6,10,0,8,0,0,4,0,9,2,3] [] Required := by
  refine priced 10002 [(667,p 0xc98941344831468a41852082902),(1333,p 0x99294113463142908),(1333,p 0x1294913463142108)] ?_
  decide +kernel

theorem step282770 : Forces 13 101 13 [1,6,0,10,8,0,0,4,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step282771 : Forces 13 101 13 [1,6,12,10,8,0,0,4,0,9,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step365310 : Forces 13 101 14 [1,6,0,10,8,12,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step365311 : Forces 13 101 14 [1,6,13,10,8,12,0,4,0,9,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step435873 : Forces 13 101 16 [1,6,0,10,8,12,13,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435874 : Forces 13 101 16 [1,6,15,10,8,12,13,4,0,9,2,3] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step435875 : Forces 13 101 16 [1,6,0,10,8,12,13,4,15,9,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step412292 : Forces 13 101 15 [1,6,0,10,8,12,13,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365312 : Forces 13 101 14 [1,6,0,10,8,12,13,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412292
  decide +kernel

theorem step365313 : Forces 13 101 14 [1,6,0,10,8,12,0,4,13,9,2,3] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step282772 : Forces 13 101 13 [1,6,0,10,8,12,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365312⟩, True.intro⟩, step365313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365314 : Forces 13 101 14 [1,6,0,10,8,0,12,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435876 : Forces 13 101 16 [1,6,13,10,8,0,12,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435877 : Forces 13 101 16 [1,6,13,10,8,15,12,4,0,9,2,3] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step435878 : Forces 13 101 16 [1,6,13,10,8,0,12,4,15,9,2,3] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step412293 : Forces 13 101 15 [1,6,13,10,8,0,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435877⟩, True.intro⟩, True.intro⟩, step435878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365315 : Forces 13 101 14 [1,6,13,10,8,0,12,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412293
  decide +kernel

theorem step435879 : Forces 13 101 16 [1,6,0,10,8,13,12,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435880 : Forces 13 101 16 [1,6,15,10,8,13,12,4,0,9,2,3] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step435881 : Forces 13 101 16 [1,6,0,10,8,13,12,4,15,9,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step412294 : Forces 13 101 15 [1,6,0,10,8,13,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365316 : Forces 13 101 14 [1,6,0,10,8,13,12,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412294
  decide +kernel

theorem step365317 : Forces 13 101 14 [1,6,0,10,8,0,12,4,13,9,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] ?_
  decide +kernel

theorem step282773 : Forces 13 101 13 [1,6,0,10,8,0,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365315⟩, True.intro⟩, True.intro⟩, step365316⟩, True.intro⟩, True.intro⟩, step365317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282774 : Forces 13 101 13 [1,6,0,10,8,0,0,4,12,9,2,3] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step194025 : Forces 13 101 12 [1,6,0,10,8,0,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step282770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282771⟩, True.intro⟩, True.intro⟩, step282772⟩, step282773⟩, True.intro⟩, step282774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121600 : Forces 13 101 11 [1,6,0,10,8,0,0,4,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step194025
  decide +kernel

theorem step282775 : Forces 13 101 13 [1,6,0,0,8,10,0,4,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step282776 : Forces 13 101 13 [1,6,12,0,8,10,0,4,0,9,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step365318 : Forces 13 101 14 [1,6,0,12,8,10,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step365319 : Forces 13 101 14 [1,6,13,12,8,10,0,4,0,9,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step435882 : Forces 13 101 16 [1,6,0,12,8,10,13,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435883 : Forces 13 101 16 [1,6,15,12,8,10,13,4,0,9,2,3] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step435884 : Forces 13 101 16 [1,6,0,12,8,10,13,4,15,9,2,3] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step412295 : Forces 13 101 15 [1,6,0,12,8,10,13,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365320 : Forces 13 101 14 [1,6,0,12,8,10,13,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412295
  decide +kernel

theorem step365321 : Forces 13 101 14 [1,6,0,12,8,10,0,4,13,9,2,3] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step282777 : Forces 13 101 13 [1,6,0,12,8,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365320⟩, True.intro⟩, step365321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365322 : Forces 13 101 14 [1,6,0,0,8,10,12,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step435885 : Forces 13 101 16 [1,6,13,0,8,10,12,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step435886 : Forces 13 101 16 [1,6,13,15,8,10,12,4,0,9,2,3] [] Required := by
  refine collision 1 4 4 8 34 ?_
  decide +kernel

theorem step435887 : Forces 13 101 16 [1,6,13,0,8,10,12,4,15,9,2,3] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step412296 : Forces 13 101 15 [1,6,13,0,8,10,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365323 : Forces 13 101 14 [1,6,13,0,8,10,12,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412296
  decide +kernel

theorem step435888 : Forces 13 101 16 [1,6,0,13,8,10,12,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435889 : Forces 13 101 16 [1,6,15,13,8,10,12,4,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step435890 : Forces 13 101 16 [1,6,0,13,8,10,12,4,15,9,2,3] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step412297 : Forces 13 101 15 [1,6,0,13,8,10,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365324 : Forces 13 101 14 [1,6,0,13,8,10,12,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412297
  decide +kernel

theorem step365325 : Forces 13 101 14 [1,6,0,0,8,10,12,4,13,9,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step282778 : Forces 13 101 13 [1,6,0,0,8,10,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365323⟩, step365324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282779 : Forces 13 101 13 [1,6,0,0,8,10,0,4,12,9,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step194026 : Forces 13 101 12 [1,6,0,0,8,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step282775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282776⟩, step282777⟩, True.intro⟩, True.intro⟩, step282778⟩, True.intro⟩, step282779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121601 : Forces 13 101 11 [1,6,0,0,8,10,0,4,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step194026
  decide +kernel

theorem step121602 : Forces 13 101 11 [1,6,0,0,8,0,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step121603 : Forces 13 101 11 [1,6,0,0,8,0,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66369 : Forces 13 101 10 [1,6,0,0,8,0,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step121598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121599⟩, step121600⟩, True.intro⟩, step121601⟩, step121602⟩, True.intro⟩, step121603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66370 : Forces 13 101 10 [1,6,0,0,0,8,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
