import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62740 : Forces 13 101 10 [1,3,0,6,0,8,0,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62741 : Forces 13 101 10 [1,3,9,6,0,8,0,0,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step115876 : Forces 13 101 11 [1,3,0,6,9,8,0,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step115877 : Forces 13 101 11 [1,3,10,6,9,8,0,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step184198 : Forces 13 101 12 [1,3,0,6,9,8,10,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184199 : Forces 13 101 12 [1,3,11,6,9,8,10,0,0,0,2,5] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step271911 : Forces 13 101 13 [1,3,0,6,9,8,10,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271912 : Forces 13 101 13 [1,3,12,6,9,8,10,11,0,0,2,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step271913 : Forces 13 101 13 [1,3,0,6,9,8,10,11,12,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step359590 : Forces 13 101 14 [1,3,0,6,9,8,10,11,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step359591 : Forces 13 101 14 [1,3,13,6,9,8,10,11,0,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359592 : Forces 13 101 14 [1,3,0,6,9,8,10,11,13,12,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step271914 : Forces 13 101 13 [1,3,0,6,9,8,10,11,0,12,2,5] [] Required := by
  refine splitGap ?_ step359590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184200 : Forces 13 101 12 [1,3,0,6,9,8,10,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step271911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271913⟩, step271914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271915 : Forces 13 101 13 [1,3,0,6,9,8,10,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271916 : Forces 13 101 13 [1,3,12,6,9,8,10,0,11,0,2,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step271917 : Forces 13 101 13 [1,3,0,6,9,8,10,12,11,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step271918 : Forces 13 101 13 [1,3,0,6,9,8,10,0,11,12,2,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step184201 : Forces 13 101 12 [1,3,0,6,9,8,10,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step271915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271917⟩, True.intro⟩, step271918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184202 : Forces 13 101 12 [1,3,0,6,9,8,10,0,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step115878 : Forces 13 101 11 [1,3,0,6,9,8,10,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184200⟩, step184201⟩, step184202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184203 : Forces 13 101 12 [1,3,0,6,9,8,0,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184204 : Forces 13 101 12 [1,3,11,6,9,8,0,10,0,0,2,5] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step271919 : Forces 13 101 13 [1,3,0,6,9,8,11,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271920 : Forces 13 101 13 [1,3,12,6,9,8,11,10,0,0,2,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step359593 : Forces 13 101 14 [1,3,0,6,9,8,11,10,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359594 : Forces 13 101 14 [1,3,13,6,9,8,11,10,12,0,2,5] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step359595 : Forces 13 101 14 [1,3,0,6,9,8,11,10,12,13,2,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step271921 : Forces 13 101 13 [1,3,0,6,9,8,11,10,12,0,2,5] [] Required := by
  refine splitGap ?_ step359593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271922 : Forces 13 101 13 [1,3,0,6,9,8,11,10,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184205 : Forces 13 101 12 [1,3,0,6,9,8,11,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step271919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271921⟩, step271922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271923 : Forces 13 101 13 [1,3,0,6,9,8,0,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271924 : Forces 13 101 13 [1,3,12,6,9,8,0,10,11,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step359596 : Forces 13 101 14 [1,3,0,6,9,8,12,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359597 : Forces 13 101 14 [1,3,13,6,9,8,12,10,11,0,2,5] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step359598 : Forces 13 101 14 [1,3,0,6,9,8,12,10,11,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step271925 : Forces 13 101 13 [1,3,0,6,9,8,12,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step359596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271926 : Forces 13 101 13 [1,3,0,6,9,8,0,10,11,12,2,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step184206 : Forces 13 101 12 [1,3,0,6,9,8,0,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step271923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271925⟩, True.intro⟩, True.intro⟩, step271926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271927 : Forces 13 101 13 [1,3,0,6,9,8,0,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step271928 : Forces 13 101 13 [1,3,12,6,9,8,0,10,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step409363 : Forces 13 101 15 [1,3,0,6,9,8,12,10,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409364 : Forces 13 101 15 [1,3,14,6,9,8,12,10,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409365 : Forces 13 101 15 [1,3,0,6,9,8,12,10,14,11,2,5] [] Required := by
  refine collision 3 7 7 10 35 ?_
  decide +kernel

theorem step359599 : Forces 13 101 14 [1,3,0,6,9,8,12,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step409363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271929 : Forces 13 101 13 [1,3,0,6,9,8,12,10,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359599
  decide +kernel

theorem step271930 : Forces 13 101 13 [1,3,0,6,9,8,0,10,12,11,2,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step184207 : Forces 13 101 12 [1,3,0,6,9,8,0,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step271927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271929⟩, True.intro⟩, step271930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115879 : Forces 13 101 11 [1,3,0,6,9,8,0,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184205⟩, True.intro⟩, step184206⟩, step184207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184208 : Forces 13 101 12 [1,3,0,6,9,8,0,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184209 : Forces 13 101 12 [1,3,11,6,9,8,0,0,10,0,2,5] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step271931 : Forces 13 101 13 [1,3,0,6,9,8,11,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271932 : Forces 13 101 13 [1,3,12,6,9,8,11,0,10,0,2,5] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step271933 : Forces 13 101 13 [1,3,0,6,9,8,11,12,10,0,2,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step271934 : Forces 13 101 13 [1,3,0,6,9,8,11,0,10,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184210 : Forces 13 101 12 [1,3,0,6,9,8,11,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step271931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271933⟩, True.intro⟩, step271934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271935 : Forces 13 101 13 [1,3,0,6,9,8,0,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271936 : Forces 13 101 13 [1,3,12,6,9,8,0,11,10,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step271937 : Forces 13 101 13 [1,3,0,6,9,8,12,11,10,0,2,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step359600 : Forces 13 101 14 [1,3,0,6,9,8,0,11,10,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step359601 : Forces 13 101 14 [1,3,13,6,9,8,0,11,10,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359602 : Forces 13 101 14 [1,3,0,6,9,8,13,11,10,12,2,5] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step271938 : Forces 13 101 13 [1,3,0,6,9,8,0,11,10,12,2,5] [] Required := by
  refine splitGap ?_ step359600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184211 : Forces 13 101 12 [1,3,0,6,9,8,0,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step271935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271937⟩, True.intro⟩, True.intro⟩, step271938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184212 : Forces 13 101 12 [1,3,0,6,9,8,0,0,10,11,2,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step115880 : Forces 13 101 11 [1,3,0,6,9,8,0,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184210⟩, step184211⟩, True.intro⟩, step184212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115881 : Forces 13 101 11 [1,3,0,6,9,8,0,0,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step62742 : Forces 13 101 10 [1,3,0,6,9,8,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step115876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115878⟩, step115879⟩, step115880⟩, step115881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115882 : Forces 13 101 11 [1,3,0,6,0,8,9,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step115883 : Forces 13 101 11 [1,3,10,6,0,8,9,0,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step184213 : Forces 13 101 12 [1,3,0,6,10,8,9,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184214 : Forces 13 101 12 [1,3,11,6,10,8,9,0,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step271939 : Forces 13 101 13 [1,3,0,6,10,8,9,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271940 : Forces 13 101 13 [1,3,12,6,10,8,9,11,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step359603 : Forces 13 101 14 [1,3,0,6,10,8,9,11,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359604 : Forces 13 101 14 [1,3,13,6,10,8,9,11,12,0,2,5] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step359605 : Forces 13 101 14 [1,3,0,6,10,8,9,11,12,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step271941 : Forces 13 101 13 [1,3,0,6,10,8,9,11,12,0,2,5] [] Required := by
  refine splitGap ?_ step359603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359606 : Forces 13 101 14 [1,3,0,6,10,8,9,11,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step359607 : Forces 13 101 14 [1,3,13,6,10,8,9,11,0,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359608 : Forces 13 101 14 [1,3,0,6,10,8,9,11,13,12,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step271942 : Forces 13 101 13 [1,3,0,6,10,8,9,11,0,12,2,5] [] Required := by
  refine splitGap ?_ step359606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184215 : Forces 13 101 12 [1,3,0,6,10,8,9,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step271939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271941⟩, step271942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271943 : Forces 13 101 13 [1,3,0,6,10,8,9,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271944 : Forces 13 101 13 [1,3,12,6,10,8,9,0,11,0,2,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step359609 : Forces 13 101 14 [1,3,0,6,10,8,9,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359610 : Forces 13 101 14 [1,3,13,6,10,8,9,12,11,0,2,5] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step359611 : Forces 13 101 14 [1,3,0,6,10,8,9,12,11,13,2,5] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step271945 : Forces 13 101 13 [1,3,0,6,10,8,9,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step359609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359612 : Forces 13 101 14 [1,3,0,6,10,8,9,0,11,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step359613 : Forces 13 101 14 [1,3,13,6,10,8,9,0,11,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359614 : Forces 13 101 14 [1,3,0,6,10,8,9,13,11,12,2,5] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step271946 : Forces 13 101 13 [1,3,0,6,10,8,9,0,11,12,2,5] [] Required := by
  refine splitGap ?_ step359612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184216 : Forces 13 101 12 [1,3,0,6,10,8,9,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step271943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271945⟩, True.intro⟩, step271946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184217 : Forces 13 101 12 [1,3,0,6,10,8,9,0,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step115884 : Forces 13 101 11 [1,3,0,6,10,8,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184215⟩, step184216⟩, step184217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184218 : Forces 13 101 12 [1,3,0,6,0,8,9,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step184219 : Forces 13 101 12 [1,3,11,6,0,8,9,10,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step184220 : Forces 13 101 12 [1,3,0,6,11,8,9,10,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step271947 : Forces 13 101 13 [1,3,0,6,0,8,9,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271948 : Forces 13 101 13 [1,3,12,6,0,8,9,10,11,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step359615 : Forces 13 101 14 [1,3,0,6,12,8,9,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359616 : Forces 13 101 14 [1,3,13,6,12,8,9,10,11,0,2,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step359617 : Forces 13 101 14 [1,3,0,6,12,8,9,10,11,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step271949 : Forces 13 101 13 [1,3,0,6,12,8,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step359615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271950 : Forces 13 101 13 [1,3,0,6,0,8,9,10,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184221 : Forces 13 101 12 [1,3,0,6,0,8,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step271947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271948⟩, True.intro⟩, step271949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271951 : Forces 13 101 13 [1,3,0,6,0,8,9,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step271952 : Forces 13 101 13 [1,3,12,6,0,8,9,10,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step271953 : Forces 13 101 13 [1,3,0,6,12,8,9,10,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step409366 : Forces 13 101 15 [1,3,0,6,0,8,9,10,12,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step409367 : Forces 13 101 15 [1,3,14,6,0,8,9,10,12,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409368 : Forces 13 101 15 [1,3,0,6,14,8,9,10,12,11,2,5] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step359618 : Forces 13 101 14 [1,3,0,6,0,8,9,10,12,11,2,5] [] Required := by
  refine splitGap ?_ step409366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409367⟩, True.intro⟩, step409368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271954 : Forces 13 101 13 [1,3,0,6,0,8,9,10,12,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359618
  decide +kernel

theorem step184222 : Forces 13 101 12 [1,3,0,6,0,8,9,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step271951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271952⟩, True.intro⟩, step271953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115885 : Forces 13 101 11 [1,3,0,6,0,8,9,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184219⟩, True.intro⟩, step184220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184221⟩, step184222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184223 : Forces 13 101 12 [1,3,0,6,0,8,9,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step184224 : Forces 13 101 12 [1,3,11,6,0,8,9,0,10,0,2,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step184225 : Forces 13 101 12 [1,3,0,6,11,8,9,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step271955 : Forces 13 101 13 [1,3,0,6,0,8,9,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271956 : Forces 13 101 13 [1,3,12,6,0,8,9,11,10,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step271957 : Forces 13 101 13 [1,3,0,6,12,8,9,11,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step359619 : Forces 13 101 14 [1,3,0,6,0,8,9,11,10,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step359620 : Forces 13 101 14 [1,3,13,6,0,8,9,11,10,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359621 : Forces 13 101 14 [1,3,0,6,13,8,9,11,10,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step271958 : Forces 13 101 13 [1,3,0,6,0,8,9,11,10,12,2,5] [] Required := by
  refine splitGap ?_ step359619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359620⟩, True.intro⟩, step359621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184226 : Forces 13 101 12 [1,3,0,6,0,8,9,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step271955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271956⟩, True.intro⟩, step271957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271959 : Forces 13 101 13 [1,3,0,6,0,8,9,0,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step271960 : Forces 13 101 13 [1,3,12,6,0,8,9,0,10,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step271961 : Forces 13 101 13 [1,3,0,6,12,8,9,0,10,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step271962 : Forces 13 101 13 [1,3,0,6,0,8,9,12,10,11,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step184227 : Forces 13 101 12 [1,3,0,6,0,8,9,0,10,11,2,5] [] Required := by
  refine splitGap ?_ step271959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271960⟩, True.intro⟩, step271961⟩, True.intro⟩, True.intro⟩, step271962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115886 : Forces 13 101 11 [1,3,0,6,0,8,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184224⟩, True.intro⟩, step184225⟩, True.intro⟩, True.intro⟩, step184226⟩, True.intro⟩, step184227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115887 : Forces 13 101 11 [1,3,0,6,0,8,9,0,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step62743 : Forces 13 101 10 [1,3,0,6,0,8,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step115882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115883⟩, True.intro⟩, step115884⟩, True.intro⟩, True.intro⟩, step115885⟩, step115886⟩, step115887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115888 : Forces 13 101 11 [1,3,0,6,0,8,0,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115889 : Forces 13 101 11 [1,3,10,6,0,8,0,9,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step184228 : Forces 13 101 12 [1,3,0,6,10,8,0,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184229 : Forces 13 101 12 [1,3,11,6,10,8,0,9,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step271963 : Forces 13 101 13 [1,3,0,6,10,8,11,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271964 : Forces 13 101 13 [1,3,12,6,10,8,11,9,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step359622 : Forces 13 101 14 [1,3,0,6,10,8,11,9,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359623 : Forces 13 101 14 [1,3,13,6,10,8,11,9,12,0,2,5] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step359624 : Forces 13 101 14 [1,3,0,6,10,8,11,9,12,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step271965 : Forces 13 101 13 [1,3,0,6,10,8,11,9,12,0,2,5] [] Required := by
  refine splitGap ?_ step359622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271966 : Forces 13 101 13 [1,3,0,6,10,8,11,9,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184230 : Forces 13 101 12 [1,3,0,6,10,8,11,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step271963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271965⟩, step271966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271967 : Forces 13 101 13 [1,3,0,6,10,8,0,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271968 : Forces 13 101 13 [1,3,12,6,10,8,0,9,11,0,2,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step271969 : Forces 13 101 13 [1,3,0,6,10,8,12,9,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step359625 : Forces 13 101 14 [1,3,0,6,10,8,0,9,11,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step359626 : Forces 13 101 14 [1,3,13,6,10,8,0,9,11,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359627 : Forces 13 101 14 [1,3,0,6,10,8,13,9,11,12,2,5] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step271970 : Forces 13 101 13 [1,3,0,6,10,8,0,9,11,12,2,5] [] Required := by
  refine splitGap ?_ step359625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184231 : Forces 13 101 12 [1,3,0,6,10,8,0,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step271967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271969⟩, True.intro⟩, True.intro⟩, step271970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184232 : Forces 13 101 12 [1,3,0,6,10,8,0,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step115890 : Forces 13 101 11 [1,3,0,6,10,8,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184230⟩, True.intro⟩, step184231⟩, step184232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184233 : Forces 13 101 12 [1,3,0,6,0,8,10,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step184234 : Forces 13 101 12 [1,3,11,6,0,8,10,9,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step184235 : Forces 13 101 12 [1,3,0,6,11,8,10,9,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step271971 : Forces 13 101 13 [1,3,0,6,0,8,10,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271972 : Forces 13 101 13 [1,3,12,6,0,8,10,9,11,0,2,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step271973 : Forces 13 101 13 [1,3,0,6,12,8,10,9,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step271974 : Forces 13 101 13 [1,3,0,6,0,8,10,9,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184236 : Forces 13 101 12 [1,3,0,6,0,8,10,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step271971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271972⟩, True.intro⟩, step271973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184237 : Forces 13 101 12 [1,3,0,6,0,8,10,9,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step115891 : Forces 13 101 11 [1,3,0,6,0,8,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184234⟩, True.intro⟩, step184235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184236⟩, step184237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184238 : Forces 13 101 12 [1,3,0,6,0,8,0,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step184239 : Forces 13 101 12 [1,3,11,6,0,8,0,9,10,0,2,5] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(1379,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step184240 : Forces 13 101 12 [1,3,0,6,11,8,0,9,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step184241 : Forces 13 101 12 [1,3,0,6,0,8,11,9,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step184242 : Forces 13 101 12 [1,3,0,6,0,8,0,9,10,11,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step115892 : Forces 13 101 11 [1,3,0,6,0,8,0,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step184238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184239⟩, True.intro⟩, step184240⟩, True.intro⟩, step184241⟩, True.intro⟩, True.intro⟩, step184242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184243 : Forces 13 101 12 [1,3,0,6,0,8,0,9,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step184244 : Forces 13 101 12 [1,3,11,6,0,8,0,9,0,10,2,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step184245 : Forces 13 101 12 [1,3,0,6,11,8,0,9,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step359628 : Forces 13 101 14 [1,3,0,6,0,8,11,9,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359629 : Forces 13 101 14 [1,3,13,6,0,8,11,9,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step359630 : Forces 13 101 14 [1,3,0,6,13,8,11,9,0,10,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step409369 : Forces 13 101 15 [1,3,0,6,0,8,11,9,13,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step409370 : Forces 13 101 15 [1,3,14,6,0,8,11,9,13,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409371 : Forces 13 101 15 [1,3,0,6,14,8,11,9,13,10,2,5] [] Required := by
  refine collision 3 7 7 12 39 ?_
  decide +kernel

theorem step359631 : Forces 13 101 14 [1,3,0,6,0,8,11,9,13,10,2,5] [] Required := by
  refine splitGap ?_ step409369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409370⟩, True.intro⟩, step409371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271975 : Forces 13 101 13 [1,3,0,6,0,8,11,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step359628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359629⟩, True.intro⟩, step359630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184246 : Forces 13 101 12 [1,3,0,6,0,8,11,9,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step271975
  decide +kernel

theorem step184247 : Forces 13 101 12 [1,3,0,6,0,8,0,9,11,10,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step115893 : Forces 13 101 11 [1,3,0,6,0,8,0,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step184243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184244⟩, True.intro⟩, step184245⟩, True.intro⟩, step184246⟩, True.intro⟩, step184247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62744 : Forces 13 101 10 [1,3,0,6,0,8,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step115888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115889⟩, True.intro⟩, step115890⟩, True.intro⟩, step115891⟩, True.intro⟩, step115892⟩, step115893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115894 : Forces 13 101 11 [1,3,0,6,0,8,0,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115895 : Forces 13 101 11 [1,3,10,6,0,8,0,0,9,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step184248 : Forces 13 101 12 [1,3,0,6,10,8,0,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184249 : Forces 13 101 12 [1,3,11,6,10,8,0,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step271976 : Forces 13 101 13 [1,3,0,6,10,8,11,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271977 : Forces 13 101 13 [1,3,12,6,10,8,11,0,9,0,2,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step359632 : Forces 13 101 14 [1,3,0,6,10,8,11,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359633 : Forces 13 101 14 [1,3,13,6,10,8,11,12,9,0,2,5] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step359634 : Forces 13 101 14 [1,3,0,6,10,8,11,12,9,13,2,5] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step271978 : Forces 13 101 13 [1,3,0,6,10,8,11,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step359632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271979 : Forces 13 101 13 [1,3,0,6,10,8,11,0,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184250 : Forces 13 101 12 [1,3,0,6,10,8,11,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step271976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271978⟩, True.intro⟩, step271979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271980 : Forces 13 101 13 [1,3,0,6,10,8,0,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271981 : Forces 13 101 13 [1,3,12,6,10,8,0,11,9,0,2,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step271982 : Forces 13 101 13 [1,3,0,6,10,8,12,11,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step359635 : Forces 13 101 14 [1,3,0,6,10,8,0,11,9,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step359636 : Forces 13 101 14 [1,3,13,6,10,8,0,11,9,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359637 : Forces 13 101 14 [1,3,0,6,10,8,13,11,9,12,2,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step271983 : Forces 13 101 13 [1,3,0,6,10,8,0,11,9,12,2,5] [] Required := by
  refine splitGap ?_ step359635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184251 : Forces 13 101 12 [1,3,0,6,10,8,0,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step271980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271982⟩, True.intro⟩, True.intro⟩, step271983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184252 : Forces 13 101 12 [1,3,0,6,10,8,0,0,9,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step115896 : Forces 13 101 11 [1,3,0,6,10,8,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184250⟩, step184251⟩, True.intro⟩, step184252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184253 : Forces 13 101 12 [1,3,0,6,0,8,10,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step184254 : Forces 13 101 12 [1,3,11,6,0,8,10,0,9,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step271984 : Forces 13 101 13 [1,3,0,6,11,8,10,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271985 : Forces 13 101 13 [1,3,12,6,11,8,10,0,9,0,2,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step359638 : Forces 13 101 14 [1,3,0,6,11,8,10,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359639 : Forces 13 101 14 [1,3,13,6,11,8,10,12,9,0,2,5] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step359640 : Forces 13 101 14 [1,3,0,6,11,8,10,12,9,13,2,5] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step271986 : Forces 13 101 13 [1,3,0,6,11,8,10,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step359638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271987 : Forces 13 101 13 [1,3,0,6,11,8,10,0,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step184255 : Forces 13 101 12 [1,3,0,6,11,8,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step271984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271986⟩, True.intro⟩, step271987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271988 : Forces 13 101 13 [1,3,0,6,0,8,10,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271989 : Forces 13 101 13 [1,3,12,6,0,8,10,11,9,0,2,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step271990 : Forces 13 101 13 [1,3,0,6,12,8,10,11,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step271991 : Forces 13 101 13 [1,3,0,6,0,8,10,11,9,12,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step184256 : Forces 13 101 12 [1,3,0,6,0,8,10,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step271988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271989⟩, True.intro⟩, step271990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184257 : Forces 13 101 12 [1,3,0,6,0,8,10,0,9,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step115897 : Forces 13 101 11 [1,3,0,6,0,8,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184254⟩, True.intro⟩, step184255⟩, True.intro⟩, True.intro⟩, step184256⟩, True.intro⟩, step184257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184258 : Forces 13 101 12 [1,3,0,6,0,8,0,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step184259 : Forces 13 101 12 [1,3,11,6,0,8,0,10,9,0,2,5] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(1379,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step184260 : Forces 13 101 12 [1,3,0,6,11,8,0,10,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step184261 : Forces 13 101 12 [1,3,0,6,0,8,11,10,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step184262 : Forces 13 101 12 [1,3,0,6,0,8,0,10,9,11,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step115898 : Forces 13 101 11 [1,3,0,6,0,8,0,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step184258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184259⟩, True.intro⟩, step184260⟩, True.intro⟩, step184261⟩, True.intro⟩, True.intro⟩, step184262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115899 : Forces 13 101 11 [1,3,0,6,0,8,0,0,9,10,2,5] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x4d11ce61a314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step62745 : Forces 13 101 10 [1,3,0,6,0,8,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step115894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115895⟩, True.intro⟩, step115896⟩, True.intro⟩, step115897⟩, step115898⟩, True.intro⟩, step115899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115900 : Forces 13 101 11 [1,3,0,6,0,8,0,0,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115901 : Forces 13 101 11 [1,3,10,6,0,8,0,0,0,9,2,5] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step115902 : Forces 13 101 11 [1,3,0,6,10,8,0,0,0,9,2,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step115903 : Forces 13 101 11 [1,3,0,6,0,8,10,0,0,9,2,5] [] Required := by
  refine priced 10002 [(1667,p 0xca6420e21061e314824418820c2),(1666,p 0x4c8420294a),(1667,p 0x4210)] ?_
  decide +kernel

theorem step271992 : Forces 13 101 13 [1,3,0,6,0,8,0,10,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step271993 : Forces 13 101 13 [1,3,12,6,0,8,0,10,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step359641 : Forces 13 101 14 [1,3,0,6,12,8,0,10,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359642 : Forces 13 101 14 [1,3,13,6,12,8,0,10,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409372 : Forces 13 101 15 [1,3,0,6,12,8,13,10,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409373 : Forces 13 101 15 [1,3,14,6,12,8,13,10,0,9,2,5] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step409374 : Forces 13 101 15 [1,3,0,6,12,8,13,10,14,9,2,5] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step359643 : Forces 13 101 14 [1,3,0,6,12,8,13,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step409372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359644 : Forces 13 101 14 [1,3,0,6,12,8,0,10,13,9,2,5] [] Required := by
  refine priced 6 [(1,p 0x2239cc24418820c2)] ?_
  decide +kernel

theorem step271994 : Forces 13 101 13 [1,3,0,6,12,8,0,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step359641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359643⟩, True.intro⟩, step359644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359645 : Forces 13 101 14 [1,3,0,6,0,8,12,10,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359646 : Forces 13 101 14 [1,3,13,6,0,8,12,10,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409375 : Forces 13 101 15 [1,3,0,6,13,8,12,10,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409376 : Forces 13 101 15 [1,3,14,6,13,8,12,10,0,9,2,5] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step409377 : Forces 13 101 15 [1,3,0,6,13,8,12,10,14,9,2,5] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step359647 : Forces 13 101 14 [1,3,0,6,13,8,12,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step409375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359648 : Forces 13 101 14 [1,3,0,6,0,8,12,10,13,9,2,5] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step271995 : Forces 13 101 13 [1,3,0,6,0,8,12,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step359645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359646⟩, True.intro⟩, step359647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271996 : Forces 13 101 13 [1,3,0,6,0,8,0,10,12,9,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step184263 : Forces 13 101 12 [1,3,0,6,0,8,0,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step271992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271993⟩, True.intro⟩, step271994⟩, True.intro⟩, step271995⟩, True.intro⟩, step271996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115904 : Forces 13 101 11 [1,3,0,6,0,8,0,10,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step184263
  decide +kernel

theorem step115905 : Forces 13 101 11 [1,3,0,6,0,8,0,0,10,9,2,5] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x4d11ce61a314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step62746 : Forces 13 101 10 [1,3,0,6,0,8,0,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step115900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115901⟩, True.intro⟩, step115902⟩, True.intro⟩, step115903⟩, step115904⟩, step115905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29495 : Forces 13 101 9 [1,3,0,6,0,8,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step62740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62741⟩, True.intro⟩, step62742⟩, True.intro⟩, step62743⟩, step62744⟩, step62745⟩, step62746⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
