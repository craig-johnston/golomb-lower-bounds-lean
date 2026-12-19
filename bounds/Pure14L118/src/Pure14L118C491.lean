import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32652 : Forces 14 118 11 [1,3,0,0,0,8,0,6,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step32653 : Forces 14 118 11 [1,3,10,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step61728 : Forces 14 118 12 [1,3,0,10,0,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step61729 : Forces 14 118 12 [1,3,11,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step106840 : Forces 14 118 13 [1,3,0,10,11,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106841 : Forces 14 118 13 [1,3,12,10,11,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step146295 : Forces 14 118 14 [1,3,0,10,11,8,12,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step146296 : Forces 14 118 14 [1,3,13,10,11,8,12,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146297 : Forces 14 118 14 [1,3,0,10,11,8,12,6,13,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step146298 : Forces 14 118 14 [1,3,0,10,11,8,12,6,0,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step106842 : Forces 14 118 13 [1,3,0,10,11,8,12,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step146295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146297⟩, step146298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146299 : Forces 14 118 14 [1,3,0,10,11,8,0,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146300 : Forces 14 118 14 [1,3,13,10,11,8,0,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146301 : Forces 14 118 14 [1,3,0,10,11,8,13,6,12,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step146302 : Forces 14 118 14 [1,3,0,10,11,8,0,6,12,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step106843 : Forces 14 118 13 [1,3,0,10,11,8,0,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step146299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146301⟩, True.intro⟩, True.intro⟩, step146302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106844 : Forces 14 118 13 [1,3,0,10,11,8,0,6,0,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step61730 : Forces 14 118 12 [1,3,0,10,11,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step106840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106842⟩, True.intro⟩, step106843⟩, step106844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106845 : Forces 14 118 13 [1,3,0,10,0,8,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106846 : Forces 14 118 13 [1,3,12,10,0,8,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step146303 : Forces 14 118 14 [1,3,0,10,12,8,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step146304 : Forces 14 118 14 [1,3,13,10,12,8,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146305 : Forces 14 118 14 [1,3,0,10,12,8,11,6,13,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step146306 : Forces 14 118 14 [1,3,0,10,12,8,11,6,0,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step106847 : Forces 14 118 13 [1,3,0,10,12,8,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step146303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146305⟩, step146306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146307 : Forces 14 118 14 [1,3,0,10,0,8,11,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step146308 : Forces 14 118 14 [1,3,13,10,0,8,11,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176791 : Forces 14 118 16 [1,3,0,10,13,8,11,6,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176792 : Forces 14 118 16 [1,3,15,10,13,8,11,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step176793 : Forces 14 118 16 [1,3,0,10,13,8,11,6,12,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step166657 : Forces 14 118 15 [1,3,0,10,13,8,11,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step176791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146309 : Forces 14 118 14 [1,3,0,10,13,8,11,6,12,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166657
  decide +kernel

theorem step146310 : Forces 14 118 14 [1,3,0,10,0,8,11,6,12,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step106848 : Forces 14 118 13 [1,3,0,10,0,8,11,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step146307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146308⟩, True.intro⟩, step146309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146311 : Forces 14 118 14 [1,3,0,10,0,8,11,6,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step146312 : Forces 14 118 14 [1,3,13,10,0,8,11,6,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146313 : Forces 14 118 14 [1,3,0,10,13,8,11,6,0,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step146314 : Forces 14 118 14 [1,3,0,10,0,8,11,6,13,12,9,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step106849 : Forces 14 118 13 [1,3,0,10,0,8,11,6,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step146311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146312⟩, True.intro⟩, step146313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61731 : Forces 14 118 12 [1,3,0,10,0,8,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step106845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106846⟩, True.intro⟩, step106847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106848⟩, step106849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106850 : Forces 14 118 13 [1,3,0,10,0,8,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step106851 : Forces 14 118 13 [1,3,12,10,0,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step146315 : Forces 14 118 14 [1,3,0,10,12,8,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146316 : Forces 14 118 14 [1,3,13,10,12,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146317 : Forces 14 118 14 [1,3,0,10,12,8,13,6,11,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step146318 : Forces 14 118 14 [1,3,0,10,12,8,0,6,11,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step106852 : Forces 14 118 13 [1,3,0,10,12,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step146315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146317⟩, True.intro⟩, True.intro⟩, step146318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146319 : Forces 14 118 14 [1,3,0,10,0,8,12,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step146320 : Forces 14 118 14 [1,3,13,10,0,8,12,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176794 : Forces 14 118 16 [1,3,0,10,13,8,12,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176795 : Forces 14 118 16 [1,3,15,10,13,8,12,6,11,0,9,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step176796 : Forces 14 118 16 [1,3,0,10,13,8,12,6,11,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step166658 : Forces 14 118 15 [1,3,0,10,13,8,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step176794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146321 : Forces 14 118 14 [1,3,0,10,13,8,12,6,11,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166658
  decide +kernel

theorem step146322 : Forces 14 118 14 [1,3,0,10,0,8,12,6,11,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step106853 : Forces 14 118 13 [1,3,0,10,0,8,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step146319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146320⟩, True.intro⟩, step146321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106854 : Forces 14 118 13 [1,3,0,10,0,8,0,6,11,12,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step61732 : Forces 14 118 12 [1,3,0,10,0,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step106850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106851⟩, True.intro⟩, step106852⟩, True.intro⟩, step106853⟩, True.intro⟩, True.intro⟩, step106854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106855 : Forces 14 118 13 [1,3,0,10,0,8,0,6,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step106856 : Forces 14 118 13 [1,3,12,10,0,8,0,6,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step106857 : Forces 14 118 13 [1,3,0,10,12,8,0,6,0,11,9,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step106858 : Forces 14 118 13 [1,3,0,10,0,8,12,6,0,11,9,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step106859 : Forces 14 118 13 [1,3,0,10,0,8,0,6,12,11,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step61733 : Forces 14 118 12 [1,3,0,10,0,8,0,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step106855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106856⟩, True.intro⟩, step106857⟩, True.intro⟩, step106858⟩, True.intro⟩, step106859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32654 : Forces 14 118 11 [1,3,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step61728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61729⟩, True.intro⟩, step61730⟩, True.intro⟩, step61731⟩, True.intro⟩, step61732⟩, step61733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61734 : Forces 14 118 12 [1,3,0,0,10,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step61735 : Forces 14 118 12 [1,3,11,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step106860 : Forces 14 118 13 [1,3,0,11,10,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106861 : Forces 14 118 13 [1,3,12,11,10,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step106862 : Forces 14 118 13 [1,3,0,11,10,8,12,6,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106863 : Forces 14 118 13 [1,3,0,11,10,8,0,6,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step106864 : Forces 14 118 13 [1,3,0,11,10,8,0,6,0,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step61736 : Forces 14 118 12 [1,3,0,11,10,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step106860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106862⟩, True.intro⟩, step106863⟩, step106864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106865 : Forces 14 118 13 [1,3,0,0,10,8,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb65a50292712930f34518828c2),(2,p 0x6d5292812938d24418820c2),(2,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step106866 : Forces 14 118 13 [1,3,12,0,10,8,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step146323 : Forces 14 118 14 [1,3,0,12,10,8,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step146324 : Forces 14 118 14 [1,3,13,12,10,8,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146325 : Forces 14 118 14 [1,3,0,12,10,8,11,6,13,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step146326 : Forces 14 118 14 [1,3,0,12,10,8,11,6,0,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step106867 : Forces 14 118 13 [1,3,0,12,10,8,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step146323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146325⟩, step146326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106868 : Forces 14 118 13 [1,3,0,0,10,8,11,6,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step106869 : Forces 14 118 13 [1,3,0,0,10,8,11,6,0,12,9,5,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step61737 : Forces 14 118 12 [1,3,0,0,10,8,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step106865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106866⟩, step106867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106868⟩, step106869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106870 : Forces 14 118 13 [1,3,0,0,10,8,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step106871 : Forces 14 118 13 [1,3,12,0,10,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step146327 : Forces 14 118 14 [1,3,0,12,10,8,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146328 : Forces 14 118 14 [1,3,13,12,10,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146329 : Forces 14 118 14 [1,3,0,12,10,8,13,6,11,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step146330 : Forces 14 118 14 [1,3,0,12,10,8,0,6,11,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step106872 : Forces 14 118 13 [1,3,0,12,10,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step146327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146329⟩, True.intro⟩, True.intro⟩, step146330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106873 : Forces 14 118 13 [1,3,0,0,10,8,12,6,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106874 : Forces 14 118 13 [1,3,0,0,10,8,0,6,11,12,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step61738 : Forces 14 118 12 [1,3,0,0,10,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step106870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106871⟩, step106872⟩, True.intro⟩, True.intro⟩, step106873⟩, True.intro⟩, True.intro⟩, step106874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106875 : Forces 14 118 13 [1,3,0,0,10,8,0,6,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step106876 : Forces 14 118 13 [1,3,12,0,10,8,0,6,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step146331 : Forces 14 118 14 [1,3,0,12,10,8,0,6,0,11,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146332 : Forces 14 118 14 [1,3,13,12,10,8,0,6,0,11,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146333 : Forces 14 118 14 [1,3,0,12,10,8,13,6,0,11,9,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step146334 : Forces 14 118 14 [1,3,0,12,10,8,0,6,13,11,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step106877 : Forces 14 118 13 [1,3,0,12,10,8,0,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step146331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146333⟩, True.intro⟩, step146334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106878 : Forces 14 118 13 [1,3,0,0,10,8,12,6,0,11,9,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step106879 : Forces 14 118 13 [1,3,0,0,10,8,0,6,12,11,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step61739 : Forces 14 118 12 [1,3,0,0,10,8,0,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step106875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106876⟩, step106877⟩, True.intro⟩, True.intro⟩, step106878⟩, True.intro⟩, step106879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32655 : Forces 14 118 11 [1,3,0,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step61734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61735⟩, step61736⟩, True.intro⟩, True.intro⟩, step61737⟩, True.intro⟩, step61738⟩, step61739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32656 : Forces 14 118 11 [1,3,0,0,0,8,10,6,0,0,9,5,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step32657 : Forces 14 118 11 [1,3,0,0,0,8,0,6,10,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step61740 : Forces 14 118 12 [1,3,0,0,0,8,0,6,0,10,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f34518828c2),(2,p 0x1529282641cc3cd24418820c2),(2,p 0x1325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step61741 : Forces 14 118 12 [1,3,11,0,0,8,0,6,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step106880 : Forces 14 118 13 [1,3,0,11,0,8,0,6,0,10,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step106881 : Forces 14 118 13 [1,3,12,11,0,8,0,6,0,10,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step146335 : Forces 14 118 14 [1,3,0,11,12,8,0,6,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146336 : Forces 14 118 14 [1,3,13,11,12,8,0,6,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146337 : Forces 14 118 14 [1,3,0,11,12,8,13,6,0,10,9,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step146338 : Forces 14 118 14 [1,3,0,11,12,8,0,6,13,10,9,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step106882 : Forces 14 118 13 [1,3,0,11,12,8,0,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step146335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146337⟩, True.intro⟩, step146338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106883 : Forces 14 118 13 [1,3,0,11,0,8,12,6,0,10,9,5,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step106884 : Forces 14 118 13 [1,3,0,11,0,8,0,6,12,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step61742 : Forces 14 118 12 [1,3,0,11,0,8,0,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step106880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106881⟩, True.intro⟩, step106882⟩, True.intro⟩, step106883⟩, True.intro⟩, step106884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61743 : Forces 14 118 12 [1,3,0,0,11,8,0,6,0,10,9,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step61744 : Forces 14 118 12 [1,3,0,0,0,8,11,6,0,10,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step61745 : Forces 14 118 12 [1,3,0,0,0,8,0,6,11,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step32658 : Forces 14 118 11 [1,3,0,0,0,8,0,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step61740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61741⟩, step61742⟩, step61743⟩, True.intro⟩, step61744⟩, True.intro⟩, step61745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17503 : Forces 14 118 10 [1,3,0,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32653⟩, step32654⟩, step32655⟩, True.intro⟩, step32656⟩, True.intro⟩, step32657⟩, step32658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17504 : Forces 14 118 10 [1,3,0,0,0,0,8,6,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step17505 : Forces 14 118 10 [1,3,9,0,0,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x175494a46962108)] ?_
  decide +kernel

theorem step32659 : Forces 14 118 11 [1,3,0,9,0,0,8,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step32660 : Forces 14 118 11 [1,3,10,9,0,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step61746 : Forces 14 118 12 [1,3,0,9,10,0,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step61747 : Forces 14 118 12 [1,3,11,9,10,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step61748 : Forces 14 118 12 [1,3,0,9,10,11,8,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step106885 : Forces 14 118 13 [1,3,0,9,10,0,8,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step106886 : Forces 14 118 13 [1,3,12,9,10,0,8,6,11,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step146339 : Forces 14 118 14 [1,3,0,9,10,12,8,6,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146340 : Forces 14 118 14 [1,3,13,9,10,12,8,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step146341 : Forces 14 118 14 [1,3,0,9,10,12,8,6,11,13,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step146342 : Forces 14 118 14 [1,3,0,9,10,12,8,6,11,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106887 : Forces 14 118 13 [1,3,0,9,10,12,8,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step146339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146341⟩, step146342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146343 : Forces 14 118 14 [1,3,0,9,10,0,8,6,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146344 : Forces 14 118 14 [1,3,13,9,10,0,8,6,11,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step146345 : Forces 14 118 14 [1,3,0,9,10,13,8,6,11,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step146346 : Forces 14 118 14 [1,3,0,9,10,0,8,6,11,12,13,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step106888 : Forces 14 118 13 [1,3,0,9,10,0,8,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step146343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146344⟩, True.intro⟩, True.intro⟩, step146345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106889 : Forces 14 118 13 [1,3,0,9,10,0,8,6,11,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61749 : Forces 14 118 12 [1,3,0,9,10,0,8,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step106885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106886⟩, True.intro⟩, True.intro⟩, step106887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106888⟩, step106889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106890 : Forces 14 118 13 [1,3,0,9,10,0,8,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106891 : Forces 14 118 13 [1,3,12,9,10,0,8,6,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step146347 : Forces 14 118 14 [1,3,0,9,10,12,8,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146348 : Forces 14 118 14 [1,3,13,9,10,12,8,6,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step146349 : Forces 14 118 14 [1,3,0,9,10,12,8,6,13,11,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step146350 : Forces 14 118 14 [1,3,0,9,10,12,8,6,0,11,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106892 : Forces 14 118 13 [1,3,0,9,10,12,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step146347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146349⟩, True.intro⟩, step146350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146351 : Forces 14 118 14 [1,3,0,9,10,0,8,6,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146352 : Forces 14 118 14 [1,3,13,9,10,0,8,6,12,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step146353 : Forces 14 118 14 [1,3,0,9,10,13,8,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step146354 : Forces 14 118 14 [1,3,0,9,10,0,8,6,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106893 : Forces 14 118 13 [1,3,0,9,10,0,8,6,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step146351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146352⟩, True.intro⟩, True.intro⟩, step146353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106894 : Forces 14 118 13 [1,3,0,9,10,0,8,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61750 : Forces 14 118 12 [1,3,0,9,10,0,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106891⟩, True.intro⟩, True.intro⟩, step106892⟩, True.intro⟩, True.intro⟩, step106893⟩, True.intro⟩, step106894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106895 : Forces 14 118 13 [1,3,0,9,10,0,8,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106896 : Forces 14 118 13 [1,3,12,9,10,0,8,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146355 : Forces 14 118 14 [1,3,0,9,10,12,8,6,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step146356 : Forces 14 118 14 [1,3,13,9,10,12,8,6,0,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146357 : Forces 14 118 14 [1,3,0,9,10,12,8,6,13,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step146358 : Forces 14 118 14 [1,3,0,9,10,12,8,6,0,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step106897 : Forces 14 118 13 [1,3,0,9,10,12,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step146355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146357⟩, step146358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106898 : Forces 14 118 13 [1,3,0,9,10,0,8,6,12,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step146359 : Forces 14 118 14 [1,3,0,9,10,0,8,6,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146360 : Forces 14 118 14 [1,3,13,9,10,0,8,6,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146361 : Forces 14 118 14 [1,3,0,9,10,13,8,6,0,12,11,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step146362 : Forces 14 118 14 [1,3,0,9,10,0,8,6,13,12,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step106899 : Forces 14 118 13 [1,3,0,9,10,0,8,6,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step146359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146360⟩, True.intro⟩, True.intro⟩, step146361⟩, True.intro⟩, True.intro⟩, step146362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61751 : Forces 14 118 12 [1,3,0,9,10,0,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step106895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106896⟩, True.intro⟩, True.intro⟩, step106897⟩, True.intro⟩, True.intro⟩, step106898⟩, step106899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32661 : Forces 14 118 11 [1,3,0,9,10,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61747⟩, True.intro⟩, True.intro⟩, step61748⟩, True.intro⟩, True.intro⟩, step61749⟩, step61750⟩, step61751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61752 : Forces 14 118 12 [1,3,0,9,0,10,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step61753 : Forces 14 118 12 [1,3,11,9,0,10,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step106900 : Forces 14 118 13 [1,3,0,9,11,10,8,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step106901 : Forces 14 118 13 [1,3,12,9,11,10,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step106902 : Forces 14 118 13 [1,3,0,9,11,10,8,6,12,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step146363 : Forces 14 118 14 [1,3,0,9,11,10,8,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146364 : Forces 14 118 14 [1,3,13,9,11,10,8,6,0,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step146365 : Forces 14 118 14 [1,3,0,9,11,10,8,6,13,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step146366 : Forces 14 118 14 [1,3,0,9,11,10,8,6,0,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106903 : Forces 14 118 13 [1,3,0,9,11,10,8,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step146363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146365⟩, True.intro⟩, step146366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146367 : Forces 14 118 14 [1,3,0,9,11,10,8,6,0,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step146368 : Forces 14 118 14 [1,3,13,9,11,10,8,6,0,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146369 : Forces 14 118 14 [1,3,0,9,11,10,8,6,13,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step146370 : Forces 14 118 14 [1,3,0,9,11,10,8,6,0,13,12,5,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step106904 : Forces 14 118 13 [1,3,0,9,11,10,8,6,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step146367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146369⟩, step146370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61754 : Forces 14 118 12 [1,3,0,9,11,10,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step106900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106902⟩, step106903⟩, step106904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106905 : Forces 14 118 13 [1,3,0,9,0,10,8,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step106906 : Forces 14 118 13 [1,3,12,9,0,10,8,6,11,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step146371 : Forces 14 118 14 [1,3,0,9,12,10,8,6,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146372 : Forces 14 118 14 [1,3,13,9,12,10,8,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step146373 : Forces 14 118 14 [1,3,0,9,12,10,8,6,11,13,0,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step146374 : Forces 14 118 14 [1,3,0,9,12,10,8,6,11,0,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step106907 : Forces 14 118 13 [1,3,0,9,12,10,8,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step146371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146373⟩, step146374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146375 : Forces 14 118 14 [1,3,0,9,0,10,8,6,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146376 : Forces 14 118 14 [1,3,13,9,0,10,8,6,11,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step146377 : Forces 14 118 14 [1,3,0,9,13,10,8,6,11,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step146378 : Forces 14 118 14 [1,3,0,9,0,10,8,6,11,12,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step106908 : Forces 14 118 13 [1,3,0,9,0,10,8,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step146375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146376⟩, True.intro⟩, step146377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106909 : Forces 14 118 13 [1,3,0,9,0,10,8,6,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61755 : Forces 14 118 12 [1,3,0,9,0,10,8,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step106905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106906⟩, True.intro⟩, step106907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106908⟩, step106909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106910 : Forces 14 118 13 [1,3,0,9,0,10,8,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106911 : Forces 14 118 13 [1,3,12,9,0,10,8,6,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step146379 : Forces 14 118 14 [1,3,0,9,12,10,8,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146380 : Forces 14 118 14 [1,3,13,9,12,10,8,6,0,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step146381 : Forces 14 118 14 [1,3,0,9,12,10,8,6,13,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step146382 : Forces 14 118 14 [1,3,0,9,12,10,8,6,0,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step106912 : Forces 14 118 13 [1,3,0,9,12,10,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step146379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146381⟩, True.intro⟩, step146382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106913 : Forces 14 118 13 [1,3,0,9,0,10,8,6,12,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step146383 : Forces 14 118 14 [1,3,0,9,0,10,8,6,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step146384 : Forces 14 118 14 [1,3,13,9,0,10,8,6,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146385 : Forces 14 118 14 [1,3,0,9,13,10,8,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step146386 : Forces 14 118 14 [1,3,0,9,0,10,8,6,13,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step106914 : Forces 14 118 13 [1,3,0,9,0,10,8,6,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step146383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146384⟩, True.intro⟩, step146385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61756 : Forces 14 118 12 [1,3,0,9,0,10,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106911⟩, True.intro⟩, step106912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106913⟩, True.intro⟩, step106914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61757 : Forces 14 118 12 [1,3,0,9,0,10,8,6,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32662 : Forces 14 118 11 [1,3,0,9,0,10,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61753⟩, True.intro⟩, step61754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61755⟩, step61756⟩, step61757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61758 : Forces 14 118 12 [1,3,0,9,0,0,8,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step61759 : Forces 14 118 12 [1,3,11,9,0,0,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step106915 : Forces 14 118 13 [1,3,0,9,11,0,8,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step106916 : Forces 14 118 13 [1,3,12,9,11,0,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step106917 : Forces 14 118 13 [1,3,0,9,11,12,8,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step146387 : Forces 14 118 14 [1,3,0,9,11,0,8,6,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146388 : Forces 14 118 14 [1,3,13,9,11,0,8,6,10,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step146389 : Forces 14 118 14 [1,3,0,9,11,13,8,6,10,12,0,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step146390 : Forces 14 118 14 [1,3,0,9,11,0,8,6,10,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106918 : Forces 14 118 13 [1,3,0,9,11,0,8,6,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step146387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146388⟩, True.intro⟩, True.intro⟩, step146389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146391 : Forces 14 118 14 [1,3,0,9,11,0,8,6,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146392 : Forces 14 118 14 [1,3,13,9,11,0,8,6,10,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146393 : Forces 14 118 14 [1,3,0,9,11,13,8,6,10,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step146394 : Forces 14 118 14 [1,3,0,9,11,0,8,6,10,13,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step106919 : Forces 14 118 13 [1,3,0,9,11,0,8,6,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step146391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146392⟩, True.intro⟩, True.intro⟩, step146393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61760 : Forces 14 118 12 [1,3,0,9,11,0,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106916⟩, True.intro⟩, True.intro⟩, step106917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106918⟩, step106919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106920 : Forces 14 118 13 [1,3,0,9,0,11,8,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step106921 : Forces 14 118 13 [1,3,12,9,0,11,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step146395 : Forces 14 118 14 [1,3,0,9,12,11,8,6,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146396 : Forces 14 118 14 [1,3,13,9,12,11,8,6,10,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step146397 : Forces 14 118 14 [1,3,0,9,12,11,8,6,10,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step176797 : Forces 14 118 16 [1,3,0,9,12,11,8,6,10,0,13,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176798 : Forces 14 118 16 [1,3,15,9,12,11,8,6,10,0,13,5,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step176799 : Forces 14 118 16 [1,3,0,9,12,11,8,6,10,15,13,5,2] [] Required := by
  refine collision 5 9 9 13 35 ?_
  decide +kernel

theorem step166659 : Forces 14 118 15 [1,3,0,9,12,11,8,6,10,0,13,5,2] [] Required := by
  refine splitGap ?_ step176797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146398 : Forces 14 118 14 [1,3,0,9,12,11,8,6,10,0,13,5,2] [] Required := by
  refine advance 6 8 ?_ step166659
  decide +kernel

theorem step106922 : Forces 14 118 13 [1,3,0,9,12,11,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step146395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146397⟩, step146398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146399 : Forces 14 118 14 [1,3,0,9,0,11,8,6,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146400 : Forces 14 118 14 [1,3,13,9,0,11,8,6,10,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step146401 : Forces 14 118 14 [1,3,0,9,13,11,8,6,10,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step146402 : Forces 14 118 14 [1,3,0,9,0,11,8,6,10,12,13,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step106923 : Forces 14 118 13 [1,3,0,9,0,11,8,6,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step146399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146400⟩, True.intro⟩, step146401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106924 : Forces 14 118 13 [1,3,0,9,0,11,8,6,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61761 : Forces 14 118 12 [1,3,0,9,0,11,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106921⟩, True.intro⟩, step106922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106923⟩, step106924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106925 : Forces 14 118 13 [1,3,0,9,0,0,8,6,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step106926 : Forces 14 118 13 [1,3,12,9,0,0,8,6,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step106927 : Forces 14 118 13 [1,3,0,9,12,0,8,6,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step146403 : Forces 14 118 14 [1,3,0,9,0,12,8,6,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146404 : Forces 14 118 14 [1,3,13,9,0,12,8,6,10,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step176800 : Forces 14 118 16 [1,3,0,9,13,12,8,6,10,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step176801 : Forces 14 118 16 [1,3,15,9,13,12,8,6,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step176802 : Forces 14 118 16 [1,3,0,9,13,12,8,6,10,11,15,5,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step166660 : Forces 14 118 15 [1,3,0,9,13,12,8,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step176800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146405 : Forces 14 118 14 [1,3,0,9,13,12,8,6,10,11,0,5,2] [] Required := by
  refine advance 6 8 ?_ step166660
  decide +kernel

theorem step146406 : Forces 14 118 14 [1,3,0,9,0,12,8,6,10,11,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106928 : Forces 14 118 13 [1,3,0,9,0,12,8,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step146403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146404⟩, True.intro⟩, step146405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106929 : Forces 14 118 13 [1,3,0,9,0,0,8,6,10,11,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step61762 : Forces 14 118 12 [1,3,0,9,0,0,8,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step106925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106926⟩, True.intro⟩, step106927⟩, step106928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61763 : Forces 14 118 12 [1,3,0,9,0,0,8,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32663 : Forces 14 118 11 [1,3,0,9,0,0,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61759⟩, True.intro⟩, step61760⟩, step61761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61762⟩, step61763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61764 : Forces 14 118 12 [1,3,0,9,0,0,8,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step61765 : Forces 14 118 12 [1,3,11,9,0,0,8,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step106930 : Forces 14 118 13 [1,3,0,9,11,0,8,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106931 : Forces 14 118 13 [1,3,12,9,11,0,8,6,0,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step106932 : Forces 14 118 13 [1,3,0,9,11,12,8,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step146407 : Forces 14 118 14 [1,3,0,9,11,0,8,6,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146408 : Forces 14 118 14 [1,3,13,9,11,0,8,6,12,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step176803 : Forces 14 118 16 [1,3,0,9,11,13,8,6,12,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step176804 : Forces 14 118 16 [1,3,15,9,11,13,8,6,12,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step176805 : Forces 14 118 16 [1,3,0,9,11,13,8,6,12,10,15,5,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step166661 : Forces 14 118 15 [1,3,0,9,11,13,8,6,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step176803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146409 : Forces 14 118 14 [1,3,0,9,11,13,8,6,12,10,0,5,2] [] Required := by
  refine advance 6 8 ?_ step166661
  decide +kernel

theorem step146410 : Forces 14 118 14 [1,3,0,9,11,0,8,6,12,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106933 : Forces 14 118 13 [1,3,0,9,11,0,8,6,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step146407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146408⟩, True.intro⟩, True.intro⟩, step146409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146411 : Forces 14 118 14 [1,3,0,9,11,0,8,6,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146412 : Forces 14 118 14 [1,3,13,9,11,0,8,6,0,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146413 : Forces 14 118 14 [1,3,0,9,11,13,8,6,0,10,12,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step146414 : Forces 14 118 14 [1,3,0,9,11,0,8,6,13,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step106934 : Forces 14 118 13 [1,3,0,9,11,0,8,6,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step146411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146412⟩, True.intro⟩, True.intro⟩, step146413⟩, True.intro⟩, True.intro⟩, step146414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61766 : Forces 14 118 12 [1,3,0,9,11,0,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106931⟩, True.intro⟩, True.intro⟩, step106932⟩, True.intro⟩, True.intro⟩, step106933⟩, True.intro⟩, step106934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106935 : Forces 14 118 13 [1,3,0,9,0,11,8,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106936 : Forces 14 118 13 [1,3,12,9,0,11,8,6,0,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step146415 : Forces 14 118 14 [1,3,0,9,12,11,8,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146416 : Forces 14 118 14 [1,3,13,9,12,11,8,6,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step146417 : Forces 14 118 14 [1,3,0,9,12,11,8,6,13,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step146418 : Forces 14 118 14 [1,3,0,9,12,11,8,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step106937 : Forces 14 118 13 [1,3,0,9,12,11,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step146415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146417⟩, True.intro⟩, step146418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146419 : Forces 14 118 14 [1,3,0,9,0,11,8,6,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146420 : Forces 14 118 14 [1,3,13,9,0,11,8,6,12,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step146421 : Forces 14 118 14 [1,3,0,9,13,11,8,6,12,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step146422 : Forces 14 118 14 [1,3,0,9,0,11,8,6,12,10,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106938 : Forces 14 118 13 [1,3,0,9,0,11,8,6,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step146419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146420⟩, True.intro⟩, step146421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106939 : Forces 14 118 13 [1,3,0,9,0,11,8,6,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61767 : Forces 14 118 12 [1,3,0,9,0,11,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106936⟩, True.intro⟩, step106937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106938⟩, True.intro⟩, step106939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106940 : Forces 14 118 13 [1,3,0,9,0,0,8,6,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step106941 : Forces 14 118 13 [1,3,12,9,0,0,8,6,11,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step106942 : Forces 14 118 13 [1,3,0,9,12,0,8,6,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step146423 : Forces 14 118 14 [1,3,0,9,0,12,8,6,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146424 : Forces 14 118 14 [1,3,13,9,0,12,8,6,11,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step146425 : Forces 14 118 14 [1,3,0,9,13,12,8,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step146426 : Forces 14 118 14 [1,3,0,9,0,12,8,6,11,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106943 : Forces 14 118 13 [1,3,0,9,0,12,8,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step146423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146424⟩, True.intro⟩, step146425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106944 : Forces 14 118 13 [1,3,0,9,0,0,8,6,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61768 : Forces 14 118 12 [1,3,0,9,0,0,8,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step106940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106941⟩, True.intro⟩, step106942⟩, step106943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106945 : Forces 14 118 13 [1,3,0,9,0,0,8,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step106946 : Forces 14 118 13 [1,3,12,9,0,0,8,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step106947 : Forces 14 118 13 [1,3,0,9,12,0,8,6,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step106948 : Forces 14 118 13 [1,3,0,9,0,12,8,6,0,10,11,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step106949 : Forces 14 118 13 [1,3,0,9,0,0,8,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61769 : Forces 14 118 12 [1,3,0,9,0,0,8,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step106945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106946⟩, True.intro⟩, step106947⟩, step106948⟩, True.intro⟩, True.intro⟩, step106949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32664 : Forces 14 118 11 [1,3,0,9,0,0,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61765⟩, True.intro⟩, step61766⟩, step61767⟩, True.intro⟩, True.intro⟩, step61768⟩, True.intro⟩, step61769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61770 : Forces 14 118 12 [1,3,0,9,0,0,8,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step61771 : Forces 14 118 12 [1,3,11,9,0,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step106950 : Forces 14 118 13 [1,3,0,9,11,0,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106951 : Forces 14 118 13 [1,3,12,9,11,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step106952 : Forces 14 118 13 [1,3,0,9,11,12,8,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step146427 : Forces 14 118 14 [1,3,0,9,11,0,8,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146428 : Forces 14 118 14 [1,3,13,9,11,0,8,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182662 : Forces 14 118 17 [1,3,0,9,11,13,8,6,12,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182663 : Forces 14 118 17 [1,3,16,9,11,13,8,6,12,0,10,5,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step182664 : Forces 14 118 17 [1,3,0,9,11,13,8,6,12,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step176806 : Forces 14 118 16 [1,3,0,9,11,13,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step182662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166662 : Forces 14 118 15 [1,3,0,9,11,13,8,6,12,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176806
  decide +kernel

theorem step146429 : Forces 14 118 14 [1,3,0,9,11,13,8,6,12,0,10,5,2] [] Required := by
  refine advance 6 8 ?_ step166662
  decide +kernel

theorem step146430 : Forces 14 118 14 [1,3,0,9,11,0,8,6,12,13,10,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step106953 : Forces 14 118 13 [1,3,0,9,11,0,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step146427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146428⟩, True.intro⟩, True.intro⟩, step146429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146431 : Forces 14 118 14 [1,3,0,9,11,0,8,6,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146432 : Forces 14 118 14 [1,3,13,9,11,0,8,6,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step146433 : Forces 14 118 14 [1,3,0,9,11,13,8,6,0,12,10,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step146434 : Forces 14 118 14 [1,3,0,9,11,0,8,6,13,12,10,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step106954 : Forces 14 118 13 [1,3,0,9,11,0,8,6,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step146431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146432⟩, True.intro⟩, True.intro⟩, step146433⟩, True.intro⟩, True.intro⟩, step146434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61772 : Forces 14 118 12 [1,3,0,9,11,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step106950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106951⟩, True.intro⟩, True.intro⟩, step106952⟩, True.intro⟩, True.intro⟩, step106953⟩, step106954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106955 : Forces 14 118 13 [1,3,0,9,0,11,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106956 : Forces 14 118 13 [1,3,12,9,0,11,8,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step146435 : Forces 14 118 14 [1,3,0,9,12,11,8,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step146436 : Forces 14 118 14 [1,3,13,9,12,11,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step146437 : Forces 14 118 14 [1,3,0,9,12,11,8,6,13,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step146438 : Forces 14 118 14 [1,3,0,9,12,11,8,6,0,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step106957 : Forces 14 118 13 [1,3,0,9,12,11,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step146435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146437⟩, step146438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146439 : Forces 14 118 14 [1,3,0,9,0,11,8,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step146440 : Forces 14 118 14 [1,3,13,9,0,11,8,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182665 : Forces 14 118 17 [1,3,0,9,13,11,8,6,12,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182666 : Forces 14 118 17 [1,3,16,9,13,11,8,6,12,0,10,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step182667 : Forces 14 118 17 [1,3,0,9,13,11,8,6,12,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step176807 : Forces 14 118 16 [1,3,0,9,13,11,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step182665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166663 : Forces 14 118 15 [1,3,0,9,13,11,8,6,12,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176807
  decide +kernel

theorem step146441 : Forces 14 118 14 [1,3,0,9,13,11,8,6,12,0,10,5,2] [] Required := by
  refine advance 6 8 ?_ step166663
  decide +kernel

theorem step146442 : Forces 14 118 14 [1,3,0,9,0,11,8,6,12,13,10,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step106958 : Forces 14 118 13 [1,3,0,9,0,11,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step146439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146440⟩, True.intro⟩, step146441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146443 : Forces 14 118 14 [1,3,0,9,0,11,8,6,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step146444 : Forces 14 118 14 [1,3,13,9,0,11,8,6,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step146445 : Forces 14 118 14 [1,3,0,9,13,11,8,6,0,12,10,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step146446 : Forces 14 118 14 [1,3,0,9,0,11,8,6,13,12,10,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step106959 : Forces 14 118 13 [1,3,0,9,0,11,8,6,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step146443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146444⟩, True.intro⟩, step146445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61773 : Forces 14 118 12 [1,3,0,9,0,11,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step106955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106956⟩, True.intro⟩, step106957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106958⟩, step106959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61774 : Forces 14 118 12 [1,3,0,9,0,0,8,6,11,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step106960 : Forces 14 118 13 [1,3,0,9,0,0,8,6,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step106961 : Forces 14 118 13 [1,3,12,9,0,0,8,6,0,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step106962 : Forces 14 118 13 [1,3,0,9,12,0,8,6,0,11,10,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step106963 : Forces 14 118 13 [1,3,0,9,0,12,8,6,0,11,10,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step106964 : Forces 14 118 13 [1,3,0,9,0,0,8,6,12,11,10,5,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step61775 : Forces 14 118 12 [1,3,0,9,0,0,8,6,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step106960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106961⟩, True.intro⟩, step106962⟩, step106963⟩, True.intro⟩, True.intro⟩, step106964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32665 : Forces 14 118 11 [1,3,0,9,0,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step61770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61771⟩, True.intro⟩, step61772⟩, step61773⟩, True.intro⟩, True.intro⟩, step61774⟩, step61775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17506 : Forces 14 118 10 [1,3,0,9,0,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32660⟩, True.intro⟩, step32661⟩, step32662⟩, True.intro⟩, True.intro⟩, step32663⟩, step32664⟩, step32665⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
