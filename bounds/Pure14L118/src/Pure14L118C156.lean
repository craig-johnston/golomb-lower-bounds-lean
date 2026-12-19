import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13697 : Forces 14 118 10 [1,6,0,0,0,0,8,0,0,4,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step26508 : Forces 14 118 11 [1,6,9,0,0,0,8,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step26509 : Forces 14 118 11 [1,6,9,10,0,0,8,0,0,4,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8caa520e44f18a40a51852882942)] ?_
  decide +kernel

theorem step48965 : Forces 14 118 12 [1,6,9,0,10,0,8,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step48966 : Forces 14 118 12 [1,6,9,11,10,0,8,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step87050 : Forces 14 118 13 [1,6,9,0,10,11,8,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step87051 : Forces 14 118 13 [1,6,9,12,10,11,8,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step132982 : Forces 14 118 14 [1,6,9,0,10,11,8,12,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132983 : Forces 14 118 14 [1,6,9,13,10,11,8,12,0,4,0,2,3] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step132984 : Forces 14 118 14 [1,6,9,0,10,11,8,12,13,4,0,2,3] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step132985 : Forces 14 118 14 [1,6,9,0,10,11,8,12,0,4,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step87052 : Forces 14 118 13 [1,6,9,0,10,11,8,12,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132984⟩, True.intro⟩, step132985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87053 : Forces 14 118 13 [1,6,9,0,10,11,8,0,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87054 : Forces 14 118 13 [1,6,9,0,10,11,8,0,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 13 21 ?_
  decide +kernel

theorem step48967 : Forces 14 118 12 [1,6,9,0,10,11,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87052⟩, step87053⟩, True.intro⟩, step87054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87055 : Forces 14 118 13 [1,6,9,0,10,0,8,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step87056 : Forces 14 118 13 [1,6,9,12,10,0,8,11,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1111,p 0x366ad454a4a0524e4483143188),(556,p 0x1b356a2a5250292722318a)] ?_
  decide +kernel

theorem step132986 : Forces 14 118 14 [1,6,9,0,10,12,8,11,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132987 : Forces 14 118 14 [1,6,9,13,10,12,8,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step132988 : Forces 14 118 14 [1,6,9,0,10,12,8,11,13,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a468a41852082902)] ?_
  decide +kernel

theorem step132989 : Forces 14 118 14 [1,6,9,0,10,12,8,11,0,4,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step87057 : Forces 14 118 13 [1,6,9,0,10,12,8,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132988⟩, True.intro⟩, step132989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87058 : Forces 14 118 13 [1,6,9,0,10,0,8,11,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87059 : Forces 14 118 13 [1,6,9,0,10,0,8,11,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step48968 : Forces 14 118 12 [1,6,9,0,10,0,8,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87056⟩, True.intro⟩, step87057⟩, True.intro⟩, True.intro⟩, step87058⟩, True.intro⟩, step87059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48969 : Forces 14 118 12 [1,6,9,0,10,0,8,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48970 : Forces 14 118 12 [1,6,9,0,10,0,8,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26510 : Forces 14 118 11 [1,6,9,0,10,0,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48966⟩, True.intro⟩, step48967⟩, True.intro⟩, step48968⟩, step48969⟩, True.intro⟩, step48970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48971 : Forces 14 118 12 [1,6,9,0,0,10,8,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step48972 : Forces 14 118 12 [1,6,9,11,0,10,8,0,0,4,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x366ad46d529071483111ca40c51852882942),(454,p 0xd9ab51754941c420c3c62902946),(455,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step87060 : Forces 14 118 13 [1,6,9,0,11,10,8,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step87061 : Forces 14 118 13 [1,6,9,12,11,10,8,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step132990 : Forces 14 118 14 [1,6,9,0,11,10,8,12,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132991 : Forces 14 118 14 [1,6,9,13,11,10,8,12,0,4,0,2,3] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step132992 : Forces 14 118 14 [1,6,9,0,11,10,8,12,13,4,0,2,3] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step132993 : Forces 14 118 14 [1,6,9,0,11,10,8,12,0,4,13,2,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step87062 : Forces 14 118 13 [1,6,9,0,11,10,8,12,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132992⟩, True.intro⟩, step132993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87063 : Forces 14 118 13 [1,6,9,0,11,10,8,0,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87064 : Forces 14 118 13 [1,6,9,0,11,10,8,0,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 13 21 ?_
  decide +kernel

theorem step48973 : Forces 14 118 12 [1,6,9,0,11,10,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87062⟩, step87063⟩, True.intro⟩, step87064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87065 : Forces 14 118 13 [1,6,9,0,0,10,8,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step87066 : Forces 14 118 13 [1,6,9,12,0,10,8,11,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e3c62902946)] ?_
  decide +kernel

theorem step132994 : Forces 14 118 14 [1,6,9,0,12,10,8,11,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132995 : Forces 14 118 14 [1,6,9,13,12,10,8,11,0,4,0,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step160680 : Forces 14 118 15 [1,6,9,0,12,10,8,11,13,4,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160681 : Forces 14 118 15 [1,6,9,14,12,10,8,11,13,4,0,2,3] [] Required := by
  refine collision 3 6 6 10 36 ?_
  decide +kernel

theorem step160682 : Forces 14 118 15 [1,6,9,0,12,10,8,11,13,4,14,2,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step132996 : Forces 14 118 14 [1,6,9,0,12,10,8,11,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step160680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132997 : Forces 14 118 14 [1,6,9,0,12,10,8,11,0,4,13,2,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step87067 : Forces 14 118 13 [1,6,9,0,12,10,8,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132996⟩, True.intro⟩, step132997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87068 : Forces 14 118 13 [1,6,9,0,0,10,8,11,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87069 : Forces 14 118 13 [1,6,9,0,0,10,8,11,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step48974 : Forces 14 118 12 [1,6,9,0,0,10,8,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87066⟩, step87067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87068⟩, True.intro⟩, step87069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48975 : Forces 14 118 12 [1,6,9,0,0,10,8,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48976 : Forces 14 118 12 [1,6,9,0,0,10,8,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26511 : Forces 14 118 11 [1,6,9,0,0,10,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48972⟩, step48973⟩, True.intro⟩, True.intro⟩, step48974⟩, step48975⟩, True.intro⟩, step48976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26512 : Forces 14 118 11 [1,6,9,0,0,0,8,10,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step26513 : Forces 14 118 11 [1,6,9,0,0,0,8,0,10,4,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c9a278a41852082902),(370,p 0x6cd5a86ad254a41c9a268a41842082102)] ?_
  decide +kernel

theorem step26514 : Forces 14 118 11 [1,6,9,0,0,0,8,0,0,4,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13698 : Forces 14 118 10 [1,6,9,0,0,0,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26509⟩, step26510⟩, step26511⟩, True.intro⟩, step26512⟩, step26513⟩, True.intro⟩, step26514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13699 : Forces 14 118 10 [1,6,0,9,0,0,8,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394834518828c2),(1,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step26515 : Forces 14 118 11 [1,6,0,0,9,0,8,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step48977 : Forces 14 118 12 [1,6,10,0,9,0,8,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step48978 : Forces 14 118 12 [1,6,10,11,9,0,8,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step87070 : Forces 14 118 13 [1,6,10,0,9,11,8,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step87071 : Forces 14 118 13 [1,6,10,12,9,11,8,0,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step87072 : Forces 14 118 13 [1,6,10,0,9,11,8,12,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step87073 : Forces 14 118 13 [1,6,10,0,9,11,8,0,12,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step87074 : Forces 14 118 13 [1,6,10,0,9,11,8,0,0,4,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48979 : Forces 14 118 12 [1,6,10,0,9,11,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87072⟩, step87073⟩, True.intro⟩, step87074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87075 : Forces 14 118 13 [1,6,10,0,9,0,8,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step87076 : Forces 14 118 13 [1,6,10,12,9,0,8,11,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1111,p 0x366ad454a4a0524e4483143188),(556,p 0x1b356a2a5250292722318a)] ?_
  decide +kernel

theorem step132998 : Forces 14 118 14 [1,6,10,0,9,12,8,11,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132999 : Forces 14 118 14 [1,6,10,13,9,12,8,11,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step133000 : Forces 14 118 14 [1,6,10,0,9,12,8,11,13,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step133001 : Forces 14 118 14 [1,6,10,0,9,12,8,11,0,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step87077 : Forces 14 118 13 [1,6,10,0,9,12,8,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133000⟩, True.intro⟩, step133001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87078 : Forces 14 118 13 [1,6,10,0,9,0,8,11,12,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step87079 : Forces 14 118 13 [1,6,10,0,9,0,8,11,0,4,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48980 : Forces 14 118 12 [1,6,10,0,9,0,8,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87076⟩, True.intro⟩, step87077⟩, True.intro⟩, True.intro⟩, step87078⟩, True.intro⟩, step87079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48981 : Forces 14 118 12 [1,6,10,0,9,0,8,0,11,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step48982 : Forces 14 118 12 [1,6,10,0,9,0,8,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26516 : Forces 14 118 11 [1,6,10,0,9,0,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48978⟩, True.intro⟩, step48979⟩, True.intro⟩, step48980⟩, step48981⟩, True.intro⟩, step48982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26517 : Forces 14 118 11 [1,6,0,10,9,0,8,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(35,p 0x6cd5a8db66a0e54a314498844718838c2),(249,p 0x6cd5a8daa520e4c8314418834518828c2),(709,p 0x6cd5a8daa520e44831439882c518828c2),(142,p 0x6cd5a8aa6420e447314318824318818c2)] ?_
  decide +kernel

theorem step48983 : Forces 14 118 12 [1,6,0,0,9,10,8,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step48984 : Forces 14 118 12 [1,6,11,0,9,10,8,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step48985 : Forces 14 118 12 [1,6,0,11,9,10,8,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(556,p 0x1b356a36b948389418420a34518828c2),(370,p 0x1b356a36a948388418420a34518828c2),(185,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step48986 : Forces 14 118 12 [1,6,0,0,9,10,8,11,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step48987 : Forces 14 118 12 [1,6,0,0,9,10,8,0,11,4,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692e520e250610828f34518828c2),(172,p 0x366ad435692a520e250610828d2c418820c2)] ?_
  decide +kernel

theorem step48988 : Forces 14 118 12 [1,6,0,0,9,10,8,0,0,4,11,2,3] [] Required := by
  refine priced 10001 [(517,p 0xdae520e250610828f34518828c2),(62,p 0xbaa4a0e210610828f2c518828c2),(27,p 0x5d5250710830d2c518828c2),(418,p 0x5d5250710830d24418820c2),(27,p 0x2e992838d24418820c2),(10,p 0x26990838d1c318818c2),(99,p 0x26990838b1c318818c2),(285,p 0x2699083891c318818c2),(79,p 0x134c841c48e18c4),(10,p 0x1344841c48e18c4),(179,p 0x4c84202108)] ?_
  decide +kernel

theorem step26518 : Forces 14 118 11 [1,6,0,0,9,10,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48984⟩, step48985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48986⟩, step48987⟩, True.intro⟩, step48988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48989 : Forces 14 118 12 [1,6,0,0,9,0,8,10,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step48990 : Forces 14 118 12 [1,6,11,0,9,0,8,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step48991 : Forces 14 118 12 [1,6,0,11,9,0,8,10,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step87080 : Forces 14 118 13 [1,6,0,0,9,11,8,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step87081 : Forces 14 118 13 [1,6,12,0,9,11,8,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step87082 : Forces 14 118 13 [1,6,0,12,9,11,8,10,0,4,0,2,3] [] Required := by
  refine priced 25 [(1,p 0x366ad46ca4a0524e2c518828c2),(1,p 0x366ad464a4a0524e2c518828c2),(1,p 0x366ad464a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step87083 : Forces 14 118 13 [1,6,0,0,9,11,8,10,12,4,0,2,3] [] Required := by
  refine priced 9999 [(227,p 0x6cd5a86ad2356818b38f34518828c2),(682,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step87084 : Forces 14 118 13 [1,6,0,0,9,11,8,10,0,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step48992 : Forces 14 118 12 [1,6,0,0,9,11,8,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87081⟩, step87082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87083⟩, True.intro⟩, step87084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48993 : Forces 14 118 12 [1,6,0,0,9,0,8,10,11,4,0,2,3] [] Required := by
  refine priced 10001 [(185,p 0x366ad435691ab40c59ca92628f34518828c2),(556,p 0x1b356a1ab48b5a0990628f34518828c2),(185,p 0x1b356a1ab48b5a0990628f2c518828c2),(555,p 0x631818c6)] ?_
  decide +kernel

theorem step48994 : Forces 14 118 12 [1,6,0,0,9,0,8,10,0,4,11,2,3] [] Required := by
  refine priced 10000 [(294,p 0xd9a940a49c99062912c518828c2),(882,p 0x5494a088c628b24318818c2),(295,p 0x5494a078c628b24318818c2),(882,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step26519 : Forces 14 118 11 [1,6,0,0,9,0,8,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48990⟩, step48991⟩, True.intro⟩, step48992⟩, True.intro⟩, True.intro⟩, step48993⟩, True.intro⟩, step48994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26520 : Forces 14 118 11 [1,6,0,0,9,0,8,0,10,4,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad254a41c990628f2c518828c2),(555,p 0x6cd5a86ad254a41c990628f2c418820c2)] ?_
  decide +kernel

theorem step26521 : Forces 14 118 11 [1,6,0,0,9,0,8,0,0,4,10,2,3] [] Required := by
  refine priced 10001 [(517,p 0x1b5ca41c990628f34518828c2),(62,p 0x1754941c890628f2c518828c2),(27,p 0x1754941c88e628d2c518828c2),(418,p 0x1754941c88e628d24418820c2),(27,p 0x174c941c78e628d24418820c2),(10,p 0x134c841c78c628d1c318818c2),(99,p 0x134c841c78c628b1c318818c2),(275,p 0x134c841c78c62891c318818c2),(10,p 0x134c841c68c62891c318818c2),(79,p 0x9a6420e34631448e18c4),(10,p 0x26890838631848e18c4),(179,p 0x99084063182108)] ?_
  decide +kernel

theorem step13700 : Forces 14 118 10 [1,6,0,0,9,0,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26516⟩, step26517⟩, True.intro⟩, step26518⟩, True.intro⟩, step26519⟩, step26520⟩, True.intro⟩, step26521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26522 : Forces 14 118 11 [1,6,0,0,0,9,8,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step26523 : Forces 14 118 11 [1,6,10,0,0,9,8,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step26524 : Forces 14 118 11 [1,6,0,10,0,9,8,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8daa520e290622394834518828c2),(223,p 0x6cd5a8daa520e21062239482c418820c2),(444,p 0x6cd5a8aaa4a0e21061e314824418820c2),(222,p 0x6cd5a8aaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step48995 : Forces 14 118 12 [1,6,0,0,10,9,8,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step48996 : Forces 14 118 12 [1,6,11,0,10,9,8,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step48997 : Forces 14 118 12 [1,6,0,11,10,9,8,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(556,p 0x1b356a36b948389418420a34518828c2),(370,p 0x1b356a36a948388418420a34518828c2),(185,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step48998 : Forces 14 118 12 [1,6,0,0,10,9,8,11,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step48999 : Forces 14 118 12 [1,6,0,0,10,9,8,0,11,4,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692e520e250610828f34518828c2),(172,p 0x366ad435692a520e250610828d2c418820c2)] ?_
  decide +kernel

theorem step49000 : Forces 14 118 12 [1,6,0,0,10,9,8,0,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step26525 : Forces 14 118 11 [1,6,0,0,10,9,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48996⟩, step48997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48998⟩, step48999⟩, True.intro⟩, step49000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49001 : Forces 14 118 12 [1,6,0,0,0,9,8,10,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step49002 : Forces 14 118 12 [1,6,11,0,0,9,8,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step49003 : Forces 14 118 12 [1,6,0,11,0,9,8,10,0,4,0,2,3] [] Required := by
  refine priced 10006 [(152,p 0x366ad46cd4a0524e292622414834518828c2),(303,p 0x366ad46ca4a0524e292622394834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step87085 : Forces 14 118 13 [1,6,0,0,11,9,8,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step87086 : Forces 14 118 13 [1,6,12,0,11,9,8,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step133002 : Forces 14 118 14 [1,6,0,12,11,9,8,10,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step133003 : Forces 14 118 14 [1,6,13,12,11,9,8,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step133004 : Forces 14 118 14 [1,6,0,12,11,9,8,10,13,4,0,2,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step133005 : Forces 14 118 14 [1,6,0,12,11,9,8,10,0,4,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step87087 : Forces 14 118 13 [1,6,0,12,11,9,8,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133004⟩, True.intro⟩, step133005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87088 : Forces 14 118 13 [1,6,0,0,11,9,8,10,12,4,0,2,3] [] Required := by
  refine priced 9999 [(227,p 0x6cd5a86ad2356818b38f34518828c2),(682,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step87089 : Forces 14 118 13 [1,6,0,0,11,9,8,10,0,4,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step49004 : Forces 14 118 12 [1,6,0,0,11,9,8,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87086⟩, step87087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87088⟩, True.intro⟩, step87089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49005 : Forces 14 118 12 [1,6,0,0,0,9,8,10,11,4,0,2,3] [] Required := by
  refine priced 10002 [(9,p 0x1b356a1ab48d5a05ace54f34618830c2),(32,p 0x1b356a1ab48c5a05ace54f34618830c2),(21,p 0x1b356a1ab48c5a05ace54f34618828c2),(9,p 0xd9ab50d5a462d044f34618828c2),(31,p 0xd9ab50d5a45ad044f34618828c2),(459,p 0xd9ab50d5a45ad044f34518828c2),(22,p 0x6cd5a86ad244f34518828c2),(9,p 0x6cd5a86ad244d34518828c2),(70,p 0x6cd5a85ad244d2c518828c2),(168,p 0x366ad43cd24418820c2),(69,p 0x366ad43cb24418820c2),(343,p 0x366ad43cb24418818c2),(57,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step49006 : Forces 14 118 12 [1,6,0,0,0,9,8,10,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step26526 : Forces 14 118 11 [1,6,0,0,0,9,8,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49002⟩, step49003⟩, step49004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49005⟩, True.intro⟩, step49006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26527 : Forces 14 118 11 [1,6,0,0,0,9,8,0,10,4,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c4a0c44f34518828c2),(741,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step26528 : Forces 14 118 11 [1,6,0,0,0,9,8,0,0,4,10,2,3] [] Required := by
  refine priced 10002 [(517,p 0x1b5ca41c4a0c44f34518828c2),(62,p 0x1754941c420c44f2c518828c2),(27,p 0x1754941c420c3cd2c518828c2),(418,p 0x1754941c420c3cd24418820c2),(27,p 0xba64a0e3cd24418820c2),(10,p 0x9a6420e34d1c318818c2),(99,p 0x9a6420e34b1c318818c2),(285,p 0x9a6420e3491c318818c2),(79,p 0x4d321071a48e18c4),(10,p 0x4d121071648e18c4),(179,p 0x132108162108)] ?_
  decide +kernel

theorem step13701 : Forces 14 118 10 [1,6,0,0,0,9,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26523⟩, step26524⟩, step26525⟩, True.intro⟩, True.intro⟩, step26526⟩, step26527⟩, True.intro⟩, step26528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26529 : Forces 14 118 11 [1,6,0,0,0,0,8,9,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step26530 : Forces 14 118 11 [1,6,10,0,0,0,8,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step26531 : Forces 14 118 11 [1,6,0,10,0,0,8,9,0,4,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c9a239482c518828c2),(666,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step49007 : Forces 14 118 12 [1,6,0,0,10,0,8,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step49008 : Forces 14 118 12 [1,6,11,0,10,0,8,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step49009 : Forces 14 118 12 [1,6,0,11,10,0,8,9,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step87090 : Forces 14 118 13 [1,6,0,0,10,11,8,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step87091 : Forces 14 118 13 [1,6,12,0,10,11,8,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step133006 : Forces 14 118 14 [1,6,0,12,10,11,8,9,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step133007 : Forces 14 118 14 [1,6,13,12,10,11,8,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step133008 : Forces 14 118 14 [1,6,0,12,10,11,8,9,13,4,0,2,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step133009 : Forces 14 118 14 [1,6,0,12,10,11,8,9,0,4,13,2,3] [] Required := by
  refine collision 3 5 9 13 22 ?_
  decide +kernel

theorem step87092 : Forces 14 118 13 [1,6,0,12,10,11,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133008⟩, True.intro⟩, step133009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87093 : Forces 14 118 13 [1,6,0,0,10,11,8,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step87094 : Forces 14 118 13 [1,6,0,0,10,11,8,9,0,4,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step49010 : Forces 14 118 12 [1,6,0,0,10,11,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87091⟩, step87092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87093⟩, True.intro⟩, step87094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49011 : Forces 14 118 12 [1,6,0,0,10,0,8,9,11,4,0,2,3] [] Required := by
  refine priced 10001 [(185,p 0x366ad435691ab40c59ca92628f34518828c2),(556,p 0x1b356a1ab48b5a0990628f34518828c2),(185,p 0x1b356a1ab48b5a0990628f2c518828c2),(555,p 0x631818c6)] ?_
  decide +kernel

theorem step49012 : Forces 14 118 12 [1,6,0,0,10,0,8,9,0,4,11,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step26532 : Forces 14 118 11 [1,6,0,0,10,0,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49008⟩, step49009⟩, True.intro⟩, step49010⟩, True.intro⟩, True.intro⟩, step49011⟩, True.intro⟩, step49012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49013 : Forces 14 118 12 [1,6,0,0,0,10,8,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step49014 : Forces 14 118 12 [1,6,11,0,0,10,8,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step49015 : Forces 14 118 12 [1,6,0,11,0,10,8,9,0,4,0,2,3] [] Required := by
  refine priced 10006 [(152,p 0x366ad46cd4a0524e292622414834518828c2),(303,p 0x366ad46ca4a0524e292622394834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step87095 : Forces 14 118 13 [1,6,0,0,11,10,8,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step87096 : Forces 14 118 13 [1,6,12,0,11,10,8,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step133010 : Forces 14 118 14 [1,6,0,12,11,10,8,9,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step133011 : Forces 14 118 14 [1,6,13,12,11,10,8,9,0,4,0,2,3] [] Required := by
  refine priced 10003 [(286,p 0x6cd5a8d96940a49c524c),(285,p 0x6cd5a8b94940a49c4a4c),(858,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step133012 : Forces 14 118 14 [1,6,0,12,11,10,8,9,13,4,0,2,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step133013 : Forces 14 118 14 [1,6,0,12,11,10,8,9,0,4,13,2,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step87097 : Forces 14 118 13 [1,6,0,12,11,10,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133012⟩, True.intro⟩, step133013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87098 : Forces 14 118 13 [1,6,0,0,11,10,8,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step87099 : Forces 14 118 13 [1,6,0,0,11,10,8,9,0,4,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step49016 : Forces 14 118 12 [1,6,0,0,11,10,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87096⟩, step87097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87098⟩, True.intro⟩, step87099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49017 : Forces 14 118 12 [1,6,0,0,0,10,8,9,11,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step49018 : Forces 14 118 12 [1,6,0,0,0,10,8,9,0,4,11,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step26533 : Forces 14 118 11 [1,6,0,0,0,10,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49014⟩, step49015⟩, step49016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49017⟩, True.intro⟩, step49018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26534 : Forces 14 118 11 [1,6,0,0,0,0,8,9,10,4,0,2,3] [] Required := by
  refine priced 100 [(1,p 0x366ad4356918b41544f34618830c2),(1,p 0x366ad4356916b41544f34518828c2),(3,p 0x366ad4356916b41344f34518828c2),(1,p 0x1b356a1ab49344f34518828c2),(1,p 0x1b356a1ab49144d2c418820c2),(1,p 0x1b356a16b49144d2c418820c2),(3,p 0xd9ab5113cb24418820c2),(1,p 0xd9ab5113cb24318818c2),(2,p 0x34529418c6)] ?_
  decide +kernel

theorem step26535 : Forces 14 118 11 [1,6,0,0,0,0,8,9,0,4,10,2,3] [] Required := by
  refine priced 4998 [(128,p 0x1b352818939144d2c518828c2),(641,p 0x1529281293913cd24418820c2)] ?_
  decide +kernel

theorem step13702 : Forces 14 118 10 [1,6,0,0,0,0,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26530⟩, step26531⟩, step26532⟩, step26533⟩, True.intro⟩, True.intro⟩, step26534⟩, True.intro⟩, step26535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13703 : Forces 14 118 10 [1,6,0,0,0,0,8,0,9,4,0,2,3] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a9483954cf2c518828c2),(556,p 0xd9ab50d5a4a94839344f2c518828c2),(370,p 0xd9ab50d5a4a9483933cd2c418820c2),(185,p 0x34529418c6),(185,p 0x631818c6)] ?_
  decide +kernel

theorem step13704 : Forces 14 118 10 [1,6,0,0,0,0,8,0,0,4,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x36b94839344f34518828c2),(2,p 0x2aa9283913cd24418820c2),(2,p 0x26990838f3491c318818c2)] ?_
  decide +kernel

theorem step6488 : Forces 14 118 9 [1,6,0,0,0,0,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step13697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13698⟩, step13699⟩, step13700⟩, step13701⟩, True.intro⟩, step13702⟩, step13703⟩, True.intro⟩, step13704⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
