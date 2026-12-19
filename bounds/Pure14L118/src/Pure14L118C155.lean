import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13689 : Forces 14 118 10 [1,6,0,0,0,8,0,0,0,4,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step26480 : Forces 14 118 11 [1,6,9,0,0,8,0,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step26481 : Forces 14 118 11 [1,6,9,10,0,8,0,0,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2aaa641cc3c62902946)] ?_
  decide +kernel

theorem step48905 : Forces 14 118 12 [1,6,9,0,10,8,0,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step48906 : Forces 14 118 12 [1,6,9,11,10,8,0,0,0,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step86990 : Forces 14 118 13 [1,6,9,0,10,8,11,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step86991 : Forces 14 118 13 [1,6,9,12,10,8,11,0,0,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step132954 : Forces 14 118 14 [1,6,9,0,10,8,11,12,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132955 : Forces 14 118 14 [1,6,9,13,10,8,11,12,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step132956 : Forces 14 118 14 [1,6,9,0,10,8,11,12,13,4,0,2,3] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step132957 : Forces 14 118 14 [1,6,9,0,10,8,11,12,0,4,13,2,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step86992 : Forces 14 118 13 [1,6,9,0,10,8,11,12,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132956⟩, True.intro⟩, step132957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86993 : Forces 14 118 13 [1,6,9,0,10,8,11,0,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step86994 : Forces 14 118 13 [1,6,9,0,10,8,11,0,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step48907 : Forces 14 118 12 [1,6,9,0,10,8,11,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86992⟩, step86993⟩, True.intro⟩, step86994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86995 : Forces 14 118 13 [1,6,9,0,10,8,0,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86996 : Forces 14 118 13 [1,6,9,12,10,8,0,11,0,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132958 : Forces 14 118 14 [1,6,9,0,10,8,12,11,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132959 : Forces 14 118 14 [1,6,9,13,10,8,12,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step160668 : Forces 14 118 15 [1,6,9,0,10,8,12,11,13,4,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160669 : Forces 14 118 15 [1,6,9,14,10,8,12,11,13,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step160670 : Forces 14 118 15 [1,6,9,0,10,8,12,11,13,4,14,2,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step132960 : Forces 14 118 14 [1,6,9,0,10,8,12,11,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step160668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132961 : Forces 14 118 14 [1,6,9,0,10,8,12,11,0,4,13,2,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step86997 : Forces 14 118 13 [1,6,9,0,10,8,12,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132960⟩, True.intro⟩, step132961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86998 : Forces 14 118 13 [1,6,9,0,10,8,0,11,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step86999 : Forces 14 118 13 [1,6,9,0,10,8,0,11,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step48908 : Forces 14 118 12 [1,6,9,0,10,8,0,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86996⟩, True.intro⟩, True.intro⟩, step86997⟩, True.intro⟩, step86998⟩, True.intro⟩, step86999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48909 : Forces 14 118 12 [1,6,9,0,10,8,0,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48910 : Forces 14 118 12 [1,6,9,0,10,8,0,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26482 : Forces 14 118 11 [1,6,9,0,10,8,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48906⟩, True.intro⟩, True.intro⟩, step48907⟩, step48908⟩, step48909⟩, True.intro⟩, step48910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48911 : Forces 14 118 12 [1,6,9,0,0,8,10,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step48912 : Forces 14 118 12 [1,6,9,11,0,8,10,0,0,4,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x366ad46d529071483111ca40c51852882942),(454,p 0xd9ab51754941c420c3c62902946),(455,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step87000 : Forces 14 118 13 [1,6,9,0,11,8,10,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step87001 : Forces 14 118 13 [1,6,9,12,11,8,10,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(376,p 0x1b356a36b948389418420a),(422,p 0x1b356a32a948389418420a),(94,p 0xd9ab5174c941c420c),(235,p 0xd98b5154c941c420c),(141,p 0xd96b5154c841c420c),(47,p 0xd5ac9a6420e),(93,p 0x356b264210),(47,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step132962 : Forces 14 118 14 [1,6,9,0,11,8,10,12,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132963 : Forces 14 118 14 [1,6,9,13,11,8,10,12,0,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step132964 : Forces 14 118 14 [1,6,9,0,11,8,10,12,13,4,0,2,3] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step132965 : Forces 14 118 14 [1,6,9,0,11,8,10,12,0,4,13,2,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step87002 : Forces 14 118 13 [1,6,9,0,11,8,10,12,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132964⟩, True.intro⟩, step132965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87003 : Forces 14 118 13 [1,6,9,0,11,8,10,0,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87004 : Forces 14 118 13 [1,6,9,0,11,8,10,0,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step48913 : Forces 14 118 12 [1,6,9,0,11,8,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87002⟩, step87003⟩, True.intro⟩, step87004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87005 : Forces 14 118 13 [1,6,9,0,0,8,10,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step87006 : Forces 14 118 13 [1,6,9,12,0,8,10,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step132966 : Forces 14 118 14 [1,6,9,0,12,8,10,11,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132967 : Forces 14 118 14 [1,6,9,13,12,8,10,11,0,4,0,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step160671 : Forces 14 118 15 [1,6,9,0,12,8,10,11,13,4,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160672 : Forces 14 118 15 [1,6,9,14,12,8,10,11,13,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step160673 : Forces 14 118 15 [1,6,9,0,12,8,10,11,13,4,14,2,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step132968 : Forces 14 118 14 [1,6,9,0,12,8,10,11,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step160671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132969 : Forces 14 118 14 [1,6,9,0,12,8,10,11,0,4,13,2,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step87007 : Forces 14 118 13 [1,6,9,0,12,8,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132968⟩, True.intro⟩, step132969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87008 : Forces 14 118 13 [1,6,9,0,0,8,10,11,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87009 : Forces 14 118 13 [1,6,9,0,0,8,10,11,0,4,12,2,3] [] Required := by
  refine collision 6 8 9 13 21 ?_
  decide +kernel

theorem step48914 : Forces 14 118 12 [1,6,9,0,0,8,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87006⟩, step87007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87008⟩, True.intro⟩, step87009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48915 : Forces 14 118 12 [1,6,9,0,0,8,10,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48916 : Forces 14 118 12 [1,6,9,0,0,8,10,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26483 : Forces 14 118 11 [1,6,9,0,0,8,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48912⟩, step48913⟩, True.intro⟩, True.intro⟩, step48914⟩, step48915⟩, True.intro⟩, step48916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48917 : Forces 14 118 12 [1,6,9,0,0,8,0,10,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step48918 : Forces 14 118 12 [1,6,9,11,0,8,0,10,0,4,0,2,3] [] Required := by
  refine priced 9998 [(526,p 0x366ad46cc4a0a9473111ca40c51862883142),(351,p 0xd9ab51529282641cc3c62902946),(351,p 0x6cd5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step87010 : Forces 14 118 13 [1,6,9,0,11,8,0,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87011 : Forces 14 118 13 [1,6,9,12,11,8,0,10,0,4,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8d9a941528e612728839039c6),(209,p 0x366ad46cd4a0a92730839439c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step132970 : Forces 14 118 14 [1,6,9,0,11,8,12,10,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132971 : Forces 14 118 14 [1,6,9,13,11,8,12,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step160674 : Forces 14 118 15 [1,6,9,0,11,8,12,10,13,4,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160675 : Forces 14 118 15 [1,6,9,14,11,8,12,10,13,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step160676 : Forces 14 118 15 [1,6,9,0,11,8,12,10,13,4,14,2,3] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step132972 : Forces 14 118 14 [1,6,9,0,11,8,12,10,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step160674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132973 : Forces 14 118 14 [1,6,9,0,11,8,12,10,0,4,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step87012 : Forces 14 118 13 [1,6,9,0,11,8,12,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132972⟩, True.intro⟩, step132973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87013 : Forces 14 118 13 [1,6,9,0,11,8,0,10,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87014 : Forces 14 118 13 [1,6,9,0,11,8,0,10,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step48919 : Forces 14 118 12 [1,6,9,0,11,8,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87011⟩, True.intro⟩, True.intro⟩, step87012⟩, True.intro⟩, step87013⟩, True.intro⟩, step87014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87015 : Forces 14 118 13 [1,6,9,0,0,8,11,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step87016 : Forces 14 118 13 [1,6,9,12,0,8,11,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step132974 : Forces 14 118 14 [1,6,9,0,12,8,11,10,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132975 : Forces 14 118 14 [1,6,9,13,12,8,11,10,0,4,0,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step160677 : Forces 14 118 15 [1,6,9,0,12,8,11,10,13,4,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160678 : Forces 14 118 15 [1,6,9,14,12,8,11,10,13,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step160679 : Forces 14 118 15 [1,6,9,0,12,8,11,10,13,4,14,2,3] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step132976 : Forces 14 118 14 [1,6,9,0,12,8,11,10,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step160677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132977 : Forces 14 118 14 [1,6,9,0,12,8,11,10,0,4,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step87017 : Forces 14 118 13 [1,6,9,0,12,8,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132976⟩, True.intro⟩, step132977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87018 : Forces 14 118 13 [1,6,9,0,0,8,11,10,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87019 : Forces 14 118 13 [1,6,9,0,0,8,11,10,0,4,12,2,3] [] Required := by
  refine collision 6 8 9 13 21 ?_
  decide +kernel

theorem step48920 : Forces 14 118 12 [1,6,9,0,0,8,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87016⟩, step87017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87018⟩, True.intro⟩, step87019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48921 : Forces 14 118 12 [1,6,9,0,0,8,0,10,11,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48922 : Forces 14 118 12 [1,6,9,0,0,8,0,10,0,4,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26484 : Forces 14 118 11 [1,6,9,0,0,8,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48918⟩, step48919⟩, True.intro⟩, step48920⟩, True.intro⟩, step48921⟩, True.intro⟩, step48922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26485 : Forces 14 118 11 [1,6,9,0,0,8,0,0,10,4,0,2,3] [] Required := by
  refine priced 51 [(2,p 0x6cd5a86ad265528e62278c41852082902),(2,p 0x6cd5a86ad25d524e62278c41852082902),(1,p 0x6cd5a86ad255520e61e68a41842082102),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step26486 : Forces 14 118 11 [1,6,9,0,0,8,0,0,0,4,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13690 : Forces 14 118 10 [1,6,9,0,0,8,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26481⟩, step26482⟩, True.intro⟩, step26483⟩, step26484⟩, step26485⟩, True.intro⟩, step26486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13691 : Forces 14 118 10 [1,6,0,9,0,8,0,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394834518828c2),(1,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step26487 : Forces 14 118 11 [1,6,0,0,9,8,0,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step26488 : Forces 14 118 11 [1,6,10,0,9,8,0,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step26489 : Forces 14 118 11 [1,6,0,10,9,8,0,0,0,4,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8daea90730839439c834518828c2)] ?_
  decide +kernel

theorem step48923 : Forces 14 118 12 [1,6,0,0,9,8,10,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step48924 : Forces 14 118 12 [1,6,11,0,9,8,10,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step48925 : Forces 14 118 12 [1,6,0,11,9,8,10,0,0,4,0,2,3] [] Required := by
  refine priced 10004 [(625,p 0x1b356a36b948389418420a34518828c2),(313,p 0x1b356a36a948388418420a34518828c2),(156,p 0x6cd5a8aa2420e24318818c2)] ?_
  decide +kernel

theorem step87020 : Forces 14 118 13 [1,6,0,0,9,8,10,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step87021 : Forces 14 118 13 [1,6,12,0,9,8,10,11,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step87022 : Forces 14 118 13 [1,6,0,12,9,8,10,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step87023 : Forces 14 118 13 [1,6,0,0,9,8,10,11,12,4,0,2,3] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step87024 : Forces 14 118 13 [1,6,0,0,9,8,10,11,0,4,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step48926 : Forces 14 118 12 [1,6,0,0,9,8,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87021⟩, step87022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87023⟩, True.intro⟩, step87024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48927 : Forces 14 118 12 [1,6,0,0,9,8,10,0,11,4,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692e520e250610828f34518828c2),(172,p 0x366ad435692a520e250610828d2c418820c2)] ?_
  decide +kernel

theorem step48928 : Forces 14 118 12 [1,6,0,0,9,8,10,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step26490 : Forces 14 118 11 [1,6,0,0,9,8,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48924⟩, step48925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48926⟩, step48927⟩, True.intro⟩, step48928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48929 : Forces 14 118 12 [1,6,0,0,9,8,0,10,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step48930 : Forces 14 118 12 [1,6,11,0,9,8,0,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step48931 : Forces 14 118 12 [1,6,0,11,9,8,0,10,0,4,0,2,3] [] Required := by
  refine priced 10001 [(769,p 0x366ad46cb4a0a92730839439c834518828c2),(257,p 0x1b356a2a525044839839ca2c418820c2),(128,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step87025 : Forces 14 118 13 [1,6,0,0,9,8,11,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step87026 : Forces 14 118 13 [1,6,12,0,9,8,11,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step87027 : Forces 14 118 13 [1,6,0,12,9,8,11,10,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step87028 : Forces 14 118 13 [1,6,0,0,9,8,11,10,12,4,0,2,3] [] Required := by
  refine priced 9999 [(227,p 0x6cd5a86ad2356818b38f34518828c2),(682,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step87029 : Forces 14 118 13 [1,6,0,0,9,8,11,10,0,4,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step48932 : Forces 14 118 12 [1,6,0,0,9,8,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87026⟩, step87027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87028⟩, True.intro⟩, step87029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48933 : Forces 14 118 12 [1,6,0,0,9,8,0,10,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e612728f34518828c2),(454,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step48934 : Forces 14 118 12 [1,6,0,0,9,8,0,10,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step26491 : Forces 14 118 11 [1,6,0,0,9,8,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48930⟩, step48931⟩, True.intro⟩, True.intro⟩, step48932⟩, True.intro⟩, step48933⟩, True.intro⟩, step48934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26492 : Forces 14 118 11 [1,6,0,0,9,8,0,0,10,4,0,2,3] [] Required := by
  refine priced 80 [(1,p 0x6cd5a86ad26d528e612728f34518828c2),(5,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x6cd5a86ad255524e60e728d2c418820c2),(2,p 0x739c18c6)] ?_
  decide +kernel

theorem step26493 : Forces 14 118 11 [1,6,0,0,9,8,0,0,0,4,10,2,3] [] Required := by
  refine priced 10001 [(517,p 0x1b5d524e610728f34518828c2),(62,p 0x1755320e610728f2c518828c2),(27,p 0x1755320e60e728d2c518828c2),(418,p 0x1755320e60e728d24418820c2),(27,p 0x174d31ce60e728d24418820c2),(10,p 0x9a688e730d1c318818c2),(99,p 0x9a688e730b1c318818c2),(275,p 0x9a688e73091c318818c2),(10,p 0x2699073891c318818c2),(79,p 0x134c839c48e18c4),(10,p 0x1344839c48e18c4),(179,p 0x1344739c2108)] ?_
  decide +kernel

theorem step13692 : Forces 14 118 10 [1,6,0,0,9,8,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26488⟩, step26489⟩, True.intro⟩, True.intro⟩, step26490⟩, step26491⟩, step26492⟩, True.intro⟩, step26493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26494 : Forces 14 118 11 [1,6,0,0,0,8,9,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step26495 : Forces 14 118 11 [1,6,10,0,0,8,9,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step26496 : Forces 14 118 11 [1,6,0,10,0,8,9,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8daa520e290622394834518828c2),(223,p 0x6cd5a8daa520e21062239482c418820c2),(444,p 0x6cd5a8aaa4a0e21061e314824418820c2),(222,p 0x6cd5a8aaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step48935 : Forces 14 118 12 [1,6,0,0,10,8,9,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step48936 : Forces 14 118 12 [1,6,11,0,10,8,9,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step48937 : Forces 14 118 12 [1,6,0,11,10,8,9,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(556,p 0x1b356a36b948389418420a34518828c2),(370,p 0x1b356a36a948388418420a34518828c2),(185,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step87030 : Forces 14 118 13 [1,6,0,0,10,8,9,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step87031 : Forces 14 118 13 [1,6,12,0,10,8,9,11,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step87032 : Forces 14 118 13 [1,6,0,12,10,8,9,11,0,4,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c34518828c2),(417,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step87033 : Forces 14 118 13 [1,6,0,0,10,8,9,11,12,4,0,2,3] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step87034 : Forces 14 118 13 [1,6,0,0,10,8,9,11,0,4,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step48938 : Forces 14 118 12 [1,6,0,0,10,8,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87031⟩, step87032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87033⟩, True.intro⟩, step87034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48939 : Forces 14 118 12 [1,6,0,0,10,8,9,0,11,4,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692e520e250610828f34518828c2),(172,p 0x366ad435692a520e250610828d2c418820c2)] ?_
  decide +kernel

theorem step48940 : Forces 14 118 12 [1,6,0,0,10,8,9,0,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step26497 : Forces 14 118 11 [1,6,0,0,10,8,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48936⟩, step48937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48938⟩, step48939⟩, True.intro⟩, step48940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48941 : Forces 14 118 12 [1,6,0,0,0,8,9,10,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step48942 : Forces 14 118 12 [1,6,11,0,0,8,9,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step48943 : Forces 14 118 12 [1,6,0,11,0,8,9,10,0,4,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x366ad46ca4a0524e292622394834518828c2),(175,p 0x366ad46ca4a0524e25262239482c418820c2),(878,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step48944 : Forces 14 118 12 [1,6,0,0,11,8,9,10,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step48945 : Forces 14 118 12 [1,6,0,0,0,8,9,10,11,4,0,2,3] [] Required := by
  refine priced 10002 [(9,p 0x1b356a1ab48d5a05ace54f34618830c2),(32,p 0x1b356a1ab48c5a05ace54f34618830c2),(21,p 0x1b356a1ab48c5a05ace54f34618828c2),(9,p 0xd9ab50d5a462d044f34618828c2),(31,p 0xd9ab50d5a45ad044f34618828c2),(459,p 0xd9ab50d5a45ad044f34518828c2),(22,p 0x6cd5a86ad244f34518828c2),(9,p 0x6cd5a86ad244d34518828c2),(70,p 0x6cd5a85ad244d2c518828c2),(168,p 0x366ad43cd24418820c2),(69,p 0x366ad43cb24418820c2),(343,p 0x366ad43cb24418818c2),(57,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step48946 : Forces 14 118 12 [1,6,0,0,0,8,9,10,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step26498 : Forces 14 118 11 [1,6,0,0,0,8,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48942⟩, step48943⟩, step48944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48945⟩, True.intro⟩, step48946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26499 : Forces 14 118 11 [1,6,0,0,0,8,9,0,10,4,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c4a0c44f34518828c2),(741,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step26500 : Forces 14 118 11 [1,6,0,0,0,8,9,0,0,4,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xaa2420e3491c318818c2),(1,p 0x54842069218c6)] ?_
  decide +kernel

theorem step13693 : Forces 14 118 10 [1,6,0,0,0,8,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26495⟩, step26496⟩, step26497⟩, True.intro⟩, True.intro⟩, step26498⟩, step26499⟩, True.intro⟩, step26500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26501 : Forces 14 118 11 [1,6,0,0,0,8,0,9,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step48947 : Forces 14 118 12 [1,6,10,0,0,8,0,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step48948 : Forces 14 118 12 [1,6,10,11,0,8,0,9,0,4,0,2,3] [] Required := by
  refine priced 9998 [(526,p 0x366ad46cc4a0a9473111ca40c51862883142),(351,p 0xd9ab51529282641cc3c62902946),(351,p 0x6cd5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step87035 : Forces 14 118 13 [1,6,10,0,11,8,0,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87036 : Forces 14 118 13 [1,6,10,12,11,8,0,9,0,4,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8d9a941528e612728839039c6),(209,p 0x366ad46cd4a0a92730839439c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step132978 : Forces 14 118 14 [1,6,10,0,11,8,12,9,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132979 : Forces 14 118 14 [1,6,10,13,11,8,12,9,0,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step132980 : Forces 14 118 14 [1,6,10,0,11,8,12,9,13,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step132981 : Forces 14 118 14 [1,6,10,0,11,8,12,9,0,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step87037 : Forces 14 118 13 [1,6,10,0,11,8,12,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132980⟩, True.intro⟩, step132981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87038 : Forces 14 118 13 [1,6,10,0,11,8,0,9,12,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step87039 : Forces 14 118 13 [1,6,10,0,11,8,0,9,0,4,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48949 : Forces 14 118 12 [1,6,10,0,11,8,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87036⟩, True.intro⟩, True.intro⟩, step87037⟩, True.intro⟩, step87038⟩, True.intro⟩, step87039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87040 : Forces 14 118 13 [1,6,10,0,0,8,11,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step87041 : Forces 14 118 13 [1,6,10,12,0,8,11,9,0,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step87042 : Forces 14 118 13 [1,6,10,0,12,8,11,9,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step87043 : Forces 14 118 13 [1,6,10,0,0,8,11,9,12,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step87044 : Forces 14 118 13 [1,6,10,0,0,8,11,9,0,4,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48950 : Forces 14 118 12 [1,6,10,0,0,8,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87041⟩, step87042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87043⟩, True.intro⟩, step87044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48951 : Forces 14 118 12 [1,6,10,0,0,8,0,9,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e62278c41852082902),(454,p 0x366ad4356916b41524e62278c41852082902)] ?_
  decide +kernel

theorem step48952 : Forces 14 118 12 [1,6,10,0,0,8,0,9,0,4,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26502 : Forces 14 118 11 [1,6,10,0,0,8,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48948⟩, step48949⟩, True.intro⟩, step48950⟩, True.intro⟩, step48951⟩, True.intro⟩, step48952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26503 : Forces 14 118 11 [1,6,0,10,0,8,0,9,0,4,0,2,3] [] Required := by
  refine priced 10002 [(96,p 0x6cd5a8d9a941528e622414834618830c2),(96,p 0x6cd5a8d98941528e622414834618830c2),(96,p 0x6cd5a8d98941528e622414834518828c2),(193,p 0x6cd5a8d98941528e622394834518828c2),(192,p 0x6cd5a8a94941320e61e31482c418820c2),(385,p 0x6cd5a8a94941320e61e314824418820c2),(192,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step48953 : Forces 14 118 12 [1,6,0,0,10,8,0,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step48954 : Forces 14 118 12 [1,6,11,0,10,8,0,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step48955 : Forces 14 118 12 [1,6,0,11,10,8,0,9,0,4,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a94730839441c834618830c2),(370,p 0x1b356a2a525044839839ca2c418820c2),(185,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step87045 : Forces 14 118 13 [1,6,0,0,10,8,11,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step87046 : Forces 14 118 13 [1,6,12,0,10,8,11,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step87047 : Forces 14 118 13 [1,6,0,12,10,8,11,9,0,4,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a8d9a940a49c524c34618830c2),(555,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step87048 : Forces 14 118 13 [1,6,0,0,10,8,11,9,12,4,0,2,3] [] Required := by
  refine priced 9999 [(227,p 0x6cd5a86ad2356818b38f34518828c2),(682,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step87049 : Forces 14 118 13 [1,6,0,0,10,8,11,9,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step48956 : Forces 14 118 12 [1,6,0,0,10,8,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87046⟩, step87047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87048⟩, True.intro⟩, step87049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48957 : Forces 14 118 12 [1,6,0,0,10,8,0,9,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e612728f34518828c2),(454,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step48958 : Forces 14 118 12 [1,6,0,0,10,8,0,9,0,4,11,2,3] [] Required := by
  refine priced 10000 [(476,p 0xd9a941524e610729134518828c2),(476,p 0x5494a0890730d24318818c2),(477,p 0x5494a088e730b24318818c2),(476,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step26504 : Forces 14 118 11 [1,6,0,0,10,8,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48954⟩, step48955⟩, True.intro⟩, True.intro⟩, step48956⟩, True.intro⟩, step48957⟩, True.intro⟩, step48958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48959 : Forces 14 118 12 [1,6,0,0,0,8,10,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step48960 : Forces 14 118 12 [1,6,11,0,0,8,10,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step48961 : Forces 14 118 12 [1,6,0,11,0,8,10,9,0,4,0,2,3] [] Required := by
  refine priced 10006 [(152,p 0x366ad46cd4a0524e292622414834518828c2),(303,p 0x366ad46ca4a0524e292622394834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step48962 : Forces 14 118 12 [1,6,0,0,11,8,10,9,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step48963 : Forces 14 118 12 [1,6,0,0,0,8,10,9,11,4,0,2,3] [] Required := by
  refine priced 10002 [(9,p 0x1b356a1ab48d5a05ace54f34618830c2),(32,p 0x1b356a1ab48c5a05ace54f34618830c2),(21,p 0x1b356a1ab48c5a05ace54f34618828c2),(9,p 0xd9ab50d5a462d044f34618828c2),(31,p 0xd9ab50d5a45ad044f34618828c2),(459,p 0xd9ab50d5a45ad044f34518828c2),(22,p 0x6cd5a86ad244f34518828c2),(9,p 0x6cd5a86ad244d34518828c2),(70,p 0x6cd5a85ad244d2c518828c2),(168,p 0x366ad43cd24418820c2),(69,p 0x366ad43cb24418820c2),(343,p 0x366ad43cb24418818c2),(57,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step48964 : Forces 14 118 12 [1,6,0,0,0,8,10,9,0,4,11,2,3] [] Required := by
  refine priced 10002 [(517,p 0xd96940a49c4a4c44f34518828c2),(62,p 0x5ca4a04a4e44f2c518828c2),(27,p 0x5ca4a04a4e3cd2c518828c2),(418,p 0x5ca4a04a4e3cd24418820c2),(27,p 0x5c94a04a4e3cd24418820c2),(10,p 0x264a5034d1c318818c2),(99,p 0x264a5034b1c318818c2),(285,p 0x264a503491c318818c2),(79,p 0x1325281a48e18c4),(10,p 0x25291648e18c4),(179,p 0x2529162108)] ?_
  decide +kernel

theorem step26505 : Forces 14 118 11 [1,6,0,0,0,8,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48960⟩, step48961⟩, step48962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48963⟩, True.intro⟩, step48964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26506 : Forces 14 118 11 [1,6,0,0,0,8,0,9,10,4,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x6cd5a86ad235682a51cc4cf34518828c2)] ?_
  decide +kernel

theorem step26507 : Forces 14 118 11 [1,6,0,0,0,8,0,9,0,4,10,2,3] [] Required := by
  refine priced 10002 [(517,p 0x1b2d282a49cc44f34518828c2),(62,p 0x1729282641cc44f2c518828c2),(27,p 0x1729282641cc3cd2c518828c2),(418,p 0x1729282641cc3cd24418820c2),(27,p 0x1725282639cc3cd24418820c2),(10,p 0x1325282239cc34d1c318818c2),(99,p 0x1325282239cc34b1c318818c2),(275,p 0x1325282239cc3491c318818c2),(10,p 0x4c94a041ce3491c318818c2),(79,p 0x264a5020e71a48e18c4),(10,p 0x4a5220e71648e18c4),(179,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step13694 : Forces 14 118 10 [1,6,0,0,0,8,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26502⟩, step26503⟩, step26504⟩, True.intro⟩, step26505⟩, True.intro⟩, step26506⟩, True.intro⟩, step26507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13695 : Forces 14 118 10 [1,6,0,0,0,8,0,0,9,4,0,2,3] [] Required := by
  refine priced 40 [(1,p 0xd9ab50d5a4caa51cc44f34518828c2),(2,p 0xd9ab50d5a4baa49cc44f34518828c2),(1,p 0xd9ab50d5a4aaa49cc3cd2c418820c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step13696 : Forces 14 118 10 [1,6,0,0,0,8,0,0,0,4,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f34518828c2),(2,p 0x2aaa641cc3cd24418820c2),(2,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6487 : Forces 14 118 9 [1,6,0,0,0,8,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step13689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13690⟩, step13691⟩, step13692⟩, True.intro⟩, step13693⟩, step13694⟩, step13695⟩, True.intro⟩, step13696⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
