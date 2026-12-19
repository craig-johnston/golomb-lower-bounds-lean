import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28215 : Forces 14 118 11 [1,3,9,0,0,5,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step28216 : Forces 14 118 11 [1,3,9,10,0,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step28217 : Forces 14 118 11 [1,3,9,0,10,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2ea92948739c2108)] ?_
  decide +kernel

theorem step28218 : Forces 14 118 11 [1,3,9,0,0,5,10,7,0,0,0,6,2] [] Required := by
  refine priced 10000 [(1064,p 0x36daa525025271e68841842082102),(425,p 0x1b5d525281e58841842082102),(213,p 0x1b55525281a2108),(638,p 0x1755525281a2108),(213,p 0x1755325281a2108),(426,p 0x5d525291a2108)] ?_
  decide +kernel

theorem step51999 : Forces 14 118 12 [1,3,9,0,0,5,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step52000 : Forces 14 118 12 [1,3,9,11,0,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step52001 : Forces 14 118 12 [1,3,9,0,11,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step52002 : Forces 14 118 12 [1,3,9,0,0,5,11,7,10,0,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xdb6529229481e68841842082102),(1428,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step161906 : Forces 14 118 15 [1,3,9,0,0,5,0,7,10,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step174156 : Forces 14 118 16 [1,3,9,14,0,5,0,7,10,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step181037 : Forces 14 118 17 [1,3,9,14,15,5,0,7,10,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step181038 : Forces 14 118 17 [1,3,9,14,15,5,16,7,10,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step181039 : Forces 14 118 17 [1,3,9,14,15,5,0,7,10,11,16,6,2] [] Required := by
  refine collision 0 4 9 11 27 ?_
  decide +kernel

theorem step174157 : Forces 14 118 16 [1,3,9,14,15,5,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step181037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174158 : Forces 14 118 16 [1,3,9,14,0,5,15,7,10,11,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step174159 : Forces 14 118 16 [1,3,9,14,0,5,0,7,10,11,15,6,2] [] Required := by
  refine collision 2 4 10 13 23 ?_
  decide +kernel

theorem step161907 : Forces 14 118 15 [1,3,9,14,0,5,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step174156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174157⟩, True.intro⟩, step174158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174160 : Forces 14 118 16 [1,3,9,0,14,5,0,7,10,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174161 : Forces 14 118 16 [1,3,9,15,14,5,0,7,10,11,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step181040 : Forces 14 118 17 [1,3,9,0,14,5,15,7,10,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181041 : Forces 14 118 17 [1,3,9,16,14,5,15,7,10,11,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step181042 : Forces 14 118 17 [1,3,9,0,14,5,15,7,10,11,16,6,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step174162 : Forces 14 118 16 [1,3,9,0,14,5,15,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step181040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174163 : Forces 14 118 16 [1,3,9,0,14,5,0,7,10,11,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step161908 : Forces 14 118 15 [1,3,9,0,14,5,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step174160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174161⟩, True.intro⟩, True.intro⟩, step174162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161909 : Forces 14 118 15 [1,3,9,0,0,5,14,7,10,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step174164 : Forces 14 118 16 [1,3,9,0,0,5,0,7,10,11,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step174165 : Forces 14 118 16 [1,3,9,15,0,5,0,7,10,11,14,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step174166 : Forces 14 118 16 [1,3,9,0,15,5,0,7,10,11,14,6,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step174167 : Forces 14 118 16 [1,3,9,0,0,5,15,7,10,11,14,6,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step161910 : Forces 14 118 15 [1,3,9,0,0,5,0,7,10,11,14,6,2] [] Required := by
  refine splitGap ?_ step174164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174165⟩, step174166⟩, True.intro⟩, step174167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135044 : Forces 14 118 14 [1,3,9,0,0,5,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step161906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161907⟩, step161908⟩, True.intro⟩, step161909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90944 : Forces 14 118 13 [1,3,9,0,0,5,0,7,10,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step135044
  decide +kernel

theorem step52003 : Forces 14 118 12 [1,3,9,0,0,5,0,7,10,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step90944
  decide +kernel

theorem step52004 : Forces 14 118 12 [1,3,9,0,0,5,0,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step28219 : Forces 14 118 11 [1,3,9,0,0,5,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step51999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52000⟩, step52001⟩, True.intro⟩, step52002⟩, True.intro⟩, True.intro⟩, step52003⟩, step52004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52005 : Forces 14 118 12 [1,3,9,0,0,5,0,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step52006 : Forces 14 118 12 [1,3,9,11,0,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x366ad46cb4a0a9473111ca40c51862883142),(357,p 0xd9ab51529282241cc3c62902946),(1072,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step52007 : Forces 14 118 12 [1,3,9,0,11,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step52008 : Forces 14 118 12 [1,3,9,0,0,5,11,7,0,10,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a2a525025271e68841842082102),(1428,p 0x16b59325281a2108)] ?_
  decide +kernel

theorem step161911 : Forces 14 118 15 [1,3,9,0,0,5,0,7,11,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step174168 : Forces 14 118 16 [1,3,9,14,0,5,0,7,11,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step181043 : Forces 14 118 17 [1,3,9,14,15,5,0,7,11,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step181044 : Forces 14 118 17 [1,3,9,14,15,5,16,7,11,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step181045 : Forces 14 118 17 [1,3,9,14,15,5,0,7,11,10,16,6,2] [] Required := by
  refine collision 3 6 9 13 34 ?_
  decide +kernel

theorem step174169 : Forces 14 118 16 [1,3,9,14,15,5,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step181043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174170 : Forces 14 118 16 [1,3,9,14,0,5,15,7,11,10,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step174171 : Forces 14 118 16 [1,3,9,14,0,5,0,7,11,10,15,6,2] [] Required := by
  refine collision 2 4 10 13 23 ?_
  decide +kernel

theorem step161912 : Forces 14 118 15 [1,3,9,14,0,5,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step174168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174169⟩, True.intro⟩, step174170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174172 : Forces 14 118 16 [1,3,9,0,14,5,0,7,11,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174173 : Forces 14 118 16 [1,3,9,15,14,5,0,7,11,10,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step181046 : Forces 14 118 17 [1,3,9,0,14,5,15,7,11,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181047 : Forces 14 118 17 [1,3,9,16,14,5,15,7,11,10,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step181048 : Forces 14 118 17 [1,3,9,0,14,5,15,7,11,10,16,6,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step174174 : Forces 14 118 16 [1,3,9,0,14,5,15,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step181046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174175 : Forces 14 118 16 [1,3,9,0,14,5,0,7,11,10,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step161913 : Forces 14 118 15 [1,3,9,0,14,5,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step174172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174173⟩, True.intro⟩, True.intro⟩, step174174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161914 : Forces 14 118 15 [1,3,9,0,0,5,14,7,11,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step174176 : Forces 14 118 16 [1,3,9,0,0,5,0,7,11,10,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step174177 : Forces 14 118 16 [1,3,9,15,0,5,0,7,11,10,14,6,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step174178 : Forces 14 118 16 [1,3,9,0,15,5,0,7,11,10,14,6,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step174179 : Forces 14 118 16 [1,3,9,0,0,5,15,7,11,10,14,6,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step161915 : Forces 14 118 15 [1,3,9,0,0,5,0,7,11,10,14,6,2] [] Required := by
  refine splitGap ?_ step174176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174177⟩, step174178⟩, True.intro⟩, step174179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135045 : Forces 14 118 14 [1,3,9,0,0,5,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step161911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161912⟩, step161913⟩, True.intro⟩, step161914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90945 : Forces 14 118 13 [1,3,9,0,0,5,0,7,11,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step135045
  decide +kernel

theorem step52009 : Forces 14 118 12 [1,3,9,0,0,5,0,7,11,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step90945
  decide +kernel

theorem step52010 : Forces 14 118 12 [1,3,9,0,0,5,0,7,0,10,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61a68841842082102),(1428,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step28220 : Forces 14 118 11 [1,3,9,0,0,5,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step52005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52006⟩, step52007⟩, True.intro⟩, step52008⟩, True.intro⟩, step52009⟩, True.intro⟩, step52010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28221 : Forces 14 118 11 [1,3,9,0,0,5,0,7,0,0,10,6,2] [] Required := by
  refine priced 10002 [(667,p 0x36b94941120e61a68841842082102),(666,p 0x2e99294111ce61a58841842082102),(1334,p 0x2e99294111ce61a2108),(1333,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step14937 : Forces 14 118 10 [1,3,9,0,0,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28216⟩, step28217⟩, True.intro⟩, step28218⟩, True.intro⟩, step28219⟩, step28220⟩, step28221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28222 : Forces 14 118 11 [1,3,0,9,0,5,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step28223 : Forces 14 118 11 [1,3,10,9,0,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step52011 : Forces 14 118 12 [1,3,0,9,10,5,0,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step52012 : Forces 14 118 12 [1,3,11,9,10,5,0,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step52013 : Forces 14 118 12 [1,3,0,9,10,5,11,7,0,0,0,6,2] [] Required := by
  refine priced 10003 [(114,p 0x1b6db352814938a4984a4a34618830c2),(113,p 0x1b6db2d2814938a4984a4a34618830c2),(228,p 0xdb6d96940a49c4a4c34618830c2),(454,p 0xdb6b94940949c4a4c24418820c2),(227,p 0x36daa4a5024418818c2),(228,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step52014 : Forces 14 118 12 [1,3,0,9,10,5,0,7,11,0,0,6,2] [] Required := by
  refine priced 10005 [(357,p 0x36d9aa48d520a94730939449c83c618830c2),(313,p 0x36d9aa48d520a92730839441c834618830c2),(134,p 0x36d96a48a520992730839439c834618830c2)] ?_
  decide +kernel

theorem step52015 : Forces 14 118 12 [1,3,0,9,10,5,0,7,0,11,0,6,2] [] Required := by
  refine priced 9996 [(208,p 0x366ad46cd4a0a94730939441c834618830c2),(625,p 0x366ad46cb4a0a92730839441c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step52016 : Forces 14 118 12 [1,3,0,9,10,5,0,7,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step28224 : Forces 14 118 11 [1,3,0,9,10,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step52011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52013⟩, True.intro⟩, step52014⟩, step52015⟩, step52016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28225 : Forces 14 118 11 [1,3,0,9,0,5,10,7,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step52017 : Forces 14 118 12 [1,3,0,9,0,5,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step52018 : Forces 14 118 12 [1,3,11,9,0,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step52019 : Forces 14 118 12 [1,3,0,9,11,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 10003 [(75,p 0x36d9aa48d520a94730939449c83c618830c2),(527,p 0x36d9aa48d520a94730939441c834618830c2),(225,p 0x36d96a48a520992730839439c834618830c2)] ?_
  decide +kernel

theorem step90946 : Forces 14 118 13 [1,3,0,9,0,5,11,7,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step90947 : Forces 14 118 13 [1,3,12,9,0,5,11,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step90948 : Forces 14 118 13 [1,3,0,9,12,5,11,7,10,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step90949 : Forces 14 118 13 [1,3,0,9,0,5,11,7,10,12,0,6,2] [] Required := by
  refine priced 10003 [(72,p 0xd9ab50d5a46ad02d672649483c618830c2),(144,p 0xd9ab50d5a46ad02d6726494834618830c2),(72,p 0x6cd5a86ad22d6826414834618830c2),(1079,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step90950 : Forces 14 118 13 [1,3,0,9,0,5,11,7,10,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step52020 : Forces 14 118 12 [1,3,0,9,0,5,11,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step90946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90947⟩, True.intro⟩, step90948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90949⟩, step90950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90951 : Forces 14 118 13 [1,3,0,9,0,5,0,7,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step90952 : Forces 14 118 13 [1,3,12,9,0,5,0,7,10,11,0,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step90953 : Forces 14 118 13 [1,3,0,9,12,5,0,7,10,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step90954 : Forces 14 118 13 [1,3,0,9,0,5,12,7,10,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step90955 : Forces 14 118 13 [1,3,0,9,0,5,0,7,10,11,12,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52021 : Forces 14 118 12 [1,3,0,9,0,5,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step90951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90952⟩, True.intro⟩, step90953⟩, True.intro⟩, step90954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52022 : Forces 14 118 12 [1,3,0,9,0,5,0,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step28226 : Forces 14 118 11 [1,3,0,9,0,5,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step52017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52018⟩, True.intro⟩, step52019⟩, True.intro⟩, step52020⟩, True.intro⟩, True.intro⟩, step52021⟩, step52022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52023 : Forces 14 118 12 [1,3,0,9,0,5,0,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step52024 : Forces 14 118 12 [1,3,11,9,0,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x366ad46cb4a0a9473111ca40c51862883142),(357,p 0xd9ab51529282241cc3c62902946),(1072,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step90956 : Forces 14 118 13 [1,3,0,9,11,5,0,7,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step90957 : Forces 14 118 13 [1,3,12,9,11,5,0,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step90958 : Forces 14 118 13 [1,3,0,9,11,5,12,7,0,10,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0xd9ab51b2d2814938a4984a4a34618830c2),(555,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step90959 : Forces 14 118 13 [1,3,0,9,11,5,0,7,12,10,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0x1b356a1ab48d5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step90960 : Forces 14 118 13 [1,3,0,9,11,5,0,7,0,10,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step52025 : Forces 14 118 12 [1,3,0,9,11,5,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step90956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90958⟩, True.intro⟩, step90959⟩, True.intro⟩, step90960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90961 : Forces 14 118 13 [1,3,0,9,0,5,11,7,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step90962 : Forces 14 118 13 [1,3,12,9,0,5,11,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step90963 : Forces 14 118 13 [1,3,0,9,12,5,11,7,0,10,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0xd9ab51b2d2814938a4984a4a34618830c2),(555,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step90964 : Forces 14 118 13 [1,3,0,9,0,5,11,7,12,10,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step90965 : Forces 14 118 13 [1,3,0,9,0,5,11,7,0,10,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step52026 : Forces 14 118 12 [1,3,0,9,0,5,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step90961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90962⟩, True.intro⟩, step90963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90964⟩, True.intro⟩, step90965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90966 : Forces 14 118 13 [1,3,0,9,0,5,0,7,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step90967 : Forces 14 118 13 [1,3,12,9,0,5,0,7,11,10,0,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step90968 : Forces 14 118 13 [1,3,0,9,12,5,0,7,11,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step90969 : Forces 14 118 13 [1,3,0,9,0,5,12,7,11,10,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step90970 : Forces 14 118 13 [1,3,0,9,0,5,0,7,11,10,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step52027 : Forces 14 118 12 [1,3,0,9,0,5,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step90966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90967⟩, True.intro⟩, step90968⟩, True.intro⟩, step90969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90971 : Forces 14 118 13 [1,3,0,9,0,5,0,7,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step90972 : Forces 14 118 13 [1,3,12,9,0,5,0,7,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step90973 : Forces 14 118 13 [1,3,0,9,12,5,0,7,0,10,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step90974 : Forces 14 118 13 [1,3,0,9,0,5,12,7,0,10,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step90975 : Forces 14 118 13 [1,3,0,9,0,5,0,7,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step52028 : Forces 14 118 12 [1,3,0,9,0,5,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step90971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90972⟩, True.intro⟩, step90973⟩, True.intro⟩, step90974⟩, True.intro⟩, step90975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28227 : Forces 14 118 11 [1,3,0,9,0,5,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step52023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52024⟩, True.intro⟩, step52025⟩, True.intro⟩, step52026⟩, True.intro⟩, step52027⟩, True.intro⟩, step52028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52029 : Forces 14 118 12 [1,3,0,9,0,5,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step52030 : Forces 14 118 12 [1,3,11,9,0,5,0,7,0,0,10,6,2] [] Required := by
  refine priced 10000 [(741,p 0x6d529282641cc3c62902946),(370,p 0x36a94941320e61e3148),(741,p 0x32a9294111ce61a3148),(370,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step52031 : Forces 14 118 12 [1,3,0,9,11,5,0,7,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step52032 : Forces 14 118 12 [1,3,0,9,0,5,11,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step52033 : Forces 14 118 12 [1,3,0,9,0,5,0,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step90976 : Forces 14 118 13 [1,3,0,9,0,5,0,7,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step90977 : Forces 14 118 13 [1,3,12,9,0,5,0,7,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step90978 : Forces 14 118 13 [1,3,0,9,12,5,0,7,0,11,10,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step135046 : Forces 14 118 14 [1,3,0,9,0,5,12,7,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step135047 : Forces 14 118 14 [1,3,13,9,0,5,12,7,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135048 : Forces 14 118 14 [1,3,0,9,13,5,12,7,0,11,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step135049 : Forces 14 118 14 [1,3,0,9,0,5,12,7,13,11,10,6,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step90979 : Forces 14 118 13 [1,3,0,9,0,5,12,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step135046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135047⟩, True.intro⟩, step135048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90980 : Forces 14 118 13 [1,3,0,9,0,5,0,7,12,11,10,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52034 : Forces 14 118 12 [1,3,0,9,0,5,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step90976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90977⟩, True.intro⟩, step90978⟩, True.intro⟩, step90979⟩, True.intro⟩, step90980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28228 : Forces 14 118 11 [1,3,0,9,0,5,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step52029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52030⟩, True.intro⟩, step52031⟩, True.intro⟩, step52032⟩, True.intro⟩, step52033⟩, step52034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14938 : Forces 14 118 10 [1,3,0,9,0,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28223⟩, True.intro⟩, step28224⟩, True.intro⟩, step28225⟩, True.intro⟩, step28226⟩, step28227⟩, step28228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28229 : Forces 14 118 11 [1,3,0,0,9,5,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step28230 : Forces 14 118 11 [1,3,10,0,9,5,0,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step28231 : Forces 14 118 11 [1,3,0,10,9,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x6db6cb4a0a92730939441c834618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step28232 : Forces 14 118 11 [1,3,0,0,9,5,10,7,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x36daa5250252712930d24418820c2)] ?_
  decide +kernel

theorem step52035 : Forces 14 118 12 [1,3,0,0,9,5,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step52036 : Forces 14 118 12 [1,3,11,0,9,5,0,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step52037 : Forces 14 118 12 [1,3,0,11,9,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 10003 [(75,p 0x36d9aa48d520a94730939449c83c618830c2),(527,p 0x36d9aa48d520a94730939441c834618830c2),(225,p 0x36d96a48a520992730839439c834618830c2)] ?_
  decide +kernel

theorem step52038 : Forces 14 118 12 [1,3,0,0,9,5,11,7,10,0,0,6,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2),(277,p 0x5ad6)] ?_
  decide +kernel

theorem step52039 : Forces 14 118 12 [1,3,0,0,9,5,0,7,10,11,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step52040 : Forces 14 118 12 [1,3,0,0,9,5,0,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step28233 : Forces 14 118 11 [1,3,0,0,9,5,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step52035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52036⟩, step52037⟩, True.intro⟩, True.intro⟩, step52038⟩, True.intro⟩, True.intro⟩, step52039⟩, step52040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52041 : Forces 14 118 12 [1,3,0,0,9,5,0,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step52042 : Forces 14 118 12 [1,3,11,0,9,5,0,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step90981 : Forces 14 118 13 [1,3,0,11,9,5,0,7,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step90982 : Forces 14 118 13 [1,3,12,11,9,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step90983 : Forces 14 118 13 [1,3,0,11,9,5,12,7,0,10,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0xd9ab51b2d2814938a4984a4a34618830c2),(555,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step90984 : Forces 14 118 13 [1,3,0,11,9,5,0,7,12,10,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0x1b356a1ab48d5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step90985 : Forces 14 118 13 [1,3,0,11,9,5,0,7,0,10,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step52043 : Forces 14 118 12 [1,3,0,11,9,5,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step90981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90983⟩, True.intro⟩, step90984⟩, True.intro⟩, step90985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90986 : Forces 14 118 13 [1,3,0,0,9,5,11,7,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step90987 : Forces 14 118 13 [1,3,12,0,9,5,11,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step90988 : Forces 14 118 13 [1,3,0,12,9,5,11,7,0,10,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0xd9ab51b2d2814938a4984a4a34618830c2),(555,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step90989 : Forces 14 118 13 [1,3,0,0,9,5,11,7,12,10,0,6,2] [] Required := by
  refine priced 9996 [(694,p 0x6cd5a86ad2356816b39134618830c2),(139,p 0xd96b50b1c318818c2),(417,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step90990 : Forces 14 118 13 [1,3,0,0,9,5,11,7,0,10,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step52044 : Forces 14 118 12 [1,3,0,0,9,5,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step90986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90987⟩, step90988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90989⟩, True.intro⟩, step90990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52045 : Forces 14 118 12 [1,3,0,0,9,5,0,7,11,10,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step90991 : Forces 14 118 13 [1,3,0,0,9,5,0,7,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step135050 : Forces 14 118 14 [1,3,12,0,9,5,0,7,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step135051 : Forces 14 118 14 [1,3,12,13,9,5,0,7,0,10,11,6,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step135052 : Forces 14 118 14 [1,3,12,0,9,5,13,7,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step135053 : Forces 14 118 14 [1,3,12,0,9,5,0,7,13,10,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step90992 : Forces 14 118 13 [1,3,12,0,9,5,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step135050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135051⟩, True.intro⟩, True.intro⟩, step135052⟩, True.intro⟩, step135053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90993 : Forces 14 118 13 [1,3,0,12,9,5,0,7,0,10,11,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step90994 : Forces 14 118 13 [1,3,0,0,9,5,12,7,0,10,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step90995 : Forces 14 118 13 [1,3,0,0,9,5,0,7,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step52046 : Forces 14 118 12 [1,3,0,0,9,5,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step90991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90992⟩, step90993⟩, True.intro⟩, True.intro⟩, step90994⟩, True.intro⟩, step90995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28234 : Forces 14 118 11 [1,3,0,0,9,5,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step52041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52042⟩, step52043⟩, True.intro⟩, True.intro⟩, step52044⟩, True.intro⟩, step52045⟩, True.intro⟩, step52046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52047 : Forces 14 118 12 [1,3,0,0,9,5,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step52048 : Forces 14 118 12 [1,3,11,0,9,5,0,7,0,0,10,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step90996 : Forces 14 118 13 [1,3,0,11,9,5,0,7,0,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step90997 : Forces 14 118 13 [1,3,12,11,9,5,0,7,0,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step90998 : Forces 14 118 13 [1,3,0,11,9,5,12,7,0,0,10,6,2] [] Required := by
  refine priced 3 [(1,p 0xbaa4a501c318818c2)] ?_
  decide +kernel

theorem step90999 : Forces 14 118 13 [1,3,0,11,9,5,0,7,12,0,10,6,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step135054 : Forces 14 118 14 [1,3,0,11,9,5,0,7,0,12,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step135055 : Forces 14 118 14 [1,3,13,11,9,5,0,7,0,12,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135056 : Forces 14 118 14 [1,3,0,11,9,5,13,7,0,12,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step135057 : Forces 14 118 14 [1,3,0,11,9,5,0,7,13,12,10,6,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step91000 : Forces 14 118 13 [1,3,0,11,9,5,0,7,0,12,10,6,2] [] Required := by
  refine splitGap ?_ step135054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135056⟩, True.intro⟩, step135057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52049 : Forces 14 118 12 [1,3,0,11,9,5,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step90996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90998⟩, True.intro⟩, step90999⟩, step91000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52050 : Forces 14 118 12 [1,3,0,0,9,5,11,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step52051 : Forces 14 118 12 [1,3,0,0,9,5,0,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step91001 : Forces 14 118 13 [1,3,0,0,9,5,0,7,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step91002 : Forces 14 118 13 [1,3,12,0,9,5,0,7,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step91003 : Forces 14 118 13 [1,3,0,12,9,5,0,7,0,11,10,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step91004 : Forces 14 118 13 [1,3,0,0,9,5,12,7,0,11,10,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step135058 : Forces 14 118 14 [1,3,0,0,9,5,0,7,12,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step135059 : Forces 14 118 14 [1,3,13,0,9,5,0,7,12,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135060 : Forces 14 118 14 [1,3,0,13,9,5,0,7,12,11,10,6,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step135061 : Forces 14 118 14 [1,3,0,0,9,5,13,7,12,11,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step91005 : Forces 14 118 13 [1,3,0,0,9,5,0,7,12,11,10,6,2] [] Required := by
  refine splitGap ?_ step135058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135059⟩, step135060⟩, True.intro⟩, True.intro⟩, step135061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52052 : Forces 14 118 12 [1,3,0,0,9,5,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step91001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91002⟩, step91003⟩, True.intro⟩, True.intro⟩, step91004⟩, True.intro⟩, step91005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28235 : Forces 14 118 11 [1,3,0,0,9,5,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step52047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52048⟩, step52049⟩, True.intro⟩, True.intro⟩, step52050⟩, True.intro⟩, step52051⟩, step52052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14939 : Forces 14 118 10 [1,3,0,0,9,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28230⟩, step28231⟩, True.intro⟩, True.intro⟩, step28232⟩, True.intro⟩, step28233⟩, step28234⟩, step28235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14940 : Forces 14 118 10 [1,3,0,0,0,5,9,7,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

end Pure14L118
