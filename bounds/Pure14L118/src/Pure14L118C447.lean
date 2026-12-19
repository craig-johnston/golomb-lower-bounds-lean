import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32141 : Forces 14 118 11 [1,3,0,9,0,6,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step32142 : Forces 14 118 11 [1,3,10,9,0,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(1667,p 0xdae52924d11ce61a2948),(1666,p 0xcaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step59892 : Forces 14 118 12 [1,3,0,9,10,6,0,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step59893 : Forces 14 118 12 [1,3,11,9,10,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step103043 : Forces 14 118 13 [1,3,0,9,10,6,11,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step103044 : Forces 14 118 13 [1,3,12,9,10,6,11,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step103045 : Forces 14 118 13 [1,3,0,9,10,6,11,12,8,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step143304 : Forces 14 118 14 [1,3,0,9,10,6,11,0,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143305 : Forces 14 118 14 [1,3,13,9,10,6,11,0,8,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143306 : Forces 14 118 14 [1,3,0,9,10,6,11,13,8,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143307 : Forces 14 118 14 [1,3,0,9,10,6,11,0,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103046 : Forces 14 118 13 [1,3,0,9,10,6,11,0,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step143304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143306⟩, True.intro⟩, True.intro⟩, step143307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103047 : Forces 14 118 13 [1,3,0,9,10,6,11,0,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59894 : Forces 14 118 12 [1,3,0,9,10,6,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103045⟩, True.intro⟩, step103046⟩, step103047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59895 : Forces 14 118 12 [1,3,0,9,10,6,0,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step59896 : Forces 14 118 12 [1,3,0,9,10,6,0,0,8,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step59897 : Forces 14 118 12 [1,3,0,9,10,6,0,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32143 : Forces 14 118 11 [1,3,0,9,10,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59894⟩, step59895⟩, True.intro⟩, step59896⟩, step59897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59898 : Forces 14 118 12 [1,3,0,9,0,6,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step59899 : Forces 14 118 12 [1,3,11,9,0,6,10,0,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a49321071a2948)] ?_
  decide +kernel

theorem step103048 : Forces 14 118 13 [1,3,0,9,11,6,10,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step103049 : Forces 14 118 13 [1,3,12,9,11,6,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step103050 : Forces 14 118 13 [1,3,0,9,11,6,10,12,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step103051 : Forces 14 118 13 [1,3,0,9,11,6,10,0,8,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step103052 : Forces 14 118 13 [1,3,0,9,11,6,10,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59900 : Forces 14 118 12 [1,3,0,9,11,6,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103050⟩, True.intro⟩, step103051⟩, step103052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103053 : Forces 14 118 13 [1,3,0,9,0,6,10,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step103054 : Forces 14 118 13 [1,3,12,9,0,6,10,11,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step103055 : Forces 14 118 13 [1,3,0,9,12,6,10,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step143308 : Forces 14 118 14 [1,3,0,9,0,6,10,11,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143309 : Forces 14 118 14 [1,3,13,9,0,6,10,11,8,12,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143310 : Forces 14 118 14 [1,3,0,9,13,6,10,11,8,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143311 : Forces 14 118 14 [1,3,0,9,0,6,10,11,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103056 : Forces 14 118 13 [1,3,0,9,0,6,10,11,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step143308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143309⟩, True.intro⟩, step143310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103057 : Forces 14 118 13 [1,3,0,9,0,6,10,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59901 : Forces 14 118 12 [1,3,0,9,0,6,10,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103054⟩, True.intro⟩, step103055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103056⟩, step103057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103058 : Forces 14 118 13 [1,3,0,9,0,6,10,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103059 : Forces 14 118 13 [1,3,12,9,0,6,10,0,8,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143312 : Forces 14 118 14 [1,3,0,9,12,6,10,0,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143313 : Forces 14 118 14 [1,3,13,9,12,6,10,0,8,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143314 : Forces 14 118 14 [1,3,0,9,12,6,10,13,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143315 : Forces 14 118 14 [1,3,0,9,12,6,10,0,8,11,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step103060 : Forces 14 118 13 [1,3,0,9,12,6,10,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step143312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143314⟩, True.intro⟩, True.intro⟩, step143315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143316 : Forces 14 118 14 [1,3,0,9,0,6,10,12,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143317 : Forces 14 118 14 [1,3,13,9,0,6,10,12,8,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step143318 : Forces 14 118 14 [1,3,0,9,13,6,10,12,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step143319 : Forces 14 118 14 [1,3,0,9,0,6,10,12,8,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103061 : Forces 14 118 13 [1,3,0,9,0,6,10,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step143316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143317⟩, True.intro⟩, step143318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103062 : Forces 14 118 13 [1,3,0,9,0,6,10,0,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59902 : Forces 14 118 12 [1,3,0,9,0,6,10,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step103058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103059⟩, True.intro⟩, step103060⟩, True.intro⟩, True.intro⟩, step103061⟩, True.intro⟩, True.intro⟩, step103062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59903 : Forces 14 118 12 [1,3,0,9,0,6,10,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32144 : Forces 14 118 11 [1,3,0,9,0,6,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59899⟩, True.intro⟩, step59900⟩, True.intro⟩, True.intro⟩, step59901⟩, True.intro⟩, step59902⟩, step59903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59904 : Forces 14 118 12 [1,3,0,9,0,6,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step59905 : Forces 14 118 12 [1,3,11,9,0,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step103063 : Forces 14 118 13 [1,3,0,9,11,6,0,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step103064 : Forces 14 118 13 [1,3,12,9,11,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step103065 : Forces 14 118 13 [1,3,0,9,11,6,12,10,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step103066 : Forces 14 118 13 [1,3,0,9,11,6,0,10,8,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step103067 : Forces 14 118 13 [1,3,0,9,11,6,0,10,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59906 : Forces 14 118 12 [1,3,0,9,11,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103065⟩, True.intro⟩, True.intro⟩, step103066⟩, step103067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103068 : Forces 14 118 13 [1,3,0,9,0,6,11,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step103069 : Forces 14 118 13 [1,3,12,9,0,6,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step103070 : Forces 14 118 13 [1,3,0,9,12,6,11,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step143320 : Forces 14 118 14 [1,3,0,9,0,6,11,10,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143321 : Forces 14 118 14 [1,3,13,9,0,6,11,10,8,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143322 : Forces 14 118 14 [1,3,0,9,13,6,11,10,8,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step143323 : Forces 14 118 14 [1,3,0,9,0,6,11,10,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103071 : Forces 14 118 13 [1,3,0,9,0,6,11,10,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step143320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143321⟩, True.intro⟩, step143322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103072 : Forces 14 118 13 [1,3,0,9,0,6,11,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step59907 : Forces 14 118 12 [1,3,0,9,0,6,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103069⟩, True.intro⟩, step103070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103071⟩, step103072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103073 : Forces 14 118 13 [1,3,0,9,0,6,0,10,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step143324 : Forces 14 118 14 [1,3,12,9,0,6,0,10,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step143325 : Forces 14 118 14 [1,3,12,9,13,6,0,10,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step143326 : Forces 14 118 14 [1,3,12,9,0,6,13,10,8,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step143327 : Forces 14 118 14 [1,3,12,9,0,6,0,10,8,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step103074 : Forces 14 118 13 [1,3,12,9,0,6,0,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step143324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143325⟩, True.intro⟩, step143326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103075 : Forces 14 118 13 [1,3,0,9,12,6,0,10,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step103076 : Forces 14 118 13 [1,3,0,9,0,6,12,10,8,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step103077 : Forces 14 118 13 [1,3,0,9,0,6,0,10,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59908 : Forces 14 118 12 [1,3,0,9,0,6,0,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step103073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103074⟩, True.intro⟩, step103075⟩, True.intro⟩, step103076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59909 : Forces 14 118 12 [1,3,0,9,0,6,0,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32145 : Forces 14 118 11 [1,3,0,9,0,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59905⟩, True.intro⟩, step59906⟩, True.intro⟩, step59907⟩, True.intro⟩, True.intro⟩, step59908⟩, step59909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59910 : Forces 14 118 12 [1,3,0,9,0,6,0,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step103078 : Forces 14 118 13 [1,3,11,9,0,6,0,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step103079 : Forces 14 118 13 [1,3,11,9,12,6,0,0,8,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step103080 : Forces 14 118 13 [1,3,11,9,0,6,12,0,8,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103081 : Forces 14 118 13 [1,3,11,9,0,6,0,12,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step103082 : Forces 14 118 13 [1,3,11,9,0,6,0,0,8,10,12,5,2] [] Required := by
  refine priced 10002 [(517,p 0x2ea9273111ca40c51852882942),(62,p 0x2a99073111ca40a51852882942),(27,p 0x2a990730f18a40a51852882942),(418,p 0x55320e61e3148),(27,p 0x4d31ce61e3148),(10,p 0x4d11ce61a3148),(99,p 0x4d11ce61a2948),(275,p 0x13447398314a),(89,p 0x4c839c314a),(10,p 0x44839c294a),(179,p 0x44739c294a)] ?_
  decide +kernel

theorem step59911 : Forces 14 118 12 [1,3,11,9,0,6,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step103078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103079⟩, True.intro⟩, step103080⟩, step103081⟩, True.intro⟩, True.intro⟩, step103082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103083 : Forces 14 118 13 [1,3,0,9,11,6,0,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c834518828c2),(2,p 0xd9ab5154c839839ca24418820c2),(2,p 0xd5ac9a239cc1c318818c2)] ?_
  decide +kernel

theorem step103084 : Forces 14 118 13 [1,3,12,9,11,6,0,0,8,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step103085 : Forces 14 118 13 [1,3,0,9,11,6,12,0,8,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103086 : Forces 14 118 13 [1,3,0,9,11,6,0,12,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step103087 : Forces 14 118 13 [1,3,0,9,11,6,0,0,8,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59912 : Forces 14 118 12 [1,3,0,9,11,6,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step103083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103085⟩, step103086⟩, True.intro⟩, True.intro⟩, step103087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103088 : Forces 14 118 13 [1,3,0,9,0,6,11,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step143328 : Forces 14 118 14 [1,3,12,9,0,6,11,0,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step143329 : Forces 14 118 14 [1,3,12,9,13,6,11,0,8,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step143330 : Forces 14 118 14 [1,3,12,9,0,6,11,13,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step143331 : Forces 14 118 14 [1,3,12,9,0,6,11,0,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step103089 : Forces 14 118 13 [1,3,12,9,0,6,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step143328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143329⟩, True.intro⟩, True.intro⟩, step143330⟩, True.intro⟩, True.intro⟩, step143331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103090 : Forces 14 118 13 [1,3,0,9,12,6,11,0,8,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step143332 : Forces 14 118 14 [1,3,0,9,0,6,11,12,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143333 : Forces 14 118 14 [1,3,13,9,0,6,11,12,8,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143334 : Forces 14 118 14 [1,3,0,9,13,6,11,12,8,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step143335 : Forces 14 118 14 [1,3,0,9,0,6,11,12,8,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103091 : Forces 14 118 13 [1,3,0,9,0,6,11,12,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step143332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143333⟩, True.intro⟩, step143334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103092 : Forces 14 118 13 [1,3,0,9,0,6,11,0,8,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step59913 : Forces 14 118 12 [1,3,0,9,0,6,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step103088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103089⟩, True.intro⟩, step103090⟩, True.intro⟩, True.intro⟩, step103091⟩, True.intro⟩, True.intro⟩, step103092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103093 : Forces 14 118 13 [1,3,0,9,0,6,0,11,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step143336 : Forces 14 118 14 [1,3,12,9,0,6,0,11,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step143337 : Forces 14 118 14 [1,3,12,9,13,6,0,11,8,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143338 : Forces 14 118 14 [1,3,12,9,0,6,13,11,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step143339 : Forces 14 118 14 [1,3,12,9,0,6,0,11,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step103094 : Forces 14 118 13 [1,3,12,9,0,6,0,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step143336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143337⟩, True.intro⟩, step143338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103095 : Forces 14 118 13 [1,3,0,9,12,6,0,11,8,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step103096 : Forces 14 118 13 [1,3,0,9,0,6,12,11,8,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103097 : Forces 14 118 13 [1,3,0,9,0,6,0,11,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59914 : Forces 14 118 12 [1,3,0,9,0,6,0,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step103093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103094⟩, True.intro⟩, step103095⟩, True.intro⟩, step103096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59915 : Forces 14 118 12 [1,3,0,9,0,6,0,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32146 : Forces 14 118 11 [1,3,0,9,0,6,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step59910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59911⟩, True.intro⟩, step59912⟩, True.intro⟩, step59913⟩, step59914⟩, True.intro⟩, True.intro⟩, step59915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59916 : Forces 14 118 12 [1,3,0,9,0,6,0,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step59917 : Forces 14 118 12 [1,3,11,9,0,6,0,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step59918 : Forces 14 118 12 [1,3,0,9,11,6,0,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step59919 : Forces 14 118 12 [1,3,0,9,0,6,11,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step103098 : Forces 14 118 13 [1,3,0,9,0,6,0,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step103099 : Forces 14 118 13 [1,3,12,9,0,6,0,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step143340 : Forces 14 118 14 [1,3,0,9,12,6,0,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step143341 : Forces 14 118 14 [1,3,13,9,12,6,0,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step143342 : Forces 14 118 14 [1,3,0,9,12,6,13,11,8,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step143343 : Forces 14 118 14 [1,3,0,9,12,6,0,11,8,13,10,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step103100 : Forces 14 118 13 [1,3,0,9,12,6,0,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step143340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143342⟩, True.intro⟩, True.intro⟩, step143343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143344 : Forces 14 118 14 [1,3,0,9,0,6,12,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step143345 : Forces 14 118 14 [1,3,13,9,0,6,12,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step143346 : Forces 14 118 14 [1,3,0,9,13,6,12,11,8,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143347 : Forces 14 118 14 [1,3,0,9,0,6,12,11,8,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step103101 : Forces 14 118 13 [1,3,0,9,0,6,12,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step143344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143345⟩, True.intro⟩, step143346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103102 : Forces 14 118 13 [1,3,0,9,0,6,0,11,8,12,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step59920 : Forces 14 118 12 [1,3,0,9,0,6,0,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step103098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103099⟩, True.intro⟩, step103100⟩, True.intro⟩, step103101⟩, True.intro⟩, True.intro⟩, step103102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59921 : Forces 14 118 12 [1,3,0,9,0,6,0,0,8,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step32147 : Forces 14 118 11 [1,3,0,9,0,6,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step59916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59917⟩, True.intro⟩, step59918⟩, True.intro⟩, step59919⟩, step59920⟩, True.intro⟩, step59921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17402 : Forces 14 118 10 [1,3,0,9,0,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32142⟩, True.intro⟩, step32143⟩, True.intro⟩, step32144⟩, step32145⟩, True.intro⟩, step32146⟩, step32147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32148 : Forces 14 118 11 [1,3,0,0,9,6,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step32149 : Forces 14 118 11 [1,3,10,0,9,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e529444739c2108)] ?_
  decide +kernel

theorem step59922 : Forces 14 118 12 [1,3,0,10,9,6,0,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step59923 : Forces 14 118 12 [1,3,11,10,9,6,0,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step103103 : Forces 14 118 13 [1,3,0,10,9,6,11,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step103104 : Forces 14 118 13 [1,3,12,10,9,6,11,0,8,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step103105 : Forces 14 118 13 [1,3,0,10,9,6,11,12,8,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step143348 : Forces 14 118 14 [1,3,0,10,9,6,11,0,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143349 : Forces 14 118 14 [1,3,13,10,9,6,11,0,8,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143350 : Forces 14 118 14 [1,3,0,10,9,6,11,13,8,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143351 : Forces 14 118 14 [1,3,0,10,9,6,11,0,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103106 : Forces 14 118 13 [1,3,0,10,9,6,11,0,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step143348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143350⟩, True.intro⟩, True.intro⟩, step143351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103107 : Forces 14 118 13 [1,3,0,10,9,6,11,0,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59924 : Forces 14 118 12 [1,3,0,10,9,6,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103105⟩, True.intro⟩, step103106⟩, step103107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59925 : Forces 14 118 12 [1,3,0,10,9,6,0,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step59926 : Forces 14 118 12 [1,3,0,10,9,6,0,0,8,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step103108 : Forces 14 118 13 [1,3,0,10,9,6,0,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step103109 : Forces 14 118 13 [1,3,12,10,9,6,0,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step103110 : Forces 14 118 13 [1,3,0,10,9,6,12,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step143352 : Forces 14 118 14 [1,3,0,10,9,6,0,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step143353 : Forces 14 118 14 [1,3,13,10,9,6,0,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step143354 : Forces 14 118 14 [1,3,0,10,9,6,13,12,8,0,11,5,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step143355 : Forces 14 118 14 [1,3,0,10,9,6,0,12,8,13,11,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step103111 : Forces 14 118 13 [1,3,0,10,9,6,0,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step143352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143354⟩, True.intro⟩, True.intro⟩, step143355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143356 : Forces 14 118 14 [1,3,0,10,9,6,0,0,8,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step143357 : Forces 14 118 14 [1,3,13,10,9,6,0,0,8,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step143358 : Forces 14 118 14 [1,3,0,10,9,6,13,0,8,12,11,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step143359 : Forces 14 118 14 [1,3,0,10,9,6,0,13,8,12,11,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step103112 : Forces 14 118 13 [1,3,0,10,9,6,0,0,8,12,11,5,2] [] Required := by
  refine splitGap ?_ step143356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143358⟩, step143359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59927 : Forces 14 118 12 [1,3,0,10,9,6,0,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step103108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103110⟩, step103111⟩, True.intro⟩, step103112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32150 : Forces 14 118 11 [1,3,0,10,9,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59924⟩, step59925⟩, True.intro⟩, step59926⟩, step59927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59928 : Forces 14 118 12 [1,3,0,0,9,6,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step59929 : Forces 14 118 12 [1,3,11,0,9,6,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step103113 : Forces 14 118 13 [1,3,0,11,9,6,10,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step103114 : Forces 14 118 13 [1,3,12,11,9,6,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step103115 : Forces 14 118 13 [1,3,0,11,9,6,10,12,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step103116 : Forces 14 118 13 [1,3,0,11,9,6,10,0,8,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step143360 : Forces 14 118 14 [1,3,0,11,9,6,10,0,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step143361 : Forces 14 118 14 [1,3,13,11,9,6,10,0,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step166011 : Forces 14 118 15 [1,3,0,11,9,6,10,13,8,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166012 : Forces 14 118 15 [1,3,14,11,9,6,10,13,8,0,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step166013 : Forces 14 118 15 [1,3,0,11,9,6,10,13,8,14,12,5,2] [] Required := by
  refine collision 6 9 9 12 31 ?_
  decide +kernel

theorem step143362 : Forces 14 118 14 [1,3,0,11,9,6,10,13,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step166011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143363 : Forces 14 118 14 [1,3,0,11,9,6,10,0,8,13,12,5,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step103117 : Forces 14 118 13 [1,3,0,11,9,6,10,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step143360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143362⟩, True.intro⟩, step143363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59930 : Forces 14 118 12 [1,3,0,11,9,6,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103115⟩, True.intro⟩, step103116⟩, step103117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103118 : Forces 14 118 13 [1,3,0,0,9,6,10,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step103119 : Forces 14 118 13 [1,3,12,0,9,6,10,11,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step103120 : Forces 14 118 13 [1,3,0,12,9,6,10,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step143364 : Forces 14 118 14 [1,3,0,0,9,6,10,11,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143365 : Forces 14 118 14 [1,3,13,0,9,6,10,11,8,12,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143366 : Forces 14 118 14 [1,3,0,13,9,6,10,11,8,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143367 : Forces 14 118 14 [1,3,0,0,9,6,10,11,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103121 : Forces 14 118 13 [1,3,0,0,9,6,10,11,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step143364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143365⟩, step143366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103122 : Forces 14 118 13 [1,3,0,0,9,6,10,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59931 : Forces 14 118 12 [1,3,0,0,9,6,10,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103119⟩, step103120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103121⟩, step103122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103123 : Forces 14 118 13 [1,3,0,0,9,6,10,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step103124 : Forces 14 118 13 [1,3,12,0,9,6,10,0,8,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143368 : Forces 14 118 14 [1,3,0,12,9,6,10,0,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143369 : Forces 14 118 14 [1,3,13,12,9,6,10,0,8,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143370 : Forces 14 118 14 [1,3,0,12,9,6,10,13,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143371 : Forces 14 118 14 [1,3,0,12,9,6,10,0,8,11,13,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step103125 : Forces 14 118 13 [1,3,0,12,9,6,10,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step143368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143370⟩, True.intro⟩, True.intro⟩, step143371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143372 : Forces 14 118 14 [1,3,0,0,9,6,10,12,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143373 : Forces 14 118 14 [1,3,13,0,9,6,10,12,8,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143374 : Forces 14 118 14 [1,3,0,13,9,6,10,12,8,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step143375 : Forces 14 118 14 [1,3,0,0,9,6,10,12,8,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103126 : Forces 14 118 13 [1,3,0,0,9,6,10,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step143372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143373⟩, step143374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103127 : Forces 14 118 13 [1,3,0,0,9,6,10,0,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59932 : Forces 14 118 12 [1,3,0,0,9,6,10,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step103123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103124⟩, step103125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103126⟩, True.intro⟩, True.intro⟩, step103127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59933 : Forces 14 118 12 [1,3,0,0,9,6,10,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32151 : Forces 14 118 11 [1,3,0,0,9,6,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59929⟩, step59930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59931⟩, True.intro⟩, step59932⟩, step59933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59934 : Forces 14 118 12 [1,3,0,0,9,6,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step59935 : Forces 14 118 12 [1,3,11,0,9,6,0,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step59936 : Forces 14 118 12 [1,3,0,11,9,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step103128 : Forces 14 118 13 [1,3,0,0,9,6,11,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step103129 : Forces 14 118 13 [1,3,12,0,9,6,11,10,8,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step103130 : Forces 14 118 13 [1,3,0,12,9,6,11,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step143376 : Forces 14 118 14 [1,3,0,0,9,6,11,10,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143377 : Forces 14 118 14 [1,3,13,0,9,6,11,10,8,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143378 : Forces 14 118 14 [1,3,0,13,9,6,11,10,8,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143379 : Forces 14 118 14 [1,3,0,0,9,6,11,10,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103131 : Forces 14 118 13 [1,3,0,0,9,6,11,10,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step143376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143377⟩, step143378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103132 : Forces 14 118 13 [1,3,0,0,9,6,11,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step59937 : Forces 14 118 12 [1,3,0,0,9,6,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103129⟩, step103130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103131⟩, step103132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103133 : Forces 14 118 13 [1,3,0,0,9,6,0,10,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step103134 : Forces 14 118 13 [1,3,12,0,9,6,0,10,8,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step103135 : Forces 14 118 13 [1,3,0,12,9,6,0,10,8,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step103136 : Forces 14 118 13 [1,3,0,0,9,6,12,10,8,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step103137 : Forces 14 118 13 [1,3,0,0,9,6,0,10,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59938 : Forces 14 118 12 [1,3,0,0,9,6,0,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step103133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103134⟩, step103135⟩, True.intro⟩, True.intro⟩, step103136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59939 : Forces 14 118 12 [1,3,0,0,9,6,0,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32152 : Forces 14 118 11 [1,3,0,0,9,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59935⟩, step59936⟩, True.intro⟩, True.intro⟩, step59937⟩, True.intro⟩, True.intro⟩, step59938⟩, step59939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59940 : Forces 14 118 12 [1,3,0,0,9,6,0,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step59941 : Forces 14 118 12 [1,3,11,0,9,6,0,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step103138 : Forces 14 118 13 [1,3,0,11,9,6,0,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c834518828c2),(2,p 0xd9ab5154c839839ca24418820c2),(2,p 0xd5ac9a239cc1c318818c2)] ?_
  decide +kernel

theorem step103139 : Forces 14 118 13 [1,3,12,11,9,6,0,0,8,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step103140 : Forces 14 118 13 [1,3,0,11,9,6,12,0,8,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103141 : Forces 14 118 13 [1,3,0,11,9,6,0,12,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step143380 : Forces 14 118 14 [1,3,0,11,9,6,0,0,8,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step143381 : Forces 14 118 14 [1,3,13,11,9,6,0,0,8,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step143382 : Forces 14 118 14 [1,3,0,11,9,6,13,0,8,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step143383 : Forces 14 118 14 [1,3,0,11,9,6,0,13,8,10,12,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step103142 : Forces 14 118 13 [1,3,0,11,9,6,0,0,8,10,12,5,2] [] Required := by
  refine splitGap ?_ step143380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143382⟩, step143383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59942 : Forces 14 118 12 [1,3,0,11,9,6,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step103138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103140⟩, step103141⟩, True.intro⟩, True.intro⟩, step103142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103143 : Forces 14 118 13 [1,3,0,0,9,6,11,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step103144 : Forces 14 118 13 [1,3,12,0,9,6,11,0,8,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step143384 : Forces 14 118 14 [1,3,0,12,9,6,11,0,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143385 : Forces 14 118 14 [1,3,13,12,9,6,11,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143386 : Forces 14 118 14 [1,3,0,12,9,6,11,13,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143387 : Forces 14 118 14 [1,3,0,12,9,6,11,0,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step103145 : Forces 14 118 13 [1,3,0,12,9,6,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step143384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143386⟩, True.intro⟩, True.intro⟩, step143387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143388 : Forces 14 118 14 [1,3,0,0,9,6,11,12,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143389 : Forces 14 118 14 [1,3,13,0,9,6,11,12,8,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143390 : Forces 14 118 14 [1,3,0,13,9,6,11,12,8,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143391 : Forces 14 118 14 [1,3,0,0,9,6,11,12,8,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103146 : Forces 14 118 13 [1,3,0,0,9,6,11,12,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step143388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143389⟩, step143390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103147 : Forces 14 118 13 [1,3,0,0,9,6,11,0,8,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step59943 : Forces 14 118 12 [1,3,0,0,9,6,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step103143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103144⟩, step103145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103146⟩, True.intro⟩, True.intro⟩, step103147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103148 : Forces 14 118 13 [1,3,0,0,9,6,0,11,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step103149 : Forces 14 118 13 [1,3,12,0,9,6,0,11,8,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step103150 : Forces 14 118 13 [1,3,0,12,9,6,0,11,8,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step103151 : Forces 14 118 13 [1,3,0,0,9,6,12,11,8,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103152 : Forces 14 118 13 [1,3,0,0,9,6,0,11,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59944 : Forces 14 118 12 [1,3,0,0,9,6,0,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step103148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103149⟩, step103150⟩, True.intro⟩, True.intro⟩, step103151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59945 : Forces 14 118 12 [1,3,0,0,9,6,0,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32153 : Forces 14 118 11 [1,3,0,0,9,6,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step59940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59941⟩, step59942⟩, True.intro⟩, True.intro⟩, step59943⟩, step59944⟩, True.intro⟩, True.intro⟩, step59945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32154 : Forces 14 118 11 [1,3,0,0,9,6,0,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step17403 : Forces 14 118 10 [1,3,0,0,9,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32149⟩, step32150⟩, True.intro⟩, True.intro⟩, step32151⟩, step32152⟩, True.intro⟩, step32153⟩, step32154⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
