import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31987 : Forces 14 118 11 [1,3,0,8,0,6,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step31988 : Forces 14 118 11 [1,3,10,8,0,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step59358 : Forces 14 118 12 [1,3,0,8,10,6,0,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step59359 : Forces 14 118 12 [1,3,11,8,10,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step101899 : Forces 14 118 13 [1,3,0,8,10,6,11,9,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step101900 : Forces 14 118 13 [1,3,12,8,10,6,11,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step101901 : Forces 14 118 13 [1,3,0,8,10,6,11,9,12,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step142177 : Forces 14 118 14 [1,3,0,8,10,6,11,9,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142178 : Forces 14 118 14 [1,3,13,8,10,6,11,9,0,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142179 : Forces 14 118 14 [1,3,0,8,10,6,11,9,13,12,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step142180 : Forces 14 118 14 [1,3,0,8,10,6,11,9,0,12,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101902 : Forces 14 118 13 [1,3,0,8,10,6,11,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step142177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142179⟩, True.intro⟩, step142180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101903 : Forces 14 118 13 [1,3,0,8,10,6,11,9,0,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step59360 : Forces 14 118 12 [1,3,0,8,10,6,11,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step101899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101901⟩, step101902⟩, step101903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59361 : Forces 14 118 12 [1,3,0,8,10,6,0,9,11,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step101904 : Forces 14 118 13 [1,3,0,8,10,6,0,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step101905 : Forces 14 118 13 [1,3,12,8,10,6,0,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step101906 : Forces 14 118 13 [1,3,0,8,10,6,12,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step101907 : Forces 14 118 13 [1,3,0,8,10,6,0,9,12,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step142181 : Forces 14 118 14 [1,3,0,8,10,6,0,9,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step142182 : Forces 14 118 14 [1,3,13,8,10,6,0,9,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142183 : Forces 14 118 14 [1,3,0,8,10,6,13,9,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step142184 : Forces 14 118 14 [1,3,0,8,10,6,0,9,13,11,12,5,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step101908 : Forces 14 118 13 [1,3,0,8,10,6,0,9,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step142181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142183⟩, True.intro⟩, step142184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59362 : Forces 14 118 12 [1,3,0,8,10,6,0,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step101904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101906⟩, True.intro⟩, step101907⟩, True.intro⟩, step101908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59363 : Forces 14 118 12 [1,3,0,8,10,6,0,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step31989 : Forces 14 118 11 [1,3,0,8,10,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59360⟩, True.intro⟩, step59361⟩, step59362⟩, step59363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59364 : Forces 14 118 12 [1,3,0,8,0,6,10,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step59365 : Forces 14 118 12 [1,3,11,8,0,6,10,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step59366 : Forces 14 118 12 [1,3,0,8,11,6,10,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step101909 : Forces 14 118 13 [1,3,0,8,0,6,10,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step101910 : Forces 14 118 13 [1,3,12,8,0,6,10,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step101911 : Forces 14 118 13 [1,3,0,8,12,6,10,9,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step142185 : Forces 14 118 14 [1,3,0,8,0,6,10,9,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142186 : Forces 14 118 14 [1,3,13,8,0,6,10,9,11,12,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step142187 : Forces 14 118 14 [1,3,0,8,13,6,10,9,11,12,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step142188 : Forces 14 118 14 [1,3,0,8,0,6,10,9,11,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step101912 : Forces 14 118 13 [1,3,0,8,0,6,10,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step142185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142186⟩, True.intro⟩, step142187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101913 : Forces 14 118 13 [1,3,0,8,0,6,10,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59367 : Forces 14 118 12 [1,3,0,8,0,6,10,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step101909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101910⟩, True.intro⟩, step101911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101912⟩, step101913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101914 : Forces 14 118 13 [1,3,0,8,0,6,10,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step101915 : Forces 14 118 13 [1,3,12,8,0,6,10,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step142189 : Forces 14 118 14 [1,3,0,8,12,6,10,9,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142190 : Forces 14 118 14 [1,3,13,8,12,6,10,9,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step142191 : Forces 14 118 14 [1,3,0,8,12,6,10,9,13,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142192 : Forces 14 118 14 [1,3,0,8,12,6,10,9,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step101916 : Forces 14 118 13 [1,3,0,8,12,6,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step142189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142191⟩, True.intro⟩, step142192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142193 : Forces 14 118 14 [1,3,0,8,0,6,10,9,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142194 : Forces 14 118 14 [1,3,13,8,0,6,10,9,12,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step142195 : Forces 14 118 14 [1,3,0,8,13,6,10,9,12,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142196 : Forces 14 118 14 [1,3,0,8,0,6,10,9,12,11,13,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step101917 : Forces 14 118 13 [1,3,0,8,0,6,10,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step142193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142194⟩, True.intro⟩, step142195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101918 : Forces 14 118 13 [1,3,0,8,0,6,10,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59368 : Forces 14 118 12 [1,3,0,8,0,6,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step101914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101915⟩, True.intro⟩, step101916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101917⟩, True.intro⟩, step101918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59369 : Forces 14 118 12 [1,3,0,8,0,6,10,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step31990 : Forces 14 118 11 [1,3,0,8,0,6,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59365⟩, True.intro⟩, step59366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59367⟩, step59368⟩, step59369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59370 : Forces 14 118 12 [1,3,0,8,0,6,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step59371 : Forces 14 118 12 [1,3,11,8,0,6,0,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step59372 : Forces 14 118 12 [1,3,0,8,11,6,0,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step101919 : Forces 14 118 13 [1,3,0,8,0,6,11,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step101920 : Forces 14 118 13 [1,3,12,8,0,6,11,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step101921 : Forces 14 118 13 [1,3,0,8,12,6,11,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step142197 : Forces 14 118 14 [1,3,0,8,0,6,11,9,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142198 : Forces 14 118 14 [1,3,13,8,0,6,11,9,10,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142199 : Forces 14 118 14 [1,3,0,8,13,6,11,9,10,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step142200 : Forces 14 118 14 [1,3,0,8,0,6,11,9,10,12,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101922 : Forces 14 118 13 [1,3,0,8,0,6,11,9,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step142197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142198⟩, True.intro⟩, step142199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101923 : Forces 14 118 13 [1,3,0,8,0,6,11,9,10,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59373 : Forces 14 118 12 [1,3,0,8,0,6,11,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step101919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101920⟩, True.intro⟩, step101921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101922⟩, step101923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101924 : Forces 14 118 13 [1,3,0,8,0,6,0,9,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step101925 : Forces 14 118 13 [1,3,12,8,0,6,0,9,10,11,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51120e61a3148)] ?_
  decide +kernel

theorem step101926 : Forces 14 118 13 [1,3,0,8,12,6,0,9,10,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step101927 : Forces 14 118 13 [1,3,0,8,0,6,12,9,10,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step101928 : Forces 14 118 13 [1,3,0,8,0,6,0,9,10,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59374 : Forces 14 118 12 [1,3,0,8,0,6,0,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step101924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101925⟩, True.intro⟩, step101926⟩, True.intro⟩, step101927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101929 : Forces 14 118 13 [1,3,0,8,0,6,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step101930 : Forces 14 118 13 [1,3,12,8,0,6,0,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step101931 : Forces 14 118 13 [1,3,0,8,12,6,0,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step101932 : Forces 14 118 13 [1,3,0,8,0,6,12,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step142201 : Forces 14 118 14 [1,3,0,8,0,6,0,9,10,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step142202 : Forces 14 118 14 [1,3,13,8,0,6,0,9,10,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142203 : Forces 14 118 14 [1,3,0,8,13,6,0,9,10,12,11,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step142204 : Forces 14 118 14 [1,3,0,8,0,6,13,9,10,12,11,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step101933 : Forces 14 118 13 [1,3,0,8,0,6,0,9,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step142201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142202⟩, True.intro⟩, step142203⟩, True.intro⟩, step142204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59375 : Forces 14 118 12 [1,3,0,8,0,6,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step101929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101930⟩, True.intro⟩, step101931⟩, True.intro⟩, step101932⟩, True.intro⟩, True.intro⟩, step101933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31991 : Forces 14 118 11 [1,3,0,8,0,6,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step59370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59371⟩, True.intro⟩, step59372⟩, True.intro⟩, step59373⟩, True.intro⟩, True.intro⟩, step59374⟩, step59375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59376 : Forces 14 118 12 [1,3,0,8,0,6,0,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step59377 : Forces 14 118 12 [1,3,11,8,0,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad46cb4a0a9473111ca40c51862883142),(833,p 0x6cc5a8a94941120e61a3148),(417,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step101934 : Forces 14 118 13 [1,3,0,8,11,6,0,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step101935 : Forces 14 118 13 [1,3,12,8,11,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step142205 : Forces 14 118 14 [1,3,0,8,11,6,12,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142206 : Forces 14 118 14 [1,3,13,8,11,6,12,9,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step142207 : Forces 14 118 14 [1,3,0,8,11,6,12,9,13,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142208 : Forces 14 118 14 [1,3,0,8,11,6,12,9,0,10,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step101936 : Forces 14 118 13 [1,3,0,8,11,6,12,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step142205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142207⟩, True.intro⟩, step142208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101937 : Forces 14 118 13 [1,3,0,8,11,6,0,9,12,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step101938 : Forces 14 118 13 [1,3,0,8,11,6,0,9,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59378 : Forces 14 118 12 [1,3,0,8,11,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step101934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101936⟩, True.intro⟩, step101937⟩, True.intro⟩, step101938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101939 : Forces 14 118 13 [1,3,0,8,0,6,11,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step101940 : Forces 14 118 13 [1,3,12,8,0,6,11,9,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step101941 : Forces 14 118 13 [1,3,0,8,12,6,11,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step142209 : Forces 14 118 14 [1,3,0,8,0,6,11,9,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142210 : Forces 14 118 14 [1,3,13,8,0,6,11,9,12,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step142211 : Forces 14 118 14 [1,3,0,8,13,6,11,9,12,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142212 : Forces 14 118 14 [1,3,0,8,0,6,11,9,12,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101942 : Forces 14 118 13 [1,3,0,8,0,6,11,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step142209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142210⟩, True.intro⟩, step142211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101943 : Forces 14 118 13 [1,3,0,8,0,6,11,9,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step59379 : Forces 14 118 12 [1,3,0,8,0,6,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step101939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101940⟩, True.intro⟩, step101941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101942⟩, True.intro⟩, step101943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101944 : Forces 14 118 13 [1,3,0,8,0,6,0,9,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step101945 : Forces 14 118 13 [1,3,12,8,0,6,0,9,11,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step101946 : Forces 14 118 13 [1,3,0,8,12,6,0,9,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step101947 : Forces 14 118 13 [1,3,0,8,0,6,12,9,11,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step142213 : Forces 14 118 14 [1,3,0,8,0,6,0,9,11,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step142214 : Forces 14 118 14 [1,3,13,8,0,6,0,9,11,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142215 : Forces 14 118 14 [1,3,0,8,13,6,0,9,11,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step142216 : Forces 14 118 14 [1,3,0,8,0,6,13,9,11,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step101948 : Forces 14 118 13 [1,3,0,8,0,6,0,9,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step142213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142214⟩, True.intro⟩, step142215⟩, True.intro⟩, step142216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59380 : Forces 14 118 12 [1,3,0,8,0,6,0,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step101944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101945⟩, True.intro⟩, step101946⟩, True.intro⟩, step101947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101949 : Forces 14 118 13 [1,3,0,8,0,6,0,9,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step101950 : Forces 14 118 13 [1,3,12,8,0,6,0,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step101951 : Forces 14 118 13 [1,3,0,8,12,6,0,9,0,10,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step101952 : Forces 14 118 13 [1,3,0,8,0,6,12,9,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step101953 : Forces 14 118 13 [1,3,0,8,0,6,0,9,12,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step59381 : Forces 14 118 12 [1,3,0,8,0,6,0,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step101949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101950⟩, True.intro⟩, step101951⟩, True.intro⟩, step101952⟩, True.intro⟩, step101953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31992 : Forces 14 118 11 [1,3,0,8,0,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59377⟩, True.intro⟩, step59378⟩, True.intro⟩, step59379⟩, True.intro⟩, step59380⟩, True.intro⟩, step59381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59382 : Forces 14 118 12 [1,3,0,8,0,6,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step59383 : Forces 14 118 12 [1,3,11,8,0,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step59384 : Forces 14 118 12 [1,3,0,8,11,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step59385 : Forces 14 118 12 [1,3,0,8,0,6,11,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step101954 : Forces 14 118 13 [1,3,0,8,0,6,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step101955 : Forces 14 118 13 [1,3,12,8,0,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step101956 : Forces 14 118 13 [1,3,0,8,12,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step142217 : Forces 14 118 14 [1,3,0,8,0,6,12,9,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142218 : Forces 14 118 14 [1,3,13,8,0,6,12,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142219 : Forces 14 118 14 [1,3,0,8,13,6,12,9,11,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step165914 : Forces 14 118 15 [1,3,0,8,0,6,12,9,11,13,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step165915 : Forces 14 118 15 [1,3,14,8,0,6,12,9,11,13,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step165916 : Forces 14 118 15 [1,3,0,8,14,6,12,9,11,13,10,5,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step142220 : Forces 14 118 14 [1,3,0,8,0,6,12,9,11,13,10,5,2] [] Required := by
  refine splitGap ?_ step165914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165915⟩, True.intro⟩, step165916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101957 : Forces 14 118 13 [1,3,0,8,0,6,12,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step142217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142218⟩, True.intro⟩, step142219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142221 : Forces 14 118 14 [1,3,0,8,0,6,0,9,11,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step142222 : Forces 14 118 14 [1,3,13,8,0,6,0,9,11,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142223 : Forces 14 118 14 [1,3,0,8,13,6,0,9,11,12,10,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step142224 : Forces 14 118 14 [1,3,0,8,0,6,13,9,11,12,10,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step101958 : Forces 14 118 13 [1,3,0,8,0,6,0,9,11,12,10,5,2] [] Required := by
  refine splitGap ?_ step142221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142222⟩, True.intro⟩, step142223⟩, True.intro⟩, step142224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59386 : Forces 14 118 12 [1,3,0,8,0,6,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step101954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101955⟩, True.intro⟩, step101956⟩, True.intro⟩, step101957⟩, True.intro⟩, True.intro⟩, step101958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101959 : Forces 14 118 13 [1,3,0,8,0,6,0,9,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step101960 : Forces 14 118 13 [1,3,12,8,0,6,0,9,0,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step101961 : Forces 14 118 13 [1,3,0,8,12,6,0,9,0,11,10,5,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step101962 : Forces 14 118 13 [1,3,0,8,0,6,12,9,0,11,10,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step101963 : Forces 14 118 13 [1,3,0,8,0,6,0,9,12,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step59387 : Forces 14 118 12 [1,3,0,8,0,6,0,9,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step101959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101960⟩, True.intro⟩, step101961⟩, True.intro⟩, step101962⟩, True.intro⟩, step101963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31993 : Forces 14 118 11 [1,3,0,8,0,6,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step59382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59383⟩, True.intro⟩, step59384⟩, True.intro⟩, step59385⟩, True.intro⟩, step59386⟩, step59387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17372 : Forces 14 118 10 [1,3,0,8,0,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31988⟩, True.intro⟩, step31989⟩, True.intro⟩, step31990⟩, True.intro⟩, step31991⟩, step31992⟩, step31993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31994 : Forces 14 118 11 [1,3,0,8,0,6,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step31995 : Forces 14 118 11 [1,3,10,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(1667,p 0xdae52924d11ce61a2948),(1666,p 0xcaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step59388 : Forces 14 118 12 [1,3,0,8,10,6,0,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step59389 : Forces 14 118 12 [1,3,11,8,10,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step101964 : Forces 14 118 13 [1,3,0,8,10,6,11,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step101965 : Forces 14 118 13 [1,3,12,8,10,6,11,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step101966 : Forces 14 118 13 [1,3,0,8,10,6,11,12,9,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step142225 : Forces 14 118 14 [1,3,0,8,10,6,11,0,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142226 : Forces 14 118 14 [1,3,13,8,10,6,11,0,9,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step142227 : Forces 14 118 14 [1,3,0,8,10,6,11,13,9,12,0,5,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step142228 : Forces 14 118 14 [1,3,0,8,10,6,11,0,9,12,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step101967 : Forces 14 118 13 [1,3,0,8,10,6,11,0,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step142225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142227⟩, True.intro⟩, True.intro⟩, step142228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101968 : Forces 14 118 13 [1,3,0,8,10,6,11,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step59390 : Forces 14 118 12 [1,3,0,8,10,6,11,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step101964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101966⟩, True.intro⟩, step101967⟩, step101968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59391 : Forces 14 118 12 [1,3,0,8,10,6,0,11,9,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step101969 : Forces 14 118 13 [1,3,0,8,10,6,0,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c834518828c2),(2,p 0xd9ab5154c839839ca24418820c2),(2,p 0xd5ac9a239cc1c318818c2)] ?_
  decide +kernel

theorem step101970 : Forces 14 118 13 [1,3,12,8,10,6,0,0,9,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step101971 : Forces 14 118 13 [1,3,0,8,10,6,12,0,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step101972 : Forces 14 118 13 [1,3,0,8,10,6,0,12,9,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step142229 : Forces 14 118 14 [1,3,0,8,10,6,0,0,9,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step142230 : Forces 14 118 14 [1,3,13,8,10,6,0,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142231 : Forces 14 118 14 [1,3,0,8,10,6,13,0,9,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step142232 : Forces 14 118 14 [1,3,0,8,10,6,0,13,9,11,12,5,2] [] Required := by
  refine priced 9998 [(556,p 0xa94730939441c834618830c2),(277,p 0xa92730839439c834618830c2)] ?_
  decide +kernel

theorem step101973 : Forces 14 118 13 [1,3,0,8,10,6,0,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step142229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142231⟩, step142232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59392 : Forces 14 118 12 [1,3,0,8,10,6,0,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step101969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101971⟩, step101972⟩, True.intro⟩, True.intro⟩, step101973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59393 : Forces 14 118 12 [1,3,0,8,10,6,0,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step31996 : Forces 14 118 11 [1,3,0,8,10,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step59388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59390⟩, step59391⟩, True.intro⟩, step59392⟩, step59393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59394 : Forces 14 118 12 [1,3,0,8,0,6,10,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step59395 : Forces 14 118 12 [1,3,11,8,0,6,10,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(1429,p 0x6d7294926420e21061a3148),(1428,p 0x36a94a49321071a2948)] ?_
  decide +kernel

theorem step101974 : Forces 14 118 13 [1,3,0,8,11,6,10,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step101975 : Forces 14 118 13 [1,3,12,8,11,6,10,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step101976 : Forces 14 118 13 [1,3,0,8,11,6,10,12,9,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step142233 : Forces 14 118 14 [1,3,0,8,11,6,10,0,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142234 : Forces 14 118 14 [1,3,13,8,11,6,10,0,9,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step142235 : Forces 14 118 14 [1,3,0,8,11,6,10,13,9,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142236 : Forces 14 118 14 [1,3,0,8,11,6,10,0,9,12,13,5,2] [] Required := by
  refine collision 3 6 9 11 25 ?_
  decide +kernel

theorem step101977 : Forces 14 118 13 [1,3,0,8,11,6,10,0,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step142233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142235⟩, True.intro⟩, True.intro⟩, step142236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101978 : Forces 14 118 13 [1,3,0,8,11,6,10,0,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59396 : Forces 14 118 12 [1,3,0,8,11,6,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step101974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101976⟩, True.intro⟩, step101977⟩, step101978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101979 : Forces 14 118 13 [1,3,0,8,0,6,10,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step101980 : Forces 14 118 13 [1,3,12,8,0,6,10,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step101981 : Forces 14 118 13 [1,3,0,8,12,6,10,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step101982 : Forces 14 118 13 [1,3,0,8,0,6,10,11,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step142237 : Forces 14 118 14 [1,3,0,8,0,6,10,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142238 : Forces 14 118 14 [1,3,13,8,0,6,10,11,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142239 : Forces 14 118 14 [1,3,0,8,13,6,10,11,9,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step142240 : Forces 14 118 14 [1,3,0,8,0,6,10,11,9,13,12,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step101983 : Forces 14 118 13 [1,3,0,8,0,6,10,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step142237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142238⟩, True.intro⟩, step142239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59397 : Forces 14 118 12 [1,3,0,8,0,6,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step101979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101980⟩, True.intro⟩, step101981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101982⟩, step101983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101984 : Forces 14 118 13 [1,3,0,8,0,6,10,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step101985 : Forces 14 118 13 [1,3,12,8,0,6,10,0,9,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step101986 : Forces 14 118 13 [1,3,0,8,12,6,10,0,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step142241 : Forces 14 118 14 [1,3,0,8,0,6,10,12,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142242 : Forces 14 118 14 [1,3,13,8,0,6,10,12,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step142243 : Forces 14 118 14 [1,3,0,8,13,6,10,12,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142244 : Forces 14 118 14 [1,3,0,8,0,6,10,12,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step101987 : Forces 14 118 13 [1,3,0,8,0,6,10,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step142241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142242⟩, True.intro⟩, step142243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101988 : Forces 14 118 13 [1,3,0,8,0,6,10,0,9,11,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step59398 : Forces 14 118 12 [1,3,0,8,0,6,10,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step101984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101985⟩, True.intro⟩, step101986⟩, True.intro⟩, True.intro⟩, step101987⟩, True.intro⟩, True.intro⟩, step101988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59399 : Forces 14 118 12 [1,3,0,8,0,6,10,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step31997 : Forces 14 118 11 [1,3,0,8,0,6,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step59394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59395⟩, True.intro⟩, step59396⟩, True.intro⟩, True.intro⟩, step59397⟩, True.intro⟩, step59398⟩, step59399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59400 : Forces 14 118 12 [1,3,0,8,0,6,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step59401 : Forces 14 118 12 [1,3,11,8,0,6,0,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step59402 : Forces 14 118 12 [1,3,0,8,11,6,0,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step101989 : Forces 14 118 13 [1,3,0,8,0,6,11,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step101990 : Forces 14 118 13 [1,3,12,8,0,6,11,10,9,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xdae529229481a3148)] ?_
  decide +kernel

theorem step142245 : Forces 14 118 14 [1,3,0,8,12,6,11,10,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step142246 : Forces 14 118 14 [1,3,13,8,12,6,11,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step142247 : Forces 14 118 14 [1,3,0,8,12,6,11,10,9,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142248 : Forces 14 118 14 [1,3,0,8,12,6,11,10,9,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step101991 : Forces 14 118 13 [1,3,0,8,12,6,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step142245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142247⟩, step142248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101992 : Forces 14 118 13 [1,3,0,8,0,6,11,10,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step101993 : Forces 14 118 13 [1,3,0,8,0,6,11,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59403 : Forces 14 118 12 [1,3,0,8,0,6,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step101989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101990⟩, True.intro⟩, step101991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101992⟩, step101993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101994 : Forces 14 118 13 [1,3,0,8,0,6,0,10,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step101995 : Forces 14 118 13 [1,3,12,8,0,6,0,10,9,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step101996 : Forces 14 118 13 [1,3,0,8,12,6,0,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step142249 : Forces 14 118 14 [1,3,0,8,0,6,12,10,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step165917 : Forces 14 118 15 [1,3,13,8,0,6,12,10,9,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step165918 : Forces 14 118 15 [1,3,13,8,14,6,12,10,9,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step165919 : Forces 14 118 15 [1,3,13,8,0,6,12,10,9,11,14,5,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step142250 : Forces 14 118 14 [1,3,13,8,0,6,12,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step165917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142251 : Forces 14 118 14 [1,3,0,8,13,6,12,10,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step142252 : Forces 14 118 14 [1,3,0,8,0,6,12,10,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step101997 : Forces 14 118 13 [1,3,0,8,0,6,12,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step142249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142250⟩, True.intro⟩, step142251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101998 : Forces 14 118 13 [1,3,0,8,0,6,0,10,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59404 : Forces 14 118 12 [1,3,0,8,0,6,0,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step101994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101995⟩, True.intro⟩, step101996⟩, True.intro⟩, step101997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101999 : Forces 14 118 13 [1,3,0,8,0,6,0,10,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step102000 : Forces 14 118 13 [1,3,12,8,0,6,0,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102001 : Forces 14 118 13 [1,3,0,8,12,6,0,10,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step102002 : Forces 14 118 13 [1,3,0,8,0,6,12,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step142253 : Forces 14 118 14 [1,3,0,8,0,6,0,10,9,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step142254 : Forces 14 118 14 [1,3,13,8,0,6,0,10,9,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142255 : Forces 14 118 14 [1,3,0,8,13,6,0,10,9,12,11,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step142256 : Forces 14 118 14 [1,3,0,8,0,6,13,10,9,12,11,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step102003 : Forces 14 118 13 [1,3,0,8,0,6,0,10,9,12,11,5,2] [] Required := by
  refine splitGap ?_ step142253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142254⟩, True.intro⟩, step142255⟩, True.intro⟩, step142256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59405 : Forces 14 118 12 [1,3,0,8,0,6,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step101999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102000⟩, True.intro⟩, step102001⟩, True.intro⟩, step102002⟩, True.intro⟩, True.intro⟩, step102003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31998 : Forces 14 118 11 [1,3,0,8,0,6,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step59400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59401⟩, True.intro⟩, step59402⟩, True.intro⟩, step59403⟩, True.intro⟩, True.intro⟩, step59404⟩, step59405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59406 : Forces 14 118 12 [1,3,0,8,0,6,0,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step59407 : Forces 14 118 12 [1,3,11,8,0,6,0,0,9,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step59408 : Forces 14 118 12 [1,3,0,8,11,6,0,0,9,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step102004 : Forces 14 118 13 [1,3,0,8,0,6,11,0,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step142257 : Forces 14 118 14 [1,3,12,8,0,6,11,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step142258 : Forces 14 118 14 [1,3,12,8,13,6,11,0,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step142259 : Forces 14 118 14 [1,3,12,8,0,6,11,13,9,10,0,5,2] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step142260 : Forces 14 118 14 [1,3,12,8,0,6,11,0,9,10,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step102005 : Forces 14 118 13 [1,3,12,8,0,6,11,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step142257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142258⟩, True.intro⟩, True.intro⟩, step142259⟩, True.intro⟩, True.intro⟩, step142260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142261 : Forces 14 118 14 [1,3,0,8,12,6,11,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142262 : Forces 14 118 14 [1,3,13,8,12,6,11,0,9,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142263 : Forces 14 118 14 [1,3,0,8,12,6,11,13,9,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142264 : Forces 14 118 14 [1,3,0,8,12,6,11,0,9,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102006 : Forces 14 118 13 [1,3,0,8,12,6,11,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step142261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142263⟩, True.intro⟩, True.intro⟩, step142264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142265 : Forces 14 118 14 [1,3,0,8,0,6,11,12,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142266 : Forces 14 118 14 [1,3,13,8,0,6,11,12,9,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step142267 : Forces 14 118 14 [1,3,0,8,13,6,11,12,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step142268 : Forces 14 118 14 [1,3,0,8,0,6,11,12,9,10,13,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step102007 : Forces 14 118 13 [1,3,0,8,0,6,11,12,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step142265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142266⟩, True.intro⟩, step142267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102008 : Forces 14 118 13 [1,3,0,8,0,6,11,0,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59409 : Forces 14 118 12 [1,3,0,8,0,6,11,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step102004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102005⟩, True.intro⟩, step102006⟩, True.intro⟩, True.intro⟩, step102007⟩, True.intro⟩, True.intro⟩, step102008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102009 : Forces 14 118 13 [1,3,0,8,0,6,0,11,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step102010 : Forces 14 118 13 [1,3,12,8,0,6,0,11,9,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step102011 : Forces 14 118 13 [1,3,0,8,12,6,0,11,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step142269 : Forces 14 118 14 [1,3,0,8,0,6,12,11,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step165920 : Forces 14 118 15 [1,3,13,8,0,6,12,11,9,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step165921 : Forces 14 118 15 [1,3,13,8,14,6,12,11,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step165922 : Forces 14 118 15 [1,3,13,8,0,6,12,11,9,10,14,5,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step142270 : Forces 14 118 14 [1,3,13,8,0,6,12,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step165920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142271 : Forces 14 118 14 [1,3,0,8,13,6,12,11,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step142272 : Forces 14 118 14 [1,3,0,8,0,6,12,11,9,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102012 : Forces 14 118 13 [1,3,0,8,0,6,12,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step142269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142270⟩, True.intro⟩, step142271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102013 : Forces 14 118 13 [1,3,0,8,0,6,0,11,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59410 : Forces 14 118 12 [1,3,0,8,0,6,0,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step102009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102010⟩, True.intro⟩, step102011⟩, True.intro⟩, step102012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59411 : Forces 14 118 12 [1,3,0,8,0,6,0,0,9,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step31999 : Forces 14 118 11 [1,3,0,8,0,6,0,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step59406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59407⟩, True.intro⟩, step59408⟩, True.intro⟩, step59409⟩, step59410⟩, True.intro⟩, True.intro⟩, step59411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59412 : Forces 14 118 12 [1,3,0,8,0,6,0,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step59413 : Forces 14 118 12 [1,3,11,8,0,6,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step59414 : Forces 14 118 12 [1,3,0,8,11,6,0,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step59415 : Forces 14 118 12 [1,3,0,8,0,6,11,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step102014 : Forces 14 118 13 [1,3,0,8,0,6,0,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step102015 : Forces 14 118 13 [1,3,12,8,0,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step102016 : Forces 14 118 13 [1,3,0,8,12,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step142273 : Forces 14 118 14 [1,3,0,8,0,6,12,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142274 : Forces 14 118 14 [1,3,13,8,0,6,12,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step165923 : Forces 14 118 15 [1,3,0,8,13,6,12,11,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165924 : Forces 14 118 15 [1,3,14,8,13,6,12,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step165925 : Forces 14 118 15 [1,3,0,8,13,6,12,11,9,14,10,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step142275 : Forces 14 118 14 [1,3,0,8,13,6,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step165923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142276 : Forces 14 118 14 [1,3,0,8,0,6,12,11,9,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step102017 : Forces 14 118 13 [1,3,0,8,0,6,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step142273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142274⟩, True.intro⟩, step142275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102018 : Forces 14 118 13 [1,3,0,8,0,6,0,11,9,12,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step59416 : Forces 14 118 12 [1,3,0,8,0,6,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step102014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102015⟩, True.intro⟩, step102016⟩, True.intro⟩, step102017⟩, True.intro⟩, True.intro⟩, step102018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59417 : Forces 14 118 12 [1,3,0,8,0,6,0,0,9,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step32000 : Forces 14 118 11 [1,3,0,8,0,6,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step59412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59413⟩, True.intro⟩, step59414⟩, True.intro⟩, step59415⟩, step59416⟩, True.intro⟩, step59417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17373 : Forces 14 118 10 [1,3,0,8,0,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step31994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31995⟩, True.intro⟩, step31996⟩, True.intro⟩, step31997⟩, step31998⟩, True.intro⟩, step31999⟩, step32000⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
