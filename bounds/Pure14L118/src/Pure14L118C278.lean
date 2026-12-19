import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29049 : Forces 14 118 11 [1,3,0,6,0,8,0,5,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step29050 : Forces 14 118 11 [1,3,10,6,0,8,0,5,0,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step29051 : Forces 14 118 11 [1,3,0,6,10,8,0,5,0,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x6db6cb4a0a92730939441c834618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step53668 : Forces 14 118 12 [1,3,0,6,0,8,10,5,0,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step53669 : Forces 14 118 12 [1,3,11,6,0,8,10,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step53670 : Forces 14 118 12 [1,3,0,6,11,8,10,5,0,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step53671 : Forces 14 118 12 [1,3,0,6,0,8,10,5,11,0,0,7,2] [] Required := by
  refine priced 10003 [(278,p 0x36d9aa48d5205a8e294626494834618830c2),(278,p 0xdb6529229481e314824418820c2),(833,p 0xdb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step53672 : Forces 14 118 12 [1,3,0,6,0,8,10,5,0,11,0,7,2] [] Required := by
  refine priced 9996 [(222,p 0x366ad46cd4a05a4e292626414834618830c2),(111,p 0x366ad46cb4a0524e292626414834618830c2),(1000,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53673 : Forces 14 118 12 [1,3,0,6,0,8,10,5,0,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step29052 : Forces 14 118 11 [1,3,0,6,0,8,10,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step53668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53669⟩, True.intro⟩, step53670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53671⟩, step53672⟩, step53673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53674 : Forces 14 118 12 [1,3,0,6,0,8,0,5,10,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step53675 : Forces 14 118 12 [1,3,11,6,0,8,0,5,10,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step53676 : Forces 14 118 12 [1,3,0,6,11,8,0,5,10,0,0,7,2] [] Required := by
  refine priced 10003 [(75,p 0x36d9aa48d520a94730939449c83c618830c2),(527,p 0x36d9aa48d520a94730939441c834618830c2),(225,p 0x36d96a48a520992730839439c834618830c2)] ?_
  decide +kernel

theorem step53677 : Forces 14 118 12 [1,3,0,6,0,8,11,5,10,0,0,7,2] [] Required := by
  refine priced 10003 [(278,p 0x36d9aa48d5205a8e294626494834618830c2),(278,p 0xdb6529229481e314824418820c2),(833,p 0xdb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step53678 : Forces 14 118 12 [1,3,0,6,0,8,0,5,10,11,0,7,2] [] Required := by
  refine priced 10002 [(461,p 0x366ad435691ab41728e626414834618830c2),(92,p 0x1b356a16b49324e61a31482c418820c2),(230,p 0x1b356a16b49320e61a31482c418820c2),(93,p 0x1b356a16b49320e61a314824418820c2),(276,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step93272 : Forces 14 118 13 [1,3,0,6,0,8,0,5,10,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93273 : Forces 14 118 13 [1,3,12,6,0,8,0,5,10,0,11,7,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step93274 : Forces 14 118 13 [1,3,0,6,12,8,0,5,10,0,11,7,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step93275 : Forces 14 118 13 [1,3,0,6,0,8,12,5,10,0,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step93276 : Forces 14 118 13 [1,3,0,6,0,8,0,5,10,12,11,7,2] [] Required := by
  refine priced 10003 [(556,p 0x1528e622394834618830c2),(555,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step53679 : Forces 14 118 12 [1,3,0,6,0,8,0,5,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step93272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93273⟩, True.intro⟩, step93274⟩, True.intro⟩, step93275⟩, True.intro⟩, True.intro⟩, step93276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29053 : Forces 14 118 11 [1,3,0,6,0,8,0,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step53674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53675⟩, True.intro⟩, step53676⟩, True.intro⟩, step53677⟩, True.intro⟩, True.intro⟩, step53678⟩, step53679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29054 : Forces 14 118 11 [1,3,0,6,0,8,0,5,0,10,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step53680 : Forces 14 118 12 [1,3,0,6,0,8,0,5,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step53681 : Forces 14 118 12 [1,3,11,6,0,8,0,5,0,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step53682 : Forces 14 118 12 [1,3,0,6,11,8,0,5,0,0,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step53683 : Forces 14 118 12 [1,3,0,6,0,8,11,5,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step93277 : Forces 14 118 13 [1,3,0,6,0,8,0,5,11,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93278 : Forces 14 118 13 [1,3,12,6,0,8,0,5,11,0,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step93279 : Forces 14 118 13 [1,3,0,6,12,8,0,5,11,0,10,7,2] [] Required := by
  refine priced 9998 [(727,p 0xd9aa48d520a92730939441c834618830c2),(182,p 0x1729492641cc2c418820c2)] ?_
  decide +kernel

theorem step93280 : Forces 14 118 13 [1,3,0,6,0,8,12,5,11,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93281 : Forces 14 118 13 [1,3,0,6,0,8,0,5,11,12,10,7,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step53684 : Forces 14 118 12 [1,3,0,6,0,8,0,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step93277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93278⟩, True.intro⟩, step93279⟩, True.intro⟩, step93280⟩, True.intro⟩, True.intro⟩, step93281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93282 : Forces 14 118 13 [1,3,0,6,0,8,0,5,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step93283 : Forces 14 118 13 [1,3,12,6,0,8,0,5,0,11,10,7,2] [] Required := by
  refine collision 1 4 9 11 21 ?_
  decide +kernel

theorem step136247 : Forces 14 118 14 [1,3,0,6,12,8,0,5,0,11,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step136248 : Forces 14 118 14 [1,3,13,6,12,8,0,5,0,11,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step136249 : Forces 14 118 14 [1,3,0,6,12,8,13,5,0,11,10,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step136250 : Forces 14 118 14 [1,3,0,6,12,8,0,5,13,11,10,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step93284 : Forces 14 118 13 [1,3,0,6,12,8,0,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step136247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136249⟩, True.intro⟩, step136250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93285 : Forces 14 118 13 [1,3,0,6,0,8,12,5,0,11,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93286 : Forces 14 118 13 [1,3,0,6,0,8,0,5,12,11,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step53685 : Forces 14 118 12 [1,3,0,6,0,8,0,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step93282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93283⟩, True.intro⟩, step93284⟩, True.intro⟩, step93285⟩, True.intro⟩, step93286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29055 : Forces 14 118 11 [1,3,0,6,0,8,0,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step53680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53681⟩, True.intro⟩, step53682⟩, True.intro⟩, step53683⟩, True.intro⟩, step53684⟩, step53685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15466 : Forces 14 118 10 [1,3,0,6,0,8,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step29049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29050⟩, True.intro⟩, step29051⟩, True.intro⟩, step29052⟩, True.intro⟩, step29053⟩, step29054⟩, step29055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7485 : Forces 14 118 9 [1,3,0,6,0,8,0,5,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15466
  decide +kernel

theorem step29056 : Forces 14 118 11 [1,3,0,6,0,0,8,5,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step29057 : Forces 14 118 11 [1,3,10,6,0,0,8,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step29058 : Forces 14 118 11 [1,3,0,6,10,0,8,5,0,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831441882c518828c2),(556,p 0x6db5ca4a0524e4c831439882c518828c2),(185,p 0x6db5ca4a0524e44731439882c518828c2),(185,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step53686 : Forces 14 118 12 [1,3,0,6,0,10,8,5,0,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step53687 : Forces 14 118 12 [1,3,11,6,0,10,8,5,0,0,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x36daa5250292712931120a40e51862883142),(9,p 0x6d54c94a0314a)] ?_
  decide +kernel

theorem step53688 : Forces 14 118 12 [1,3,0,6,11,10,8,5,0,0,0,7,2] [] Required := by
  refine priced 10002 [(476,p 0x1b6d729281493894984a4a2c518828c2),(953,p 0x6db54a4a04a4e24418820c2),(952,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step53689 : Forces 14 118 12 [1,3,0,6,0,10,8,5,11,0,0,7,2] [] Required := by
  refine priced 10003 [(278,p 0x36d9aa48d5205a8e294626494834618830c2),(278,p 0xdb6529229481e314824418820c2),(833,p 0xdb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step53690 : Forces 14 118 12 [1,3,0,6,0,10,8,5,0,11,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53691 : Forces 14 118 12 [1,3,0,6,0,10,8,5,0,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step29059 : Forces 14 118 11 [1,3,0,6,0,10,8,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step53686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53687⟩, True.intro⟩, step53688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53689⟩, step53690⟩, step53691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53692 : Forces 14 118 12 [1,3,0,6,0,0,8,5,10,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step53693 : Forces 14 118 12 [1,3,11,6,0,0,8,5,10,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step53694 : Forces 14 118 12 [1,3,0,6,11,0,8,5,10,0,0,7,2] [] Required := by
  refine priced 10003 [(513,p 0x36d9aa48b520528e4c831441882c518828c2),(513,p 0x36d96a48a520528e4c831439882c518828c2),(128,p 0x1b54a524398c24418820c2)] ?_
  decide +kernel

theorem step93287 : Forces 14 118 13 [1,3,0,6,0,11,8,5,10,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step93288 : Forces 14 118 13 [1,3,12,6,0,11,8,5,10,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step93289 : Forces 14 118 13 [1,3,0,6,12,11,8,5,10,0,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step93290 : Forces 14 118 13 [1,3,0,6,0,11,8,5,10,12,0,7,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(444,p 0x366ad42d691e314824418820c2),(222,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step93291 : Forces 14 118 13 [1,3,0,6,0,11,8,5,10,0,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step53695 : Forces 14 118 12 [1,3,0,6,0,11,8,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step93287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93288⟩, True.intro⟩, step93289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93290⟩, step93291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53696 : Forces 14 118 12 [1,3,0,6,0,0,8,5,10,11,0,7,2] [] Required := by
  refine priced 10001 [(684,p 0x1b356a1ab48b5a09a239482c518828c2),(85,p 0xd9ab50b5a49a239482c518828c2),(257,p 0x6cd5a899e314824418820c2),(256,p 0x6cb5a889e294824418820c2)] ?_
  decide +kernel

theorem step93292 : Forces 14 118 13 [1,3,0,6,0,0,8,5,10,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step93293 : Forces 14 118 13 [1,3,12,6,0,0,8,5,10,0,11,7,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step93294 : Forces 14 118 13 [1,3,0,6,12,0,8,5,10,0,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step93295 : Forces 14 118 13 [1,3,0,6,0,12,8,5,10,0,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step93296 : Forces 14 118 13 [1,3,0,6,0,0,8,5,10,12,11,7,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step53697 : Forces 14 118 12 [1,3,0,6,0,0,8,5,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step93292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93293⟩, True.intro⟩, step93294⟩, step93295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29060 : Forces 14 118 11 [1,3,0,6,0,0,8,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step53692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53693⟩, True.intro⟩, step53694⟩, step53695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53696⟩, step53697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53698 : Forces 14 118 12 [1,3,0,6,0,0,8,5,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step53699 : Forces 14 118 12 [1,3,11,6,0,0,8,5,0,10,0,7,2] [] Required := by
  refine priced 10001 [(108,p 0x366ad45ca4a0524e4d11ca40a51852882942),(215,p 0x366ad45ca4a0524e44f18a40a51852882942),(107,p 0x366ad454a4a0524e44f18a40a51852882942),(430,p 0xd9ab51529281293913c62902946),(215,p 0xd9ab51529281293913c52902946),(108,p 0x6cd5a8a94940949c89e2948),(322,p 0x6cb5a8a94940949c89e2948),(323,p 0x6cb5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step53700 : Forces 14 118 12 [1,3,0,6,11,0,8,5,0,10,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad46cb4a0524e4c831441882c518828c2),(278,p 0x366ad464a4a0524e4c831441882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step53701 : Forces 14 118 12 [1,3,0,6,0,11,8,5,0,10,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53702 : Forces 14 118 12 [1,3,0,6,0,0,8,5,11,10,0,7,2] [] Required := by
  refine priced 10001 [(684,p 0x1b356a1ab48b5a09a239482c518828c2),(85,p 0xd9ab50b5a49a239482c518828c2),(257,p 0x6cd5a899e314824418820c2),(256,p 0x6cb5a889e294824418820c2)] ?_
  decide +kernel

theorem step53703 : Forces 14 118 12 [1,3,0,6,0,0,8,5,0,10,11,7,2] [] Required := by
  refine priced 10002 [(392,p 0xd96940a49c9a241482c518828c2),(196,p 0xc96940a49c8a239482c518828c2),(687,p 0xa94940949c89e314824418820c2),(98,p 0xa94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step29061 : Forces 14 118 11 [1,3,0,6,0,0,8,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step53698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53699⟩, True.intro⟩, step53700⟩, step53701⟩, True.intro⟩, True.intro⟩, step53702⟩, True.intro⟩, step53703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53704 : Forces 14 118 12 [1,3,0,6,0,0,8,5,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step53705 : Forces 14 118 12 [1,3,11,6,0,0,8,5,0,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step53706 : Forces 14 118 12 [1,3,0,6,11,0,8,5,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step53707 : Forces 14 118 12 [1,3,0,6,0,11,8,5,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step93297 : Forces 14 118 13 [1,3,0,6,0,0,8,5,11,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step93298 : Forces 14 118 13 [1,3,12,6,0,0,8,5,11,0,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step162690 : Forces 14 118 15 [1,3,0,6,12,0,8,5,11,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162691 : Forces 14 118 15 [1,3,14,6,12,0,8,5,11,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174507 : Forces 14 118 16 [1,3,0,6,12,14,8,5,11,0,10,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174508 : Forces 14 118 16 [1,3,15,6,12,14,8,5,11,0,10,7,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174509 : Forces 14 118 16 [1,3,0,6,12,14,8,5,11,15,10,7,2] [] Required := by
  refine collision 4 7 9 13 34 ?_
  decide +kernel

theorem step162692 : Forces 14 118 15 [1,3,0,6,12,14,8,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step174507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162693 : Forces 14 118 15 [1,3,0,6,12,0,8,5,11,14,10,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step136251 : Forces 14 118 14 [1,3,0,6,12,0,8,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step162690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162691⟩, True.intro⟩, True.intro⟩, step162692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93299 : Forces 14 118 13 [1,3,0,6,12,0,8,5,11,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step136251
  decide +kernel

theorem step162694 : Forces 14 118 15 [1,3,0,6,0,12,8,5,11,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162695 : Forces 14 118 15 [1,3,14,6,0,12,8,5,11,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162696 : Forces 14 118 15 [1,3,0,6,14,12,8,5,11,0,10,7,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step162697 : Forces 14 118 15 [1,3,0,6,0,12,8,5,11,14,10,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step136252 : Forces 14 118 14 [1,3,0,6,0,12,8,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step162694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162695⟩, True.intro⟩, step162696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93300 : Forces 14 118 13 [1,3,0,6,0,12,8,5,11,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step136252
  decide +kernel

theorem step93301 : Forces 14 118 13 [1,3,0,6,0,0,8,5,11,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step53708 : Forces 14 118 12 [1,3,0,6,0,0,8,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step93297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93298⟩, True.intro⟩, step93299⟩, step93300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93302 : Forces 14 118 13 [1,3,0,6,0,0,8,5,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step93303 : Forces 14 118 13 [1,3,12,6,0,0,8,5,0,11,10,7,2] [] Required := by
  refine collision 1 4 9 11 21 ?_
  decide +kernel

theorem step162698 : Forces 14 118 15 [1,3,0,6,12,0,8,5,0,11,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162699 : Forces 14 118 15 [1,3,14,6,12,0,8,5,0,11,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162700 : Forces 14 118 15 [1,3,0,6,12,14,8,5,0,11,10,7,2] [] Required := by
  refine priced 10002 [(476,p 0xd96940a49c4a4c2c518828c2),(953,p 0x54a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step162701 : Forces 14 118 15 [1,3,0,6,12,0,8,5,14,11,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step136253 : Forces 14 118 14 [1,3,0,6,12,0,8,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step162698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162699⟩, True.intro⟩, True.intro⟩, step162700⟩, True.intro⟩, True.intro⟩, step162701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93304 : Forces 14 118 13 [1,3,0,6,12,0,8,5,0,11,10,7,2] [] Required := by
  refine advance 6 8 ?_ step136253
  decide +kernel

theorem step93305 : Forces 14 118 13 [1,3,0,6,0,12,8,5,0,11,10,7,2] [] Required := by
  refine priced 10002 [(476,p 0x6cb4a0524e25262241482c518828c2),(953,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step93306 : Forces 14 118 13 [1,3,0,6,0,0,8,5,12,11,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step53709 : Forces 14 118 12 [1,3,0,6,0,0,8,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step93302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93303⟩, True.intro⟩, step93304⟩, step93305⟩, True.intro⟩, True.intro⟩, step93306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29062 : Forces 14 118 11 [1,3,0,6,0,0,8,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step53704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53705⟩, True.intro⟩, step53706⟩, step53707⟩, True.intro⟩, True.intro⟩, step53708⟩, step53709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15467 : Forces 14 118 10 [1,3,0,6,0,0,8,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step29056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29057⟩, True.intro⟩, step29058⟩, step29059⟩, True.intro⟩, True.intro⟩, step29060⟩, step29061⟩, step29062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7486 : Forces 14 118 9 [1,3,0,6,0,0,8,5,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15467
  decide +kernel

theorem step29063 : Forces 14 118 11 [1,3,0,6,0,0,0,5,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step29064 : Forces 14 118 11 [1,3,10,6,0,0,0,5,8,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step53710 : Forces 14 118 12 [1,3,0,6,10,0,0,5,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step53711 : Forces 14 118 12 [1,3,11,6,10,0,0,5,8,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step53712 : Forces 14 118 12 [1,3,0,6,10,11,0,5,8,0,0,7,2] [] Required := by
  refine priced 10003 [(75,p 0x36d9aa48d520a94730939449c83c618830c2),(527,p 0x36d9aa48d520a94730939441c834618830c2),(225,p 0x36d96a48a520992730839439c834618830c2)] ?_
  decide +kernel

theorem step53713 : Forces 14 118 12 [1,3,0,6,10,0,11,5,8,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step53714 : Forces 14 118 12 [1,3,0,6,10,0,0,5,8,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step93307 : Forces 14 118 13 [1,3,0,6,10,0,0,5,8,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step93308 : Forces 14 118 13 [1,3,12,6,10,0,0,5,8,0,11,7,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step93309 : Forces 14 118 13 [1,3,0,6,10,12,0,5,8,0,11,7,2] [] Required := by
  refine priced 9998 [(727,p 0xd9aa48d520a92730939441c834618830c2),(182,p 0x1729492641cc2c418820c2)] ?_
  decide +kernel

theorem step162702 : Forces 14 118 15 [1,3,0,6,10,0,12,5,8,0,11,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162703 : Forces 14 118 15 [1,3,14,6,10,0,12,5,8,0,11,7,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step162704 : Forces 14 118 15 [1,3,0,6,10,14,12,5,8,0,11,7,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520528e34618830c2),(416,p 0xd9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step162705 : Forces 14 118 15 [1,3,0,6,10,0,12,5,8,14,11,7,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step136254 : Forces 14 118 14 [1,3,0,6,10,0,12,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step162702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162703⟩, True.intro⟩, True.intro⟩, step162704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93310 : Forces 14 118 13 [1,3,0,6,10,0,12,5,8,0,11,7,2] [] Required := by
  refine advance 7 9 ?_ step136254
  decide +kernel

theorem step93311 : Forces 14 118 13 [1,3,0,6,10,0,0,5,8,12,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53715 : Forces 14 118 12 [1,3,0,6,10,0,0,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step93307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93308⟩, True.intro⟩, True.intro⟩, step93309⟩, step93310⟩, True.intro⟩, True.intro⟩, step93311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29065 : Forces 14 118 11 [1,3,0,6,10,0,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step53710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53711⟩, True.intro⟩, True.intro⟩, step53712⟩, step53713⟩, True.intro⟩, True.intro⟩, step53714⟩, step53715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53716 : Forces 14 118 12 [1,3,0,6,0,10,0,5,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step53717 : Forces 14 118 12 [1,3,11,6,0,10,0,5,8,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step53718 : Forces 14 118 12 [1,3,0,6,11,10,0,5,8,0,0,7,2] [] Required := by
  refine priced 10003 [(75,p 0x36d9aa48d520a94730939449c83c618830c2),(527,p 0x36d9aa48d520a94730939441c834618830c2),(225,p 0x36d96a48a520992730839439c834618830c2)] ?_
  decide +kernel

theorem step53719 : Forces 14 118 12 [1,3,0,6,0,10,11,5,8,0,0,7,2] [] Required := by
  refine priced 9996 [(370,p 0x36d9aa48d5205a8e294626494834618830c2),(371,p 0xdb6529229481e314824418820c2),(555,p 0xdae529229481a314824418820c2)] ?_
  decide +kernel

theorem step53720 : Forces 14 118 12 [1,3,0,6,0,10,0,5,8,11,0,7,2] [] Required := by
  refine priced 10002 [(461,p 0x366ad435691ab41728e626414834618830c2),(92,p 0x1b356a16b49324e61a31482c418820c2),(230,p 0x1b356a16b49320e61a31482c418820c2),(93,p 0x1b356a16b49320e61a314824418820c2),(276,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step93312 : Forces 14 118 13 [1,3,0,6,0,10,0,5,8,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93313 : Forces 14 118 13 [1,3,12,6,0,10,0,5,8,0,11,7,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step93314 : Forces 14 118 13 [1,3,0,6,12,10,0,5,8,0,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step93315 : Forces 14 118 13 [1,3,0,6,0,10,12,5,8,0,11,7,2] [] Required := by
  refine priced 42 [(2,p 0xd9aa48d5205a8e294626414834618830c2),(3,p 0x2e529229481a314824418820c2)] ?_
  decide +kernel

theorem step93316 : Forces 14 118 13 [1,3,0,6,0,10,0,5,8,12,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53721 : Forces 14 118 12 [1,3,0,6,0,10,0,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step93312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93313⟩, True.intro⟩, step93314⟩, True.intro⟩, step93315⟩, True.intro⟩, True.intro⟩, step93316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29066 : Forces 14 118 11 [1,3,0,6,0,10,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step53716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53717⟩, True.intro⟩, step53718⟩, True.intro⟩, step53719⟩, True.intro⟩, True.intro⟩, step53720⟩, step53721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53722 : Forces 14 118 12 [1,3,0,6,0,0,10,5,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step53723 : Forces 14 118 12 [1,3,11,6,0,0,10,5,8,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step93317 : Forces 14 118 13 [1,3,0,6,11,0,10,5,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step93318 : Forces 14 118 13 [1,3,12,6,11,0,10,5,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step93319 : Forces 14 118 13 [1,3,0,6,11,12,10,5,8,0,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step93320 : Forces 14 118 13 [1,3,0,6,11,0,10,5,8,12,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0x1b356a1ab48c5a05ace4c831439882c518828c2),(833,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step162706 : Forces 14 118 15 [1,3,0,6,11,0,10,5,8,0,12,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162707 : Forces 14 118 15 [1,3,14,6,11,0,10,5,8,0,12,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step162708 : Forces 14 118 15 [1,3,0,6,11,14,10,5,8,0,12,7,2] [] Required := by
  refine priced 10001 [(893,p 0xd9aa48b520528e34518828c2),(178,p 0x529424418820c2)] ?_
  decide +kernel

theorem step162709 : Forces 14 118 15 [1,3,0,6,11,0,10,5,8,14,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step136255 : Forces 14 118 14 [1,3,0,6,11,0,10,5,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step162706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162707⟩, True.intro⟩, True.intro⟩, step162708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93321 : Forces 14 118 13 [1,3,0,6,11,0,10,5,8,0,12,7,2] [] Required := by
  refine advance 7 9 ?_ step136255
  decide +kernel

theorem step53724 : Forces 14 118 12 [1,3,0,6,11,0,10,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step93317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93318⟩, True.intro⟩, True.intro⟩, step93319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93320⟩, step93321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53725 : Forces 14 118 12 [1,3,0,6,0,11,10,5,8,0,0,7,2] [] Required := by
  refine priced 42 [(2,p 0x36d9aa48d5205a8e294626494834618830c2),(1,p 0xdae529229481a314824418820c2),(2,p 0xdae529229481a294824418820c2)] ?_
  decide +kernel

theorem step53726 : Forces 14 118 12 [1,3,0,6,0,0,10,5,8,11,0,7,2] [] Required := by
  refine priced 10001 [(684,p 0x1b356a1ab48b5a09a239482c518828c2),(85,p 0xd9ab50b5a49a239482c518828c2),(257,p 0x6cd5a899e314824418820c2),(256,p 0x6cb5a889e294824418820c2)] ?_
  decide +kernel

theorem step93322 : Forces 14 118 13 [1,3,0,6,0,0,10,5,8,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step93323 : Forces 14 118 13 [1,3,12,6,0,0,10,5,8,0,11,7,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step93324 : Forces 14 118 13 [1,3,0,6,12,0,10,5,8,0,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step162710 : Forces 14 118 15 [1,3,0,6,0,12,10,5,8,0,11,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162711 : Forces 14 118 15 [1,3,14,6,0,12,10,5,8,0,11,7,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step162712 : Forces 14 118 15 [1,3,0,6,14,12,10,5,8,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step162713 : Forces 14 118 15 [1,3,0,6,0,12,10,5,8,14,11,7,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step136256 : Forces 14 118 14 [1,3,0,6,0,12,10,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step162710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162711⟩, True.intro⟩, step162712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93325 : Forces 14 118 13 [1,3,0,6,0,12,10,5,8,0,11,7,2] [] Required := by
  refine advance 7 9 ?_ step136256
  decide +kernel

theorem step93326 : Forces 14 118 13 [1,3,0,6,0,0,10,5,8,12,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53727 : Forces 14 118 12 [1,3,0,6,0,0,10,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step93322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93323⟩, True.intro⟩, step93324⟩, step93325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29067 : Forces 14 118 11 [1,3,0,6,0,0,10,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step53722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53723⟩, True.intro⟩, step53724⟩, step53725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53726⟩, step53727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29068 : Forces 14 118 11 [1,3,0,6,0,0,0,5,8,10,0,7,2] [] Required := by
  refine priced 10002 [(300,p 0x6cd5a86ad235682eaa6414834618830c2),(86,p 0x6cd5a86ad235682aaa2414834618830c2),(129,p 0x6cd5a86ad235682a9a2394834518828c2),(86,p 0x6cd5a86ad22d682a9a2394834518828c2),(129,p 0x6cd5a86ad22d682a99a31482c518828c2),(343,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step53728 : Forces 14 118 12 [1,3,0,6,0,0,0,5,8,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step53729 : Forces 14 118 12 [1,3,11,6,0,0,0,5,8,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step53730 : Forces 14 118 12 [1,3,0,6,11,0,0,5,8,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step93327 : Forces 14 118 13 [1,3,0,6,0,11,0,5,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93328 : Forces 14 118 13 [1,3,12,6,0,11,0,5,8,0,10,7,2] [] Required := by
  refine priced 10001 [(1429,p 0xb94a4911ce61a2948),(1428,p 0x2e529220e7162948),(1429,p 0x14a50839c294a)] ?_
  decide +kernel

theorem step93329 : Forces 14 118 13 [1,3,0,6,12,11,0,5,8,0,10,7,2] [] Required := by
  refine priced 9998 [(727,p 0xd9aa48d520a92730939441c834618830c2),(182,p 0x1729492641cc2c418820c2)] ?_
  decide +kernel

theorem step93330 : Forces 14 118 13 [1,3,0,6,0,11,12,5,8,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93331 : Forces 14 118 13 [1,3,0,6,0,11,0,5,8,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step53731 : Forces 14 118 12 [1,3,0,6,0,11,0,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step93327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93328⟩, True.intro⟩, step93329⟩, True.intro⟩, step93330⟩, True.intro⟩, True.intro⟩, step93331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93332 : Forces 14 118 13 [1,3,0,6,0,0,11,5,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step93333 : Forces 14 118 13 [1,3,12,6,0,0,11,5,8,0,10,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step162714 : Forces 14 118 15 [1,3,0,6,12,0,11,5,8,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162715 : Forces 14 118 15 [1,3,14,6,12,0,11,5,8,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174510 : Forces 14 118 16 [1,3,0,6,12,14,11,5,8,0,10,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174511 : Forces 14 118 16 [1,3,15,6,12,14,11,5,8,0,10,7,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174512 : Forces 14 118 16 [1,3,0,6,12,14,11,5,8,15,10,7,2] [] Required := by
  refine collision 3 6 9 12 32 ?_
  decide +kernel

theorem step162716 : Forces 14 118 15 [1,3,0,6,12,14,11,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step174510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162717 : Forces 14 118 15 [1,3,0,6,12,0,11,5,8,14,10,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step136257 : Forces 14 118 14 [1,3,0,6,12,0,11,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step162714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162715⟩, True.intro⟩, True.intro⟩, step162716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93334 : Forces 14 118 13 [1,3,0,6,12,0,11,5,8,0,10,7,2] [] Required := by
  refine advance 7 9 ?_ step136257
  decide +kernel

theorem step162718 : Forces 14 118 15 [1,3,0,6,0,12,11,5,8,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162719 : Forces 14 118 15 [1,3,14,6,0,12,11,5,8,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174513 : Forces 14 118 16 [1,3,0,6,14,12,11,5,8,0,10,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174514 : Forces 14 118 16 [1,3,15,6,14,12,11,5,8,0,10,7,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174515 : Forces 14 118 16 [1,3,0,6,14,12,11,5,8,15,10,7,2] [] Required := by
  refine collision 3 6 9 12 32 ?_
  decide +kernel

theorem step162720 : Forces 14 118 15 [1,3,0,6,14,12,11,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step174513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162721 : Forces 14 118 15 [1,3,0,6,0,12,11,5,8,14,10,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step136258 : Forces 14 118 14 [1,3,0,6,0,12,11,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step162718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162719⟩, True.intro⟩, step162720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93335 : Forces 14 118 13 [1,3,0,6,0,12,11,5,8,0,10,7,2] [] Required := by
  refine advance 7 9 ?_ step136258
  decide +kernel

theorem step93336 : Forces 14 118 13 [1,3,0,6,0,0,11,5,8,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step53732 : Forces 14 118 12 [1,3,0,6,0,0,11,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step93332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93333⟩, True.intro⟩, step93334⟩, step93335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53733 : Forces 14 118 12 [1,3,0,6,0,0,0,5,8,11,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step29069 : Forces 14 118 11 [1,3,0,6,0,0,0,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step53728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53729⟩, True.intro⟩, step53730⟩, step53731⟩, step53732⟩, True.intro⟩, True.intro⟩, step53733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15468 : Forces 14 118 10 [1,3,0,6,0,0,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step29063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29064⟩, True.intro⟩, step29065⟩, step29066⟩, step29067⟩, True.intro⟩, True.intro⟩, step29068⟩, step29069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7487 : Forces 14 118 9 [1,3,0,6,0,0,0,5,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15468
  decide +kernel

end Pure14L118
