import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6568 : Forces 14 118 9 [1,3,0,5,0,0,6,0,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step6569 : Forces 14 118 9 [1,3,8,5,0,0,6,0,0,0,0,7,2] [] Required := by
  refine priced 10002 [(556,p 0xdb6daa520e4d11ca40a51852882942),(222,p 0xdb6caa4a0e4d11ca40a51852882942),(333,p 0x1b6d554941c89e3148),(167,p 0x1b6554c941c89a2948),(55,p 0x18b59321081a294a),(278,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step6570 : Forces 14 118 9 [1,3,0,5,8,0,6,0,0,0,0,7,2] [] Required := by
  refine priced 9999 [(690,p 0xdb6dae520e4c8314398834518828c2),(344,p 0xdb6baa4a0e44831439882c518828c2),(345,p 0x62d64c8420318c)] ?_
  decide +kernel

theorem step6571 : Forces 14 118 9 [1,3,0,5,0,8,6,0,0,0,0,7,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step26719 : Forces 14 118 11 [1,3,0,5,0,0,6,8,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step26720 : Forces 14 118 11 [1,3,10,5,0,0,6,8,0,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step26721 : Forces 14 118 11 [1,3,0,5,10,0,6,8,0,0,0,7,2] [] Required := by
  refine priced 10000 [(417,p 0x6db6cb4a0524e4c831441882c518828c2),(555,p 0x6db5ca4a0524e4c831439882c518828c2),(139,p 0x6db5ca4a04a4e44731431882c518828c2),(139,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step49295 : Forces 14 118 12 [1,3,0,5,0,10,6,8,0,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step49296 : Forces 14 118 12 [1,3,11,5,0,10,6,8,0,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step49297 : Forces 14 118 12 [1,3,0,5,11,10,6,8,0,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step87330 : Forces 14 118 13 [1,3,0,5,0,10,6,8,11,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87331 : Forces 14 118 13 [1,3,12,5,0,10,6,8,11,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step87332 : Forces 14 118 13 [1,3,0,5,12,10,6,8,11,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step87333 : Forces 14 118 13 [1,3,0,5,0,10,6,8,11,12,0,7,2] [] Required := by
  refine priced 10002 [(357,p 0x6cd5a86ad22d6826414834518828c2),(1072,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step87334 : Forces 14 118 13 [1,3,0,5,0,10,6,8,11,0,12,7,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step49298 : Forces 14 118 12 [1,3,0,5,0,10,6,8,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step87330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87331⟩, True.intro⟩, step87332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87333⟩, step87334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49299 : Forces 14 118 12 [1,3,0,5,0,10,6,8,0,11,0,7,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad45ca4a0524e25262239482c518828c2),(513,p 0x366ad45ca4a0524e252622394824418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step87335 : Forces 14 118 13 [1,3,0,5,0,10,6,8,0,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87336 : Forces 14 118 13 [1,3,12,5,0,10,6,8,0,0,11,7,2] [] Required := by
  refine collision 1 4 10 13 20 ?_
  decide +kernel

theorem step87337 : Forces 14 118 13 [1,3,0,5,12,10,6,8,0,0,11,7,2] [] Required := by
  refine priced 10001 [(376,p 0x36d96940a49c4a4c2c518828c2),(422,p 0x36c94940a49c4a4c2c518828c2),(94,p 0x1b5c94a04a4e24418820c2),(235,p 0x195494a04a4e24418820c2),(141,p 0xbaa4a501c318818c2),(47,p 0xaa64a501c318818c2),(93,p 0x2a4a521c318818c2),(47,p 0x4a52)] ?_
  decide +kernel

theorem step87338 : Forces 14 118 13 [1,3,0,5,0,10,6,8,12,0,11,7,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step87339 : Forces 14 118 13 [1,3,0,5,0,10,6,8,0,12,11,7,2] [] Required := by
  refine priced 10002 [(476,p 0x6cb4a0524e25262241482c518828c2),(953,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step49300 : Forces 14 118 12 [1,3,0,5,0,10,6,8,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step87335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87336⟩, True.intro⟩, step87337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87338⟩, step87339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26722 : Forces 14 118 11 [1,3,0,5,0,10,6,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step49295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49296⟩, True.intro⟩, step49297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49298⟩, step49299⟩, step49300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49301 : Forces 14 118 12 [1,3,0,5,0,0,6,8,10,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step49302 : Forces 14 118 12 [1,3,11,5,0,0,6,8,10,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step49303 : Forces 14 118 12 [1,3,0,5,11,0,6,8,10,0,0,7,2] [] Required := by
  refine priced 10000 [(370,p 0x36d9aa48b520528e4c831441882c518828c2),(371,p 0x36d96a48a520528e4c831441882c518828c2),(370,p 0x36d96a48a520528e44731439882c518828c2)] ?_
  decide +kernel

theorem step87340 : Forces 14 118 13 [1,3,0,5,0,11,6,8,10,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87341 : Forces 14 118 13 [1,3,12,5,0,11,6,8,10,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step87342 : Forces 14 118 13 [1,3,0,5,12,11,6,8,10,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step87343 : Forces 14 118 13 [1,3,0,5,0,11,6,8,10,12,0,7,2] [] Required := by
  refine priced 10002 [(357,p 0x6cd5a86ad22d6826414834518828c2),(1072,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step133130 : Forces 14 118 14 [1,3,0,5,0,11,6,8,10,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133131 : Forces 14 118 14 [1,3,13,5,0,11,6,8,10,0,12,7,2] [] Required := by
  refine collision 1 4 10 13 21 ?_
  decide +kernel

theorem step133132 : Forces 14 118 14 [1,3,0,5,13,11,6,8,10,0,12,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133133 : Forces 14 118 14 [1,3,0,5,0,11,6,8,10,13,12,7,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step87344 : Forces 14 118 13 [1,3,0,5,0,11,6,8,10,0,12,7,2] [] Required := by
  refine splitGap ?_ step133130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133131⟩, True.intro⟩, step133132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49304 : Forces 14 118 12 [1,3,0,5,0,11,6,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step87340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87341⟩, True.intro⟩, step87342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87343⟩, step87344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49305 : Forces 14 118 12 [1,3,0,5,0,0,6,8,10,11,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x1b356a1ab48b5a0aa241482c518828c2),(293,p 0x1b356a1ab48b5a09a239482c518828c2),(58,p 0xd9ab50b5a49a239482c518828c2),(351,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step49306 : Forces 14 118 12 [1,3,0,5,0,0,6,8,10,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step26723 : Forces 14 118 11 [1,3,0,5,0,0,6,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step49301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49302⟩, True.intro⟩, step49303⟩, step49304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49305⟩, step49306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49307 : Forces 14 118 12 [1,3,0,5,0,0,6,8,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49308 : Forces 14 118 12 [1,3,11,5,0,0,6,8,0,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step49309 : Forces 14 118 12 [1,3,0,5,11,0,6,8,0,10,0,7,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step49310 : Forces 14 118 12 [1,3,0,5,0,11,6,8,0,10,0,7,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad45ca4a0524e25262239482c518828c2),(513,p 0x366ad45ca4a0524e252622394824418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step49311 : Forces 14 118 12 [1,3,0,5,0,0,6,8,11,10,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x1b356a1ab48b5a0aa241482c518828c2),(293,p 0x1b356a1ab48b5a09a239482c518828c2),(58,p 0xd9ab50b5a49a239482c518828c2),(351,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step49312 : Forces 14 118 12 [1,3,0,5,0,0,6,8,0,10,11,7,2] [] Required := by
  refine priced 10001 [(541,p 0xd96940a49c9a241482c518828c2),(90,p 0xb94940a49c89e39482c518828c2),(540,p 0xa94940949c89e314824418820c2),(180,p 0xa92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step26724 : Forces 14 118 11 [1,3,0,5,0,0,6,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step49307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49308⟩, True.intro⟩, step49309⟩, step49310⟩, True.intro⟩, True.intro⟩, step49311⟩, True.intro⟩, step49312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49313 : Forces 14 118 12 [1,3,0,5,0,0,6,8,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49314 : Forces 14 118 12 [1,3,11,5,0,0,6,8,0,0,10,7,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step49315 : Forces 14 118 12 [1,3,0,5,11,0,6,8,0,0,10,7,2] [] Required := by
  refine priced 9999 [(444,p 0x1b6cb4a0524e4c831441882c518828c2),(445,p 0x1b5ca4a0524e4c831439882c518828c2),(222,p 0x1b5ca4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step49316 : Forces 14 118 12 [1,3,0,5,0,11,6,8,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step49317 : Forces 14 118 12 [1,3,0,5,0,0,6,8,11,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step87345 : Forces 14 118 13 [1,3,0,5,0,0,6,8,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step87346 : Forces 14 118 13 [1,3,12,5,0,0,6,8,0,11,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87347 : Forces 14 118 13 [1,3,0,5,12,0,6,8,0,11,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step87348 : Forces 14 118 13 [1,3,0,5,0,12,6,8,0,11,10,7,2] [] Required := by
  refine priced 10002 [(476,p 0x6cb4a0524e25262241482c518828c2),(953,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step87349 : Forces 14 118 13 [1,3,0,5,0,0,6,8,12,11,10,7,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step49318 : Forces 14 118 12 [1,3,0,5,0,0,6,8,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step87345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87346⟩, True.intro⟩, step87347⟩, step87348⟩, True.intro⟩, True.intro⟩, step87349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26725 : Forces 14 118 11 [1,3,0,5,0,0,6,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step49313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49314⟩, True.intro⟩, step49315⟩, step49316⟩, True.intro⟩, True.intro⟩, step49317⟩, step49318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13841 : Forces 14 118 10 [1,3,0,5,0,0,6,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step26719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26720⟩, True.intro⟩, step26721⟩, step26722⟩, True.intro⟩, True.intro⟩, step26723⟩, step26724⟩, step26725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6572 : Forces 14 118 9 [1,3,0,5,0,0,6,8,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step13841
  decide +kernel

theorem step26726 : Forces 14 118 11 [1,3,0,5,0,0,6,0,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26727 : Forces 14 118 11 [1,3,10,5,0,0,6,0,8,0,0,7,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40a51852882942),(834,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step26728 : Forces 14 118 11 [1,3,0,5,10,0,6,0,8,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x6db31492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step49319 : Forces 14 118 12 [1,3,0,5,0,10,6,0,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49320 : Forces 14 118 12 [1,3,11,5,0,10,6,0,8,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step49321 : Forces 14 118 12 [1,3,0,5,11,10,6,0,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step87350 : Forces 14 118 13 [1,3,0,5,0,10,6,11,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87351 : Forces 14 118 13 [1,3,12,5,0,10,6,11,8,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step87352 : Forces 14 118 13 [1,3,0,5,12,10,6,11,8,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step87353 : Forces 14 118 13 [1,3,0,5,0,10,6,11,8,12,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step87354 : Forces 14 118 13 [1,3,0,5,0,10,6,11,8,0,12,7,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step49322 : Forces 14 118 12 [1,3,0,5,0,10,6,11,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step87350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87351⟩, True.intro⟩, step87352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87353⟩, step87354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49323 : Forces 14 118 12 [1,3,0,5,0,10,6,0,8,11,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step87355 : Forces 14 118 13 [1,3,0,5,0,10,6,0,8,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87356 : Forces 14 118 13 [1,3,12,5,0,10,6,0,8,0,11,7,2] [] Required := by
  refine collision 1 4 10 13 20 ?_
  decide +kernel

theorem step87357 : Forces 14 118 13 [1,3,0,5,12,10,6,0,8,0,11,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9aa4952907128308414420834518828c2)] ?_
  decide +kernel

theorem step87358 : Forces 14 118 13 [1,3,0,5,0,10,6,12,8,0,11,7,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step87359 : Forces 14 118 13 [1,3,0,5,0,10,6,0,8,12,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49324 : Forces 14 118 12 [1,3,0,5,0,10,6,0,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step87355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87356⟩, True.intro⟩, step87357⟩, True.intro⟩, True.intro⟩, step87358⟩, True.intro⟩, step87359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26729 : Forces 14 118 11 [1,3,0,5,0,10,6,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step49319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49320⟩, True.intro⟩, step49321⟩, True.intro⟩, True.intro⟩, step49322⟩, True.intro⟩, step49323⟩, step49324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49325 : Forces 14 118 12 [1,3,0,5,0,0,6,10,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step49326 : Forces 14 118 12 [1,3,11,5,0,0,6,10,8,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step49327 : Forces 14 118 12 [1,3,0,5,11,0,6,10,8,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step87360 : Forces 14 118 13 [1,3,0,5,0,11,6,10,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87361 : Forces 14 118 13 [1,3,12,5,0,11,6,10,8,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step87362 : Forces 14 118 13 [1,3,0,5,12,11,6,10,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step87363 : Forces 14 118 13 [1,3,0,5,0,11,6,10,8,12,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step133134 : Forces 14 118 14 [1,3,0,5,0,11,6,10,8,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133135 : Forces 14 118 14 [1,3,13,5,0,11,6,10,8,0,12,7,2] [] Required := by
  refine collision 1 4 10 13 21 ?_
  decide +kernel

theorem step133136 : Forces 14 118 14 [1,3,0,5,13,11,6,10,8,0,12,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133137 : Forces 14 118 14 [1,3,0,5,0,11,6,10,8,13,12,7,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step87364 : Forces 14 118 13 [1,3,0,5,0,11,6,10,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step133134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133135⟩, True.intro⟩, step133136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49328 : Forces 14 118 12 [1,3,0,5,0,11,6,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step87360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87361⟩, True.intro⟩, step87362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87363⟩, step87364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49329 : Forces 14 118 12 [1,3,0,5,0,0,6,10,8,11,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x1b356a1ab48b5a0aa241482c518828c2),(293,p 0x1b356a1ab48b5a09a239482c518828c2),(58,p 0xd9ab50b5a49a239482c518828c2),(351,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step49330 : Forces 14 118 12 [1,3,0,5,0,0,6,10,8,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step26730 : Forces 14 118 11 [1,3,0,5,0,0,6,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step49325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49326⟩, True.intro⟩, step49327⟩, step49328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49329⟩, step49330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26731 : Forces 14 118 11 [1,3,0,5,0,0,6,0,8,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2)] ?_
  decide +kernel

theorem step49331 : Forces 14 118 12 [1,3,0,5,0,0,6,0,8,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step49332 : Forces 14 118 12 [1,3,11,5,0,0,6,0,8,0,10,7,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step49333 : Forces 14 118 12 [1,3,0,5,11,0,6,0,8,0,10,7,2] [] Required := by
  refine priced 10000 [(741,p 0x1b35492a520e4c831439882c518828c2),(370,p 0x1b2d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step49334 : Forces 14 118 12 [1,3,0,5,0,11,6,0,8,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step49335 : Forces 14 118 12 [1,3,0,5,0,0,6,11,8,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step49336 : Forces 14 118 12 [1,3,0,5,0,0,6,0,8,11,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step26732 : Forces 14 118 11 [1,3,0,5,0,0,6,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step49331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49332⟩, True.intro⟩, step49333⟩, step49334⟩, True.intro⟩, step49335⟩, True.intro⟩, step49336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13842 : Forces 14 118 10 [1,3,0,5,0,0,6,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step26726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26727⟩, True.intro⟩, step26728⟩, step26729⟩, True.intro⟩, step26730⟩, True.intro⟩, step26731⟩, step26732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6573 : Forces 14 118 9 [1,3,0,5,0,0,6,0,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step13842
  decide +kernel

theorem step6574 : Forces 14 118 9 [1,3,0,5,0,0,6,0,0,8,0,7,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c9a239482c518828c2),(666,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step26733 : Forces 14 118 11 [1,3,0,5,0,0,6,0,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26734 : Forces 14 118 11 [1,3,10,5,0,0,6,0,0,0,8,7,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step26735 : Forces 14 118 11 [1,3,0,5,10,0,6,0,0,0,8,7,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step26736 : Forces 14 118 11 [1,3,0,5,0,10,6,0,0,0,8,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e394824418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step49337 : Forces 14 118 12 [1,3,0,5,0,0,6,10,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49338 : Forces 14 118 12 [1,3,11,5,0,0,6,10,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step49339 : Forces 14 118 12 [1,3,0,5,11,0,6,10,0,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step49340 : Forces 14 118 12 [1,3,0,5,0,11,6,10,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step87365 : Forces 14 118 13 [1,3,0,5,0,0,6,10,11,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step87366 : Forces 14 118 13 [1,3,12,5,0,0,6,10,11,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87367 : Forces 14 118 13 [1,3,0,5,12,0,6,10,11,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133138 : Forces 14 118 14 [1,3,0,5,0,12,6,10,11,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133139 : Forces 14 118 14 [1,3,13,5,0,12,6,10,11,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133140 : Forces 14 118 14 [1,3,0,5,13,12,6,10,11,0,8,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step133141 : Forces 14 118 14 [1,3,0,5,0,12,6,10,11,13,8,7,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step87368 : Forces 14 118 13 [1,3,0,5,0,12,6,10,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step133138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133139⟩, True.intro⟩, step133140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87369 : Forces 14 118 13 [1,3,0,5,0,0,6,10,11,12,8,7,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step49341 : Forces 14 118 12 [1,3,0,5,0,0,6,10,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step87365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87366⟩, True.intro⟩, step87367⟩, step87368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49342 : Forces 14 118 12 [1,3,0,5,0,0,6,10,0,11,8,7,2] [] Required := by
  refine priced 10004 [(455,p 0xd96940a49c9a239482c518828c2),(454,p 0xb94940949c89e39482c418820c2),(455,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step26737 : Forces 14 118 11 [1,3,0,5,0,0,6,10,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step49337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49338⟩, True.intro⟩, step49339⟩, step49340⟩, True.intro⟩, True.intro⟩, step49341⟩, step49342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49343 : Forces 14 118 12 [1,3,0,5,0,0,6,0,10,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step49344 : Forces 14 118 12 [1,3,11,5,0,0,6,0,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step87370 : Forces 14 118 13 [1,3,0,5,11,0,6,0,10,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step87371 : Forces 14 118 13 [1,3,12,5,11,0,6,0,10,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87372 : Forces 14 118 13 [1,3,0,5,11,12,6,0,10,0,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step133142 : Forces 14 118 14 [1,3,0,5,11,0,6,12,10,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133143 : Forces 14 118 14 [1,3,13,5,11,0,6,12,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step160683 : Forces 14 118 15 [1,3,0,5,11,13,6,12,10,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160684 : Forces 14 118 15 [1,3,14,5,11,13,6,12,10,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step160685 : Forces 14 118 15 [1,3,0,5,11,13,6,12,10,14,8,7,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step133144 : Forces 14 118 14 [1,3,0,5,11,13,6,12,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step160683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133145 : Forces 14 118 14 [1,3,0,5,11,0,6,12,10,13,8,7,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step87373 : Forces 14 118 13 [1,3,0,5,11,0,6,12,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step133142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133143⟩, True.intro⟩, True.intro⟩, step133144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87374 : Forces 14 118 13 [1,3,0,5,11,0,6,0,10,12,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step49345 : Forces 14 118 12 [1,3,0,5,11,0,6,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step87370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87371⟩, True.intro⟩, True.intro⟩, step87372⟩, True.intro⟩, step87373⟩, True.intro⟩, step87374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49346 : Forces 14 118 12 [1,3,0,5,0,11,6,0,10,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step49347 : Forces 14 118 12 [1,3,0,5,0,0,6,11,10,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step49348 : Forces 14 118 12 [1,3,0,5,0,0,6,0,10,11,8,7,2] [] Required := by
  refine priced 10000 [(175,p 0x5ca41c9a2414834518828c2),(351,p 0x5ca41c9a2394834518828c2),(176,p 0x54941c99e39482c518828c2),(351,p 0x54941c89e314824418820c2),(175,p 0x4c941c89a314824418820c2),(176,p 0x8420318c),(175,p 0x4210)] ?_
  decide +kernel

theorem step26738 : Forces 14 118 11 [1,3,0,5,0,0,6,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step49343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49344⟩, True.intro⟩, step49345⟩, step49346⟩, True.intro⟩, step49347⟩, True.intro⟩, step49348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26739 : Forces 14 118 11 [1,3,0,5,0,0,6,0,0,10,8,7,2] [] Required := by
  refine priced 10002 [(294,p 0x1b5ca41c89e39482c518828c2),(294,p 0x1754941c89e39482c418820c2),(588,p 0x1754941c89e394824418820c2),(295,p 0x1754941c89e314824418820c2),(294,p 0x8420294a)] ?_
  decide +kernel

theorem step13843 : Forces 14 118 10 [1,3,0,5,0,0,6,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step26733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26734⟩, True.intro⟩, step26735⟩, step26736⟩, True.intro⟩, step26737⟩, step26738⟩, step26739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6575 : Forces 14 118 9 [1,3,0,5,0,0,6,0,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step13843
  decide +kernel

theorem step2966 : Forces 14 118 8 [1,3,0,5,0,0,6,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step6568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6569⟩, True.intro⟩, step6570⟩, step6571⟩, True.intro⟩, step6572⟩, step6573⟩, step6574⟩, step6575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2967 : Forces 14 118 8 [1,3,0,5,0,0,0,6,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db2d282a9a2394834518828c2),(2,p 0x6db6d529282689e314824418820c2),(2,p 0x1b6d54c94a089e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2968 : Forces 14 118 8 [1,3,7,5,0,0,0,6,0,0,0,0,2] [] Required := by
  refine priced 58 [(4,p 0x36db6d9694154d11ca40c51852882942),(2,p 0x6db6d529282689e3148),(2,p 0x1b6d54c94a089e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2969 : Forces 14 118 8 [1,3,0,5,7,0,0,6,0,0,0,0,2] [] Required := by
  refine priced 4999 [(345,p 0x36db6d9694154c8314398834518828c2),(172,p 0x36db6b9494134c831439882c518828c2)] ?_
  decide +kernel

theorem step6576 : Forces 14 118 9 [1,3,0,5,0,7,0,6,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e622394834518828c2),(2,p 0x36db6a94941320e61e314824418820c2),(2,p 0xdb6aa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6577 : Forces 14 118 9 [1,3,8,5,0,7,0,6,0,0,0,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db6cb4a0a9273111ca40c51852882942),(2,p 0x36db6a94941320e61e3148),(2,p 0xdb6aa64a50447398314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6578 : Forces 14 118 9 [1,3,0,5,8,7,0,6,0,0,0,0,2] [] Required := by
  refine priced 10002 [(161,p 0x1b6db6cb4a0a92730839441c834618830c2),(645,p 0x1b6db6cb4a0a92730839439c834518828c2),(162,p 0x1b6db5ca4a0992730839439c834518828c2),(322,p 0x6cb5ac39ce)] ?_
  decide +kernel

theorem step6579 : Forces 14 118 9 [1,3,0,5,0,7,8,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(122,p 0x1b6db6cb4a0524e292622414834518828c2),(488,p 0x1b6db5ca4a04a4e252622394824418820c2),(244,p 0x1b6db54a4a04a4e25261e394824418820c2),(487,p 0xdb6daa525025271e314824418820c2),(244,p 0xdb6baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step6580 : Forces 14 118 9 [1,3,0,5,0,7,0,6,8,0,0,0,2] [] Required := by
  refine priced 10002 [(357,p 0x1b6db35491aa41728e626414834618830c2),(167,p 0x1b6db354916a41524e622394834618830c2),(238,p 0x1b6db2d4914a41324e61a314824418820c2),(381,p 0xdb6b94a49320e61a314824418820c2),(500,p 0x325ad6)] ?_
  decide +kernel

theorem step6581 : Forces 14 118 9 [1,3,0,5,0,7,0,6,0,8,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a8d96941524e622394834518828c2),(1,p 0x1b6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step13844 : Forces 14 118 10 [1,3,0,5,0,7,0,6,0,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13845 : Forces 14 118 10 [1,3,9,5,0,7,0,6,0,0,8,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b6cb4a0a9273111ca40c51852882942),(2,p 0x1b358b36a94941320e61e3148),(2,p 0x6cd62caa64a50447398314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13846 : Forces 14 118 10 [1,3,0,5,9,7,0,6,0,0,8,0,2] [] Required := by
  refine priced 9999 [(58,p 0xd9ac59b6cc4a0b94730939449c844718838c2),(175,p 0xd9ac59b6cb4a0a92730939441c834618830c2),(523,p 0xd9ac59b6cb4a0a92730839439c834518828c2),(174,p 0xd9ac59b5ca4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step13847 : Forces 14 118 10 [1,3,0,5,0,7,9,6,0,0,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ac59b5ca4a04a4e252622394824418820c2),(278,p 0xd9ac59b54a4a04a4e25261e314824418820c2),(278,p 0x6cd62cdaa525025271e314824418820c2),(278,p 0x6cd62cbaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step13848 : Forces 14 118 10 [1,3,0,5,0,7,0,6,9,0,8,0,2] [] Required := by
  refine priced 42 [(1,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b354918a41524e622414834618830c2),(1,p 0xd9ac59b2d4914a41324e61e314824418820c2),(2,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step13849 : Forces 14 118 10 [1,3,0,5,0,7,0,6,0,9,8,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96941524e622394834518828c2),(1,p 0xd9ac58d628a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step26740 : Forces 14 118 11 [1,3,0,5,0,7,0,6,0,0,8,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26741 : Forces 14 118 11 [1,3,10,5,0,7,0,6,0,0,8,9,2] [] Required := by
  refine collision 0 4 10 13 19 ?_
  decide +kernel

theorem step26742 : Forces 14 118 11 [1,3,0,5,10,7,0,6,0,0,8,9,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step26743 : Forces 14 118 11 [1,3,0,5,0,7,10,6,0,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step26744 : Forces 14 118 11 [1,3,0,5,0,7,0,6,10,0,8,9,2] [] Required := by
  refine priced 10003 [(317,p 0x1b35491aa41728e626414834618830c2),(186,p 0x1b35491aa41524e622414834618830c2),(211,p 0x1b2d4914a41324e61a314824418820c2),(450,p 0xb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step26745 : Forces 14 118 11 [1,3,0,5,0,7,0,6,0,10,8,9,2] [] Required := by
  refine priced 10003 [(323,p 0xd9a941728e626414834618830c2),(322,p 0xb94941320e61e31482c418820c2),(323,p 0xa94941320e61e314824418820c2),(322,p 0xa94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step13850 : Forces 14 118 10 [1,3,0,5,0,7,0,6,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step26740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26741⟩, True.intro⟩, step26742⟩, True.intro⟩, step26743⟩, True.intro⟩, step26744⟩, step26745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6582 : Forces 14 118 9 [1,3,0,5,0,7,0,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step13844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13845⟩, True.intro⟩, step13846⟩, True.intro⟩, step13847⟩, True.intro⟩, step13848⟩, step13849⟩, True.intro⟩, step13850⟩, True.intro⟩
  decide +kernel

theorem step13851 : Forces 14 118 10 [1,3,0,5,0,7,0,6,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step13852 : Forces 14 118 10 [1,3,9,5,0,7,0,6,0,0,0,8,2] [] Required := by
  refine priced 9999 [(175,p 0x6db54a4a0a9273111ca40c51852882942),(1053,p 0x1b6d529282641cc3462902946),(176,p 0x1b55529282641cc3452902946),(526,p 0xdaaa9494111ce61a2948),(175,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step13853 : Forces 14 118 10 [1,3,0,5,9,7,0,6,0,0,0,8,2] [] Required := by
  refine priced 9998 [(215,p 0x6db6cd4a0a94730939449c83c618830c2),(24,p 0x6db6cc4a0992730839441c83c618830c2),(383,p 0x6db6cc4a0992730839441c834618830c2),(24,p 0x6db6ca4a0992730839441c834618830c2),(143,p 0x6db6ca4a0990730839439c834518828c2),(144,p 0x36daa4a5044839839ca24318818c2),(287,p 0x65525291e39cc)] ?_
  decide +kernel

theorem step13854 : Forces 14 118 10 [1,3,0,5,0,7,9,6,0,0,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step13855 : Forces 14 118 10 [1,3,0,5,0,7,0,6,9,0,0,8,2] [] Required := by
  refine priced 9997 [(476,p 0x6db35491aa41528e626414834618830c2),(238,p 0x6d92d4914a41324e61a314824418820c2),(476,p 0x6d7294914a41320e61a314824418820c2),(953,p 0x5ad6)] ?_
  decide +kernel

theorem step13856 : Forces 14 118 10 [1,3,0,5,0,7,0,6,0,9,0,8,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step49349 : Forces 14 118 12 [1,3,0,5,0,7,0,6,0,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49350 : Forces 14 118 12 [1,3,11,5,0,7,0,6,0,0,9,8,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step49351 : Forces 14 118 12 [1,3,0,5,11,7,0,6,0,0,9,8,2] [] Required := by
  refine priced 50 [(2,p 0x1b6cd4a0a92730939441c834618830c2),(1,p 0x1b6cd4a0992730839441c834618830c2),(2,p 0x1b54a4a0990730839439c82c418820c2)] ?_
  decide +kernel

theorem step49352 : Forces 14 118 12 [1,3,0,5,0,7,11,6,0,0,9,8,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step49353 : Forces 14 118 12 [1,3,0,5,0,7,0,6,11,0,9,8,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step49354 : Forces 14 118 12 [1,3,0,5,0,7,0,6,0,11,9,8,2] [] Required := by
  refine priced 9997 [(333,p 0xd9a941528e622414834618830c2),(167,p 0xb94941320e622394824418820c2),(500,p 0xb94941320e61e314824418820c2),(333,p 0xa94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step26746 : Forces 14 118 11 [1,3,0,5,0,7,0,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step49349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49350⟩, True.intro⟩, step49351⟩, True.intro⟩, step49352⟩, True.intro⟩, step49353⟩, step49354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13857 : Forces 14 118 10 [1,3,0,5,0,7,0,6,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step26746
  decide +kernel

theorem step6583 : Forces 14 118 9 [1,3,0,5,0,7,0,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step13851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13852⟩, True.intro⟩, step13853⟩, True.intro⟩, step13854⟩, True.intro⟩, step13855⟩, step13856⟩, step13857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2970 : Forces 14 118 8 [1,3,0,5,0,7,0,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step6576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6577⟩, True.intro⟩, step6578⟩, True.intro⟩, step6579⟩, True.intro⟩, step6580⟩, step6581⟩, step6582⟩, step6583⟩, True.intro⟩
  decide +kernel

end Pure14L118
