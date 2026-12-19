import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3211 : Forces 14 118 8 [1,3,7,0,0,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x1b5d54c841c79e58841842082102),(1,p 0x1755544841c7962108),(1,p 0x1755344841c6962108),(1,p 0x5d54c84206962108),(1,p 0x175494a4294a)] ?_
  decide +kernel

theorem step15354 : Forces 14 118 10 [1,3,0,7,0,0,5,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step15355 : Forces 14 118 10 [1,3,9,7,0,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0xdb6daa520e4d11ca40a51852882942),(715,p 0x1b6554c941c89e2948)] ?_
  decide +kernel

theorem step28732 : Forces 14 118 11 [1,3,0,7,9,0,5,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398834518828c2),(2,p 0xdb6aaa4a0e447314318824418820c2),(2,p 0x6d54d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step28733 : Forces 14 118 11 [1,3,10,7,9,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step28734 : Forces 14 118 11 [1,3,0,7,9,10,5,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(106,p 0x6db6d5290712830941442083c618830c2),(639,p 0x6db6d5290712830841442082c518828c2),(319,p 0x36dae9928388418420a2c418820c2),(106,p 0x1b6d74c941c420c24418820c2),(319,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step28735 : Forces 14 118 11 [1,3,0,7,9,0,5,10,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6db64a4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step28736 : Forces 14 118 11 [1,3,0,7,9,0,5,0,10,0,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0x6db35492a520e4c831439882c518828c2),(370,p 0x6db2d492a4a0e4c831439882c518828c2),(370,p 0xb5ac4210)] ?_
  decide +kernel

theorem step28737 : Forces 14 118 11 [1,3,0,7,9,0,5,0,0,10,0,6,2] [] Required := by
  refine priced 10002 [(429,p 0x6cd5a8daa520e4c831441882c518828c2),(500,p 0x6cd5a8daa520e44831439882c518828c2),(71,p 0x6cd5a8baa4a0e44831439882c518828c2),(71,p 0x6cd5a8baa4a0e44831439882c418820c2),(72,p 0x6cd5a8aaa4a0e44831439882c418820c2),(214,p 0xb5ac4210)] ?_
  decide +kernel

theorem step28738 : Forces 14 118 11 [1,3,0,7,9,0,5,0,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step15356 : Forces 14 118 10 [1,3,0,7,9,0,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28733⟩, True.intro⟩, True.intro⟩, step28734⟩, True.intro⟩, step28735⟩, step28736⟩, step28737⟩, step28738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28739 : Forces 14 118 11 [1,3,0,7,0,9,5,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28740 : Forces 14 118 11 [1,3,10,7,0,9,5,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step28741 : Forces 14 118 11 [1,3,0,7,10,9,5,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(106,p 0x6db6d5290712830941442083c618830c2),(639,p 0x6db6d5290712830841442082c518828c2),(319,p 0x36dae9928388418420a2c418820c2),(106,p 0x1b6d74c941c420c24418820c2),(319,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step52935 : Forces 14 118 12 [1,3,0,7,0,9,5,10,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step52936 : Forces 14 118 12 [1,3,11,7,0,9,5,10,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step52937 : Forces 14 118 12 [1,3,0,7,11,9,5,10,0,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0xdb6d94940a49c4a4c2c518828c2),(357,p 0x6d95494a04a4e24418820c2),(358,p 0x6d95494a04a4e24318818c2)] ?_
  decide +kernel

theorem step92328 : Forces 14 118 13 [1,3,0,7,0,9,5,10,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step92329 : Forces 14 118 13 [1,3,12,7,0,9,5,10,11,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92330 : Forces 14 118 13 [1,3,0,7,12,9,5,10,11,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step92331 : Forces 14 118 13 [1,3,0,7,0,9,5,10,11,12,0,6,2] [] Required := by
  refine priced 10002 [(196,p 0x366ad42d692239482c518828c2),(392,p 0x366ad42d6922394824418820c2),(196,p 0x1b356a22394824418820c2),(785,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step135695 : Forces 14 118 14 [1,3,0,7,0,9,5,10,11,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135696 : Forces 14 118 14 [1,3,13,7,0,9,5,10,11,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step135697 : Forces 14 118 14 [1,3,0,7,13,9,5,10,11,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step135698 : Forces 14 118 14 [1,3,0,7,0,9,5,10,11,13,12,6,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step92332 : Forces 14 118 13 [1,3,0,7,0,9,5,10,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step135695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135696⟩, True.intro⟩, step135697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52938 : Forces 14 118 12 [1,3,0,7,0,9,5,10,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step92328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92329⟩, True.intro⟩, step92330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92331⟩, step92332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52939 : Forces 14 118 12 [1,3,0,7,0,9,5,10,0,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step92333 : Forces 14 118 13 [1,3,0,7,0,9,5,10,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step92334 : Forces 14 118 13 [1,3,12,7,0,9,5,10,0,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step92335 : Forces 14 118 13 [1,3,0,7,12,9,5,10,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step135699 : Forces 14 118 14 [1,3,0,7,0,9,5,10,12,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135700 : Forces 14 118 14 [1,3,13,7,0,9,5,10,12,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step135701 : Forces 14 118 14 [1,3,0,7,13,9,5,10,12,0,11,6,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step135702 : Forces 14 118 14 [1,3,0,7,0,9,5,10,12,13,11,6,2] [] Required := by
  refine collision 5 8 9 11 24 ?_
  decide +kernel

theorem step92336 : Forces 14 118 13 [1,3,0,7,0,9,5,10,12,0,11,6,2] [] Required := by
  refine splitGap ?_ step135699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135700⟩, True.intro⟩, step135701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92337 : Forces 14 118 13 [1,3,0,7,0,9,5,10,0,12,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0x5ca4a04a4e252622394824418820c2),(834,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step52940 : Forces 14 118 12 [1,3,0,7,0,9,5,10,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step92333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92334⟩, True.intro⟩, step92335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92336⟩, step92337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28742 : Forces 14 118 11 [1,3,0,7,0,9,5,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step52935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52936⟩, True.intro⟩, step52937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52938⟩, step52939⟩, step52940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52941 : Forces 14 118 12 [1,3,0,7,0,9,5,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step52942 : Forces 14 118 12 [1,3,11,7,0,9,5,0,10,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step52943 : Forces 14 118 12 [1,3,0,7,11,9,5,0,10,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa4952907128308414420834518828c2)] ?_
  decide +kernel

theorem step92338 : Forces 14 118 13 [1,3,0,7,0,9,5,11,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step92339 : Forces 14 118 13 [1,3,12,7,0,9,5,11,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92340 : Forces 14 118 13 [1,3,0,7,12,9,5,11,10,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step92341 : Forces 14 118 13 [1,3,0,7,0,9,5,11,10,12,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step135703 : Forces 14 118 14 [1,3,0,7,0,9,5,11,10,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135704 : Forces 14 118 14 [1,3,13,7,0,9,5,11,10,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step135705 : Forces 14 118 14 [1,3,0,7,13,9,5,11,10,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step135706 : Forces 14 118 14 [1,3,0,7,0,9,5,11,10,13,12,6,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step92342 : Forces 14 118 13 [1,3,0,7,0,9,5,11,10,0,12,6,2] [] Required := by
  refine splitGap ?_ step135703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135704⟩, True.intro⟩, step135705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52944 : Forces 14 118 12 [1,3,0,7,0,9,5,11,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step92338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92339⟩, True.intro⟩, step92340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92341⟩, step92342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92343 : Forces 14 118 13 [1,3,0,7,0,9,5,0,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92344 : Forces 14 118 13 [1,3,12,7,0,9,5,0,10,11,0,6,2] [] Required := by
  refine priced 10000 [(833,p 0x1b356a18b495290712830f1ca40a51852882942),(556,p 0x1b2d6a264a0e21061a2948),(278,p 0xd96b51121071a2948)] ?_
  decide +kernel

theorem step92345 : Forces 14 118 13 [1,3,0,7,12,9,5,0,10,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step92346 : Forces 14 118 13 [1,3,0,7,0,9,5,12,10,11,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step92347 : Forces 14 118 13 [1,3,0,7,0,9,5,0,10,11,12,6,2] [] Required := by
  refine priced 25 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52945 : Forces 14 118 12 [1,3,0,7,0,9,5,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step92343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92344⟩, True.intro⟩, step92345⟩, True.intro⟩, True.intro⟩, step92346⟩, True.intro⟩, True.intro⟩, step92347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92348 : Forces 14 118 13 [1,3,0,7,0,9,5,0,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92349 : Forces 14 118 13 [1,3,12,7,0,9,5,0,10,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step92350 : Forces 14 118 13 [1,3,0,7,12,9,5,0,10,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step92351 : Forces 14 118 13 [1,3,0,7,0,9,5,12,10,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step92352 : Forces 14 118 13 [1,3,0,7,0,9,5,0,10,12,11,6,2] [] Required := by
  refine priced 25 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52946 : Forces 14 118 12 [1,3,0,7,0,9,5,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step92348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92349⟩, True.intro⟩, step92350⟩, True.intro⟩, True.intro⟩, step92351⟩, True.intro⟩, step92352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28743 : Forces 14 118 11 [1,3,0,7,0,9,5,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step52941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52942⟩, True.intro⟩, step52943⟩, True.intro⟩, True.intro⟩, step52944⟩, True.intro⟩, step52945⟩, step52946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52947 : Forces 14 118 12 [1,3,0,7,0,9,5,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step52948 : Forces 14 118 12 [1,3,11,7,0,9,5,0,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step52949 : Forces 14 118 12 [1,3,0,7,11,9,5,0,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36a948389418420a2c518828c2),(1,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step92353 : Forces 14 118 13 [1,3,0,7,0,9,5,11,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step92354 : Forces 14 118 13 [1,3,12,7,0,9,5,11,0,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92355 : Forces 14 118 13 [1,3,0,7,12,9,5,11,0,10,0,6,2] [] Required := by
  refine priced 10002 [(196,p 0x6cd5a8b94940a49c4a4c2c518828c2),(392,p 0x6cd5a8b94940a49c4a4c24418820c2),(196,p 0x6cd5a8a94940a49c4a4c24418820c2),(785,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step92356 : Forces 14 118 13 [1,3,0,7,0,9,5,11,12,10,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step92357 : Forces 14 118 13 [1,3,0,7,0,9,5,11,0,10,12,6,2] [] Required := by
  refine priced 25 [(1,p 0x6ca4a0524e25262239482c418820c2),(1,p 0x2e525025271e394824418820c2),(1,p 0x2e4a5025271e394824418820c2),(1,p 0x2a4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step52950 : Forces 14 118 12 [1,3,0,7,0,9,5,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step92353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92354⟩, True.intro⟩, step92355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92356⟩, True.intro⟩, step92357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92358 : Forces 14 118 13 [1,3,0,7,0,9,5,0,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92359 : Forces 14 118 13 [1,3,12,7,0,9,5,0,11,10,0,6,2] [] Required := by
  refine priced 10000 [(833,p 0x1b356a18b495290712830f1ca40a51852882942),(556,p 0x1b2d6a264a0e21061a2948),(278,p 0xd96b51121071a2948)] ?_
  decide +kernel

theorem step92360 : Forces 14 118 13 [1,3,0,7,12,9,5,0,11,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step92361 : Forces 14 118 13 [1,3,0,7,0,9,5,12,11,10,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad42d691e39482c418820c2)] ?_
  decide +kernel

theorem step92362 : Forces 14 118 13 [1,3,0,7,0,9,5,0,11,10,12,6,2] [] Required := by
  refine priced 25 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52951 : Forces 14 118 12 [1,3,0,7,0,9,5,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step92358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92359⟩, True.intro⟩, step92360⟩, True.intro⟩, True.intro⟩, step92361⟩, True.intro⟩, True.intro⟩, step92362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52952 : Forces 14 118 12 [1,3,0,7,0,9,5,0,0,10,11,6,2] [] Required := by
  refine priced 10003 [(278,p 0xdaa520e250622394824418820c2),(278,p 0xbaa4a0e21061e394824418820c2),(833,p 0xba64a0e21061e394824418820c2),(278,p 0xba64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28744 : Forces 14 118 11 [1,3,0,7,0,9,5,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step52947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52948⟩, True.intro⟩, step52949⟩, True.intro⟩, True.intro⟩, step52950⟩, step52951⟩, True.intro⟩, step52952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52953 : Forces 14 118 12 [1,3,0,7,0,9,5,0,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step52954 : Forces 14 118 12 [1,3,11,7,0,9,5,0,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step52955 : Forces 14 118 12 [1,3,0,7,11,9,5,0,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step52956 : Forces 14 118 12 [1,3,0,7,0,9,5,11,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step92363 : Forces 14 118 13 [1,3,0,7,0,9,5,0,11,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92364 : Forces 14 118 13 [1,3,12,7,0,9,5,0,11,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step135707 : Forces 14 118 14 [1,3,0,7,12,9,5,0,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135708 : Forces 14 118 14 [1,3,13,7,12,9,5,0,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135709 : Forces 14 118 14 [1,3,0,7,12,9,5,13,11,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step135710 : Forces 14 118 14 [1,3,0,7,12,9,5,0,11,13,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c24418820c2)] ?_
  decide +kernel

theorem step92365 : Forces 14 118 13 [1,3,0,7,12,9,5,0,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step135707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135709⟩, True.intro⟩, step135710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135711 : Forces 14 118 14 [1,3,0,7,0,9,5,12,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135712 : Forces 14 118 14 [1,3,13,7,0,9,5,12,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step174335 : Forces 14 118 16 [1,3,0,7,13,9,5,12,11,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174336 : Forces 14 118 16 [1,3,15,7,13,9,5,12,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174337 : Forces 14 118 16 [1,3,0,7,13,9,5,12,11,15,10,6,2] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step162323 : Forces 14 118 15 [1,3,0,7,13,9,5,12,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step174335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135713 : Forces 14 118 14 [1,3,0,7,13,9,5,12,11,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step162323
  decide +kernel

theorem step135714 : Forces 14 118 14 [1,3,0,7,0,9,5,12,11,13,10,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step92366 : Forces 14 118 13 [1,3,0,7,0,9,5,12,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step135711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135712⟩, True.intro⟩, step135713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92367 : Forces 14 118 13 [1,3,0,7,0,9,5,0,11,12,10,6,2] [] Required := by
  refine priced 25 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52957 : Forces 14 118 12 [1,3,0,7,0,9,5,0,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step92363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92364⟩, True.intro⟩, step92365⟩, True.intro⟩, True.intro⟩, step92366⟩, True.intro⟩, step92367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52958 : Forces 14 118 12 [1,3,0,7,0,9,5,0,0,11,10,6,2] [] Required := by
  refine priced 10003 [(278,p 0xdaa520e250622394824418820c2),(278,p 0xbaa4a0e21061e394824418820c2),(833,p 0xba64a0e21061e394824418820c2),(278,p 0xba64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28745 : Forces 14 118 11 [1,3,0,7,0,9,5,0,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step52953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52954⟩, True.intro⟩, step52955⟩, True.intro⟩, True.intro⟩, step52956⟩, step52957⟩, step52958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15357 : Forces 14 118 10 [1,3,0,7,0,9,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28740⟩, True.intro⟩, step28741⟩, True.intro⟩, True.intro⟩, step28742⟩, step28743⟩, step28744⟩, step28745⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
