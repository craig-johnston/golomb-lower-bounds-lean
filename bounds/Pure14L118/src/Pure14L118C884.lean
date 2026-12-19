import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39637 : Forces 14 118 11 [1,6,0,8,9,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step39638 : Forces 14 118 11 [1,6,10,8,9,0,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step75747 : Forces 14 118 12 [1,6,0,8,9,10,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step75748 : Forces 14 118 12 [1,6,11,8,9,10,0,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step123400 : Forces 14 118 13 [1,6,0,8,9,10,11,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step123401 : Forces 14 118 13 [1,6,12,8,9,10,11,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step123402 : Forces 14 118 13 [1,6,0,8,9,10,11,4,12,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step123403 : Forces 14 118 13 [1,6,0,8,9,10,11,4,0,12,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35281493894984a4a34518828c2),(833,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step123404 : Forces 14 118 13 [1,6,0,8,9,10,11,4,0,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75749 : Forces 14 118 12 [1,6,0,8,9,10,11,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step123400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123402⟩, step123403⟩, step123404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75750 : Forces 14 118 12 [1,6,0,8,9,10,0,4,11,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step123405 : Forces 14 118 13 [1,6,0,8,9,10,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123406 : Forces 14 118 13 [1,6,12,8,9,10,0,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step155954 : Forces 14 118 14 [1,6,0,8,9,10,12,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step155955 : Forces 14 118 14 [1,6,13,8,9,10,12,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step155956 : Forces 14 118 14 [1,6,0,8,9,10,12,4,13,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step155957 : Forces 14 118 14 [1,6,0,8,9,10,12,4,0,11,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step123407 : Forces 14 118 13 [1,6,0,8,9,10,12,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step155954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155956⟩, True.intro⟩, step155957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123408 : Forces 14 118 13 [1,6,0,8,9,10,0,4,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step123409 : Forces 14 118 13 [1,6,0,8,9,10,0,4,0,11,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75751 : Forces 14 118 12 [1,6,0,8,9,10,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123407⟩, True.intro⟩, step123408⟩, True.intro⟩, step123409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123410 : Forces 14 118 13 [1,6,0,8,9,10,0,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123411 : Forces 14 118 13 [1,6,12,8,9,10,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step123412 : Forces 14 118 13 [1,6,0,8,9,10,12,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123413 : Forces 14 118 13 [1,6,0,8,9,10,0,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step155958 : Forces 14 118 14 [1,6,0,8,9,10,0,4,0,12,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step155959 : Forces 14 118 14 [1,6,13,8,9,10,0,4,0,12,11,3,2] [] Required := by
  refine collision 0 4 9 13 28 ?_
  decide +kernel

theorem step155960 : Forces 14 118 14 [1,6,0,8,9,10,13,4,0,12,11,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step155961 : Forces 14 118 14 [1,6,0,8,9,10,0,4,13,12,11,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step123414 : Forces 14 118 13 [1,6,0,8,9,10,0,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step155958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155960⟩, True.intro⟩, step155961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75752 : Forces 14 118 12 [1,6,0,8,9,10,0,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step123410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123412⟩, True.intro⟩, step123413⟩, step123414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39639 : Forces 14 118 11 [1,6,0,8,9,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75749⟩, True.intro⟩, step75750⟩, step75751⟩, step75752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75753 : Forces 14 118 12 [1,6,0,8,9,0,10,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step75754 : Forces 14 118 12 [1,6,11,8,9,0,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step123415 : Forces 14 118 13 [1,6,0,8,9,11,10,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step123416 : Forces 14 118 13 [1,6,12,8,9,11,10,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step123417 : Forces 14 118 13 [1,6,0,8,9,11,10,4,12,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520528e34518828c2),(217,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step123418 : Forces 14 118 13 [1,6,0,8,9,11,10,4,0,12,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35281493894984a4a34518828c2),(833,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step123419 : Forces 14 118 13 [1,6,0,8,9,11,10,4,0,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75755 : Forces 14 118 12 [1,6,0,8,9,11,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step123415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123417⟩, step123418⟩, step123419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123420 : Forces 14 118 13 [1,6,0,8,9,0,10,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step123421 : Forces 14 118 13 [1,6,12,8,9,0,10,4,11,0,0,3,2] [] Required := by
  refine priced 10002 [(952,p 0x36d94a48a520528e4483143188),(477,p 0xdb65292294822398a),(476,p 0x6ca528398c)] ?_
  decide +kernel

theorem step123422 : Forces 14 118 13 [1,6,0,8,9,12,10,4,11,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520528e34518828c2),(217,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step123423 : Forces 14 118 13 [1,6,0,8,9,0,10,4,11,12,0,3,2] [] Required := by
  refine priced 10003 [(625,p 0xd9ab50d5a46ad04c8314418834518828c2),(313,p 0x366ad44c831431882c518828c2),(104,p 0x366ad444731431882c518828c2)] ?_
  decide +kernel

theorem step123424 : Forces 14 118 13 [1,6,0,8,9,0,10,4,11,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75756 : Forces 14 118 12 [1,6,0,8,9,0,10,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step123420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123421⟩, True.intro⟩, True.intro⟩, step123422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123423⟩, step123424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123425 : Forces 14 118 13 [1,6,0,8,9,0,10,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123426 : Forces 14 118 13 [1,6,12,8,9,0,10,4,0,11,0,3,2] [] Required := by
  refine priced 9999 [(435,p 0x366ad46cb4a0524e4c83143988),(869,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step155962 : Forces 14 118 14 [1,6,0,8,9,12,10,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step155963 : Forces 14 118 14 [1,6,13,8,9,12,10,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step155964 : Forces 14 118 14 [1,6,0,8,9,12,10,4,13,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step155965 : Forces 14 118 14 [1,6,0,8,9,12,10,4,0,11,13,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step123427 : Forces 14 118 13 [1,6,0,8,9,12,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step155962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155964⟩, True.intro⟩, step155965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123428 : Forces 14 118 13 [1,6,0,8,9,0,10,4,12,11,0,3,2] [] Required := by
  refine priced 10003 [(625,p 0xd9ab50d5a46ad04c8314418834518828c2),(313,p 0x366ad44c831431882c518828c2),(104,p 0x366ad444731431882c518828c2)] ?_
  decide +kernel

theorem step123429 : Forces 14 118 13 [1,6,0,8,9,0,10,4,0,11,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75757 : Forces 14 118 12 [1,6,0,8,9,0,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123426⟩, True.intro⟩, True.intro⟩, step123427⟩, True.intro⟩, True.intro⟩, step123428⟩, True.intro⟩, step123429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75758 : Forces 14 118 12 [1,6,0,8,9,0,10,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39640 : Forces 14 118 11 [1,6,0,8,9,0,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75754⟩, True.intro⟩, True.intro⟩, step75755⟩, True.intro⟩, True.intro⟩, step75756⟩, step75757⟩, step75758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75759 : Forces 14 118 12 [1,6,0,8,9,0,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step75760 : Forces 14 118 12 [1,6,11,8,9,0,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step75761 : Forces 14 118 12 [1,6,0,8,9,11,0,4,10,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step123430 : Forces 14 118 13 [1,6,0,8,9,0,11,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step123431 : Forces 14 118 13 [1,6,12,8,9,0,11,4,10,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b6ca52452904473143188)] ?_
  decide +kernel

theorem step123432 : Forces 14 118 13 [1,6,0,8,9,12,11,4,10,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0x36d9aa48d520528e34618830c2),(1,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step123433 : Forces 14 118 13 [1,6,0,8,9,0,11,4,10,12,0,3,2] [] Required := by
  refine priced 10003 [(625,p 0xd9ab50d5a46ad04c8314418834518828c2),(313,p 0x366ad44c831431882c518828c2),(104,p 0x366ad444731431882c518828c2)] ?_
  decide +kernel

theorem step123434 : Forces 14 118 13 [1,6,0,8,9,0,11,4,10,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75762 : Forces 14 118 12 [1,6,0,8,9,0,11,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step123430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123431⟩, True.intro⟩, True.intro⟩, step123432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123433⟩, step123434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75763 : Forces 14 118 12 [1,6,0,8,9,0,0,4,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step75764 : Forces 14 118 12 [1,6,0,8,9,0,0,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step39641 : Forces 14 118 11 [1,6,0,8,9,0,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step75759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75760⟩, True.intro⟩, True.intro⟩, step75761⟩, step75762⟩, True.intro⟩, True.intro⟩, step75763⟩, step75764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75765 : Forces 14 118 12 [1,6,0,8,9,0,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step75766 : Forces 14 118 12 [1,6,11,8,9,0,0,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step123435 : Forces 14 118 13 [1,6,0,8,9,11,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123436 : Forces 14 118 13 [1,6,12,8,9,11,0,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step155966 : Forces 14 118 14 [1,6,0,8,9,11,12,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step155967 : Forces 14 118 14 [1,6,13,8,9,11,12,4,0,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step155968 : Forces 14 118 14 [1,6,0,8,9,11,12,4,13,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step155969 : Forces 14 118 14 [1,6,0,8,9,11,12,4,0,10,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step123437 : Forces 14 118 13 [1,6,0,8,9,11,12,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step155966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155968⟩, True.intro⟩, step155969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123438 : Forces 14 118 13 [1,6,0,8,9,11,0,4,12,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step123439 : Forces 14 118 13 [1,6,0,8,9,11,0,4,0,10,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75767 : Forces 14 118 12 [1,6,0,8,9,11,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123437⟩, True.intro⟩, step123438⟩, True.intro⟩, step123439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123440 : Forces 14 118 13 [1,6,0,8,9,0,11,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123441 : Forces 14 118 13 [1,6,12,8,9,0,11,4,0,10,0,3,2] [] Required := by
  refine priced 9999 [(435,p 0x366ad46cb4a0524e4c83143988),(869,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step155970 : Forces 14 118 14 [1,6,0,8,9,12,11,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step155971 : Forces 14 118 14 [1,6,13,8,9,12,11,4,0,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step155972 : Forces 14 118 14 [1,6,0,8,9,12,11,4,13,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step155973 : Forces 14 118 14 [1,6,0,8,9,12,11,4,0,10,13,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step123442 : Forces 14 118 13 [1,6,0,8,9,12,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step155970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155972⟩, True.intro⟩, step155973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123443 : Forces 14 118 13 [1,6,0,8,9,0,11,4,12,10,0,3,2] [] Required := by
  refine priced 10003 [(625,p 0xd9ab50d5a46ad04c8314418834518828c2),(313,p 0x366ad44c831431882c518828c2),(104,p 0x366ad444731431882c518828c2)] ?_
  decide +kernel

theorem step123444 : Forces 14 118 13 [1,6,0,8,9,0,11,4,0,10,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step75768 : Forces 14 118 12 [1,6,0,8,9,0,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123441⟩, True.intro⟩, True.intro⟩, step123442⟩, True.intro⟩, True.intro⟩, step123443⟩, True.intro⟩, step123444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75769 : Forces 14 118 12 [1,6,0,8,9,0,0,4,11,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step123445 : Forces 14 118 13 [1,6,0,8,9,0,0,4,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step123446 : Forces 14 118 13 [1,6,12,8,9,0,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step123447 : Forces 14 118 13 [1,6,0,8,9,12,0,4,0,10,11,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step123448 : Forces 14 118 13 [1,6,0,8,9,0,12,4,0,10,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123449 : Forces 14 118 13 [1,6,0,8,9,0,0,4,12,10,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step75770 : Forces 14 118 12 [1,6,0,8,9,0,0,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step123445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123446⟩, True.intro⟩, True.intro⟩, step123447⟩, step123448⟩, True.intro⟩, step123449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39642 : Forces 14 118 11 [1,6,0,8,9,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75766⟩, True.intro⟩, True.intro⟩, step75767⟩, step75768⟩, True.intro⟩, step75769⟩, True.intro⟩, step75770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75771 : Forces 14 118 12 [1,6,0,8,9,0,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step75772 : Forces 14 118 12 [1,6,11,8,9,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step123450 : Forces 14 118 13 [1,6,0,8,9,11,0,4,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123451 : Forces 14 118 13 [1,6,12,8,9,11,0,4,0,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step171412 : Forces 14 118 15 [1,6,0,8,9,11,12,4,0,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step171413 : Forces 14 118 15 [1,6,14,8,9,11,12,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step171414 : Forces 14 118 15 [1,6,0,8,9,11,12,4,14,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step171415 : Forces 14 118 15 [1,6,0,8,9,11,12,4,0,14,10,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step155974 : Forces 14 118 14 [1,6,0,8,9,11,12,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step171412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171414⟩, step171415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123452 : Forces 14 118 13 [1,6,0,8,9,11,12,4,0,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155974
  decide +kernel

theorem step123453 : Forces 14 118 13 [1,6,0,8,9,11,0,4,12,0,10,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(238,p 0xa52841ce24318818c2),(477,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step171416 : Forces 14 118 15 [1,6,0,8,9,11,0,4,0,12,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171417 : Forces 14 118 15 [1,6,14,8,9,11,0,4,0,12,10,3,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step171418 : Forces 14 118 15 [1,6,0,8,9,11,14,4,0,12,10,3,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step171419 : Forces 14 118 15 [1,6,0,8,9,11,0,4,14,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step155975 : Forces 14 118 14 [1,6,0,8,9,11,0,4,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step171416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171418⟩, True.intro⟩, step171419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123454 : Forces 14 118 13 [1,6,0,8,9,11,0,4,0,12,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155975
  decide +kernel

theorem step75773 : Forces 14 118 12 [1,6,0,8,9,11,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step123450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123452⟩, True.intro⟩, step123453⟩, step123454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75774 : Forces 14 118 12 [1,6,0,8,9,0,11,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step75775 : Forces 14 118 12 [1,6,0,8,9,0,0,4,11,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step123455 : Forces 14 118 13 [1,6,0,8,9,0,0,4,0,11,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step123456 : Forces 14 118 13 [1,6,12,8,9,0,0,4,0,11,10,3,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step123457 : Forces 14 118 13 [1,6,0,8,9,12,0,4,0,11,10,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step171420 : Forces 14 118 15 [1,6,0,8,9,0,12,4,0,11,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171421 : Forces 14 118 15 [1,6,14,8,9,0,12,4,0,11,10,3,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step171422 : Forces 14 118 15 [1,6,0,8,9,14,12,4,0,11,10,3,2] [] Required := by
  refine collision 5 7 9 13 26 ?_
  decide +kernel

theorem step171423 : Forces 14 118 15 [1,6,0,8,9,0,12,4,14,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step155976 : Forces 14 118 14 [1,6,0,8,9,0,12,4,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step171420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171421⟩, True.intro⟩, True.intro⟩, step171422⟩, True.intro⟩, True.intro⟩, step171423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123458 : Forces 14 118 13 [1,6,0,8,9,0,12,4,0,11,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155976
  decide +kernel

theorem step123459 : Forces 14 118 13 [1,6,0,8,9,0,0,4,12,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step75776 : Forces 14 118 12 [1,6,0,8,9,0,0,4,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step123455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123456⟩, True.intro⟩, True.intro⟩, step123457⟩, step123458⟩, True.intro⟩, step123459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39643 : Forces 14 118 11 [1,6,0,8,9,0,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step75771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75772⟩, True.intro⟩, True.intro⟩, step75773⟩, step75774⟩, True.intro⟩, step75775⟩, step75776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21304 : Forces 14 118 10 [1,6,0,8,9,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39638⟩, True.intro⟩, True.intro⟩, step39639⟩, step39640⟩, True.intro⟩, step39641⟩, step39642⟩, step39643⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
