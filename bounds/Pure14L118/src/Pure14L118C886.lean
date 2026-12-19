import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39658 : Forces 14 118 11 [1,6,0,8,0,0,0,4,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step39659 : Forces 14 118 11 [1,6,10,8,0,0,0,4,9,0,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x6db294914a41344d18a40a51852882942),(667,p 0x1b6ca52452904d13462902946),(333,p 0x1b5ca52452904d13462902946),(667,p 0x1b5ca52452904d13452902946)] ?_
  decide +kernel

theorem step75831 : Forces 14 118 12 [1,6,0,8,10,0,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step75832 : Forces 14 118 12 [1,6,11,8,10,0,0,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step75833 : Forces 14 118 12 [1,6,0,8,10,11,0,4,9,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step123570 : Forces 14 118 13 [1,6,0,8,10,0,11,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step123571 : Forces 14 118 13 [1,6,12,8,10,0,11,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step123572 : Forces 14 118 13 [1,6,0,8,10,12,11,4,9,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0x36d9aa48d520528e34618830c2),(1,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step123573 : Forces 14 118 13 [1,6,0,8,10,0,11,4,9,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123574 : Forces 14 118 13 [1,6,0,8,10,0,11,4,9,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step75834 : Forces 14 118 12 [1,6,0,8,10,0,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123571⟩, True.intro⟩, True.intro⟩, step123572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123573⟩, step123574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75835 : Forces 14 118 12 [1,6,0,8,10,0,0,4,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step123575 : Forces 14 118 13 [1,6,0,8,10,0,0,4,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step123576 : Forces 14 118 13 [1,6,12,8,10,0,0,4,9,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step123577 : Forces 14 118 13 [1,6,0,8,10,12,0,4,9,0,11,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(238,p 0xa52841ce24318818c2),(477,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step123578 : Forces 14 118 13 [1,6,0,8,10,0,12,4,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123579 : Forces 14 118 13 [1,6,0,8,10,0,0,4,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step75836 : Forces 14 118 12 [1,6,0,8,10,0,0,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step123575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123576⟩, True.intro⟩, True.intro⟩, step123577⟩, step123578⟩, True.intro⟩, True.intro⟩, step123579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39660 : Forces 14 118 11 [1,6,0,8,10,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step75831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75832⟩, True.intro⟩, True.intro⟩, step75833⟩, step75834⟩, True.intro⟩, True.intro⟩, step75835⟩, step75836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75837 : Forces 14 118 12 [1,6,0,8,0,10,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step75838 : Forces 14 118 12 [1,6,11,8,0,10,0,4,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdb6529229482641cc3462902946),(1,p 0xdae529229482641cc3462902946)] ?_
  decide +kernel

theorem step75839 : Forces 14 118 12 [1,6,0,8,11,10,0,4,9,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step123580 : Forces 14 118 13 [1,6,0,8,0,10,11,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step123581 : Forces 14 118 13 [1,6,12,8,0,10,11,4,9,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xdb6529229481e3148),(1,p 0xdaa529229481a3148)] ?_
  decide +kernel

theorem step123582 : Forces 14 118 13 [1,6,0,8,12,10,11,4,9,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6db35491aa40b51c528c34618830c2),(1,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step123583 : Forces 14 118 13 [1,6,0,8,0,10,11,4,9,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step123584 : Forces 14 118 13 [1,6,0,8,0,10,11,4,9,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step75840 : Forces 14 118 12 [1,6,0,8,0,10,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123581⟩, True.intro⟩, step123582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123583⟩, step123584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75841 : Forces 14 118 12 [1,6,0,8,0,10,0,4,9,11,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step123585 : Forces 14 118 13 [1,6,0,8,0,10,0,4,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step123586 : Forces 14 118 13 [1,6,12,8,0,10,0,4,9,0,11,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x36529229482641cc3462902946),(1428,p 0x529420e7162948)] ?_
  decide +kernel

theorem step179662 : Forces 14 118 16 [1,6,0,8,12,10,0,4,9,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179663 : Forces 14 118 16 [1,6,15,8,12,10,0,4,9,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step186159 : Forces 14 118 18 [1,6,0,8,12,10,15,4,9,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186160 : Forces 14 118 18 [1,6,17,8,12,10,15,4,9,0,11,3,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step186161 : Forces 14 118 18 [1,6,0,8,12,10,15,4,9,17,11,3,2] [] Required := by
  refine collision 6 9 9 11 28 ?_
  decide +kernel

theorem step184302 : Forces 14 118 17 [1,6,0,8,12,10,15,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step186159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179664 : Forces 14 118 16 [1,6,0,8,12,10,15,4,9,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184302
  decide +kernel

theorem step179665 : Forces 14 118 16 [1,6,0,8,12,10,0,4,9,15,11,3,2] [] Required := by
  refine priced 10002 [(96,p 0xa92730939439c834618830c2),(605,p 0xa92730839439c834518828c2),(127,p 0x4c939839ca2c418820c2),(159,p 0x4c939839ca24418820c2),(32,p 0x2639cc24418820c2),(255,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step171463 : Forces 14 118 15 [1,6,0,8,12,10,0,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step179662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179664⟩, True.intro⟩, True.intro⟩, step179665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156009 : Forces 14 118 14 [1,6,0,8,12,10,0,4,9,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171463
  decide +kernel

theorem step123587 : Forces 14 118 13 [1,6,0,8,12,10,0,4,9,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step156009
  decide +kernel

theorem step123588 : Forces 14 118 13 [1,6,0,8,0,10,12,4,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123589 : Forces 14 118 13 [1,6,0,8,0,10,0,4,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step75842 : Forces 14 118 12 [1,6,0,8,0,10,0,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step123585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123586⟩, True.intro⟩, step123587⟩, True.intro⟩, step123588⟩, True.intro⟩, True.intro⟩, step123589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39661 : Forces 14 118 11 [1,6,0,8,0,10,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step75837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75838⟩, True.intro⟩, step75839⟩, True.intro⟩, step75840⟩, True.intro⟩, True.intro⟩, step75841⟩, step75842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75843 : Forces 14 118 12 [1,6,0,8,0,0,10,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step75844 : Forces 14 118 12 [1,6,11,8,0,0,10,4,9,0,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x36c94a48a52089a2948),(1429,p 0x36a94a48a52089a2948),(714,p 0x36a94a48a5207962948)] ?_
  decide +kernel

theorem step123590 : Forces 14 118 13 [1,6,0,8,11,0,10,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step123591 : Forces 14 118 13 [1,6,12,8,11,0,10,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step123592 : Forces 14 118 13 [1,6,0,8,11,12,10,4,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step123593 : Forces 14 118 13 [1,6,0,8,11,0,10,4,9,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123594 : Forces 14 118 13 [1,6,0,8,11,0,10,4,9,0,12,3,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48c520528e4c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step75845 : Forces 14 118 12 [1,6,0,8,11,0,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123591⟩, True.intro⟩, True.intro⟩, step123592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123593⟩, step123594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123595 : Forces 14 118 13 [1,6,0,8,0,11,10,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step123596 : Forces 14 118 13 [1,6,12,8,0,11,10,4,9,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xdb6529229481e3148),(1,p 0xdaa529229481a3148)] ?_
  decide +kernel

theorem step123597 : Forces 14 118 13 [1,6,0,8,12,11,10,4,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step123598 : Forces 14 118 13 [1,6,0,8,0,11,10,4,9,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step123599 : Forces 14 118 13 [1,6,0,8,0,11,10,4,9,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step75846 : Forces 14 118 12 [1,6,0,8,0,11,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123596⟩, True.intro⟩, step123597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123598⟩, step123599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75847 : Forces 14 118 12 [1,6,0,8,0,0,10,4,9,11,0,3,2] [] Required := by
  refine priced 9997 [(508,p 0x1b356a1ab48d5a0aa6414834518828c2),(170,p 0xd9ab50b5a49a231482c518828c2),(339,p 0x6cd5a889a29482c418820c2),(169,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step75848 : Forces 14 118 12 [1,6,0,8,0,0,10,4,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39662 : Forces 14 118 11 [1,6,0,8,0,0,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step75843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75844⟩, True.intro⟩, step75845⟩, step75846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75847⟩, step75848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39663 : Forces 14 118 11 [1,6,0,8,0,0,0,4,9,10,0,3,2] [] Required := by
  refine priced 196 [(5,p 0x6cd5a86ad235682aaa6414834618830c2),(3,p 0x6cd5a86ad235682aaa6414834518828c2),(4,p 0x6cd5a86ad235682a9a2314834518828c2),(6,p 0x1b356a2a89a31482c418820c2),(4,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step39664 : Forces 14 118 11 [1,6,0,8,0,0,0,4,9,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step21307 : Forces 14 118 10 [1,6,0,8,0,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step39658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39659⟩, True.intro⟩, step39660⟩, step39661⟩, step39662⟩, True.intro⟩, True.intro⟩, step39663⟩, step39664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39665 : Forces 14 118 11 [1,6,0,8,0,0,0,4,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step39666 : Forces 14 118 11 [1,6,10,8,0,0,0,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941544f18a40a51852882942),(834,p 0x1b356a2a52504d13452902946),(833,p 0x94a4318c)] ?_
  decide +kernel

theorem step75849 : Forces 14 118 12 [1,6,0,8,10,0,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step75850 : Forces 14 118 12 [1,6,11,8,10,0,0,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step123600 : Forces 14 118 13 [1,6,0,8,10,11,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123601 : Forces 14 118 13 [1,6,12,8,10,11,0,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step156010 : Forces 14 118 14 [1,6,0,8,10,11,12,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156011 : Forces 14 118 14 [1,6,13,8,10,11,12,4,0,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step156012 : Forces 14 118 14 [1,6,0,8,10,11,12,4,13,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step156013 : Forces 14 118 14 [1,6,0,8,10,11,12,4,0,9,13,3,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step123602 : Forces 14 118 13 [1,6,0,8,10,11,12,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156012⟩, True.intro⟩, step156013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123603 : Forces 14 118 13 [1,6,0,8,10,11,0,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step123604 : Forces 14 118 13 [1,6,0,8,10,11,0,4,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step75851 : Forces 14 118 12 [1,6,0,8,10,11,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123602⟩, True.intro⟩, step123603⟩, True.intro⟩, step123604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123605 : Forces 14 118 13 [1,6,0,8,10,0,11,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123606 : Forces 14 118 13 [1,6,12,8,10,0,11,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step156014 : Forces 14 118 14 [1,6,0,8,10,12,11,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156015 : Forces 14 118 14 [1,6,13,8,10,12,11,4,0,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step156016 : Forces 14 118 14 [1,6,0,8,10,12,11,4,13,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step156017 : Forces 14 118 14 [1,6,0,8,10,12,11,4,0,9,13,3,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step123607 : Forces 14 118 13 [1,6,0,8,10,12,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156016⟩, True.intro⟩, step156017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123608 : Forces 14 118 13 [1,6,0,8,10,0,11,4,12,9,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123609 : Forces 14 118 13 [1,6,0,8,10,0,11,4,0,9,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step75852 : Forces 14 118 12 [1,6,0,8,10,0,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123606⟩, True.intro⟩, True.intro⟩, step123607⟩, True.intro⟩, True.intro⟩, step123608⟩, True.intro⟩, step123609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75853 : Forces 14 118 12 [1,6,0,8,10,0,0,4,11,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step75854 : Forces 14 118 12 [1,6,0,8,10,0,0,4,0,9,11,3,2] [] Required := by
  refine priced 10004 [(488,p 0xd9a94154c8314418834518828c2),(732,p 0xa94941344731431882c418820c2),(243,p 0x1e318c)] ?_
  decide +kernel

theorem step39667 : Forces 14 118 11 [1,6,0,8,10,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step75849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75850⟩, True.intro⟩, True.intro⟩, step75851⟩, step75852⟩, True.intro⟩, step75853⟩, True.intro⟩, step75854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75855 : Forces 14 118 12 [1,6,0,8,0,10,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step75856 : Forces 14 118 12 [1,6,11,8,0,10,0,4,0,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51529282641cc3c62902946),(1,p 0xd9ab51529282641cc3462902946),(1,p 0xd96b51529282641cc3462902946)] ?_
  decide +kernel

theorem step123610 : Forces 14 118 13 [1,6,0,8,11,10,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123611 : Forces 14 118 13 [1,6,12,8,11,10,0,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step156018 : Forces 14 118 14 [1,6,0,8,11,10,12,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156019 : Forces 14 118 14 [1,6,13,8,11,10,12,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step156020 : Forces 14 118 14 [1,6,0,8,11,10,12,4,13,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step156021 : Forces 14 118 14 [1,6,0,8,11,10,12,4,0,9,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step123612 : Forces 14 118 13 [1,6,0,8,11,10,12,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156020⟩, True.intro⟩, step156021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123613 : Forces 14 118 13 [1,6,0,8,11,10,0,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step123614 : Forces 14 118 13 [1,6,0,8,11,10,0,4,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step75857 : Forces 14 118 12 [1,6,0,8,11,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123612⟩, True.intro⟩, step123613⟩, True.intro⟩, step123614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123615 : Forces 14 118 13 [1,6,0,8,0,10,11,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step123616 : Forces 14 118 13 [1,6,12,8,0,10,11,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c3c62902946),(834,p 0x366ad454a4a04a4e3c62902946)] ?_
  decide +kernel

theorem step156022 : Forces 14 118 14 [1,6,0,8,12,10,11,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156023 : Forces 14 118 14 [1,6,13,8,12,10,11,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step156024 : Forces 14 118 14 [1,6,0,8,12,10,11,4,13,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step156025 : Forces 14 118 14 [1,6,0,8,12,10,11,4,0,9,13,3,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step123617 : Forces 14 118 13 [1,6,0,8,12,10,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156024⟩, True.intro⟩, step156025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123618 : Forces 14 118 13 [1,6,0,8,0,10,11,4,12,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step123619 : Forces 14 118 13 [1,6,0,8,0,10,11,4,0,9,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step75858 : Forces 14 118 12 [1,6,0,8,0,10,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123616⟩, True.intro⟩, step123617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123618⟩, True.intro⟩, step123619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75859 : Forces 14 118 12 [1,6,0,8,0,10,0,4,11,9,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step75860 : Forces 14 118 12 [1,6,0,8,0,10,0,4,0,9,11,3,2] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step39668 : Forces 14 118 11 [1,6,0,8,0,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step75855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75856⟩, True.intro⟩, step75857⟩, True.intro⟩, step75858⟩, True.intro⟩, step75859⟩, True.intro⟩, step75860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75861 : Forces 14 118 12 [1,6,0,8,0,0,10,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step75862 : Forces 14 118 12 [1,6,11,8,0,0,10,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step123620 : Forces 14 118 13 [1,6,0,8,11,0,10,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123621 : Forces 14 118 13 [1,6,12,8,11,0,10,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step156026 : Forces 14 118 14 [1,6,0,8,11,12,10,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156027 : Forces 14 118 14 [1,6,13,8,11,12,10,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step156028 : Forces 14 118 14 [1,6,0,8,11,12,10,4,13,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step156029 : Forces 14 118 14 [1,6,0,8,11,12,10,4,0,9,13,3,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step123622 : Forces 14 118 13 [1,6,0,8,11,12,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156028⟩, True.intro⟩, step156029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123623 : Forces 14 118 13 [1,6,0,8,11,0,10,4,12,9,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step156030 : Forces 14 118 14 [1,6,0,8,11,0,10,4,0,9,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156031 : Forces 14 118 14 [1,6,13,8,11,0,10,4,0,9,12,3,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step156032 : Forces 14 118 14 [1,6,0,8,11,13,10,4,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step156033 : Forces 14 118 14 [1,6,0,8,11,0,10,4,13,9,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step123624 : Forces 14 118 13 [1,6,0,8,11,0,10,4,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step156030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156031⟩, True.intro⟩, True.intro⟩, step156032⟩, True.intro⟩, True.intro⟩, step156033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75863 : Forces 14 118 12 [1,6,0,8,11,0,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123621⟩, True.intro⟩, True.intro⟩, step123622⟩, True.intro⟩, True.intro⟩, step123623⟩, True.intro⟩, step123624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123625 : Forces 14 118 13 [1,6,0,8,0,11,10,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step123626 : Forces 14 118 13 [1,6,12,8,0,11,10,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c3c62902946),(834,p 0x366ad454a4a04a4e3c62902946)] ?_
  decide +kernel

theorem step156034 : Forces 14 118 14 [1,6,0,8,12,11,10,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156035 : Forces 14 118 14 [1,6,13,8,12,11,10,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step156036 : Forces 14 118 14 [1,6,0,8,12,11,10,4,13,9,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad02c518828c2),(370,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step156037 : Forces 14 118 14 [1,6,0,8,12,11,10,4,0,9,13,3,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step123627 : Forces 14 118 13 [1,6,0,8,12,11,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156036⟩, True.intro⟩, step156037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123628 : Forces 14 118 13 [1,6,0,8,0,11,10,4,12,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step123629 : Forces 14 118 13 [1,6,0,8,0,11,10,4,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step75864 : Forces 14 118 12 [1,6,0,8,0,11,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123626⟩, True.intro⟩, step123627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123628⟩, True.intro⟩, step123629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75865 : Forces 14 118 12 [1,6,0,8,0,0,10,4,11,9,0,3,2] [] Required := by
  refine priced 9997 [(508,p 0x1b356a1ab48d5a0aa6414834518828c2),(170,p 0xd9ab50b5a49a231482c518828c2),(339,p 0x6cd5a889a29482c418820c2),(169,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step75866 : Forces 14 118 12 [1,6,0,8,0,0,10,4,0,9,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39669 : Forces 14 118 11 [1,6,0,8,0,0,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step75861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75862⟩, True.intro⟩, step75863⟩, step75864⟩, True.intro⟩, True.intro⟩, step75865⟩, True.intro⟩, step75866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39670 : Forces 14 118 11 [1,6,0,8,0,0,0,4,10,9,0,3,2] [] Required := by
  refine priced 196 [(5,p 0x6cd5a86ad235682aaa6414834618830c2),(3,p 0x6cd5a86ad235682aaa6414834518828c2),(4,p 0x6cd5a86ad235682a9a2314834518828c2),(6,p 0x1b356a2a89a31482c418820c2),(4,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step39671 : Forces 14 118 11 [1,6,0,8,0,0,0,4,0,9,10,3,2] [] Required := by
  refine priced 10005 [(455,p 0x1b35282a9a2414834518828c2),(454,p 0x1529282689e314824418820c2),(455,p 0x1529282289a314824418820c2),(454,p 0x739c294a)] ?_
  decide +kernel

theorem step21308 : Forces 14 118 10 [1,6,0,8,0,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39666⟩, True.intro⟩, step39667⟩, step39668⟩, step39669⟩, True.intro⟩, step39670⟩, True.intro⟩, step39671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39672 : Forces 14 118 11 [1,6,0,8,0,0,0,4,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step39673 : Forces 14 118 11 [1,6,10,8,0,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x5d32528226962948)] ?_
  decide +kernel

theorem step75867 : Forces 14 118 12 [1,6,0,8,10,0,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step75868 : Forces 14 118 12 [1,6,11,8,10,0,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step156038 : Forces 14 118 14 [1,6,0,8,10,11,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156039 : Forces 14 118 14 [1,6,13,8,10,11,0,4,0,0,9,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step179666 : Forces 14 118 16 [1,6,0,8,10,11,13,4,0,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step179667 : Forces 14 118 16 [1,6,15,8,10,11,13,4,0,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step179668 : Forces 14 118 16 [1,6,0,8,10,11,13,4,15,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step179669 : Forces 14 118 16 [1,6,0,8,10,11,13,4,0,15,9,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step171464 : Forces 14 118 15 [1,6,0,8,10,11,13,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step179666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179668⟩, step179669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156040 : Forces 14 118 14 [1,6,0,8,10,11,13,4,0,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171464
  decide +kernel

theorem step179670 : Forces 14 118 16 [1,6,0,8,10,11,0,4,13,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179671 : Forces 14 118 16 [1,6,15,8,10,11,0,4,13,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step179672 : Forces 14 118 16 [1,6,0,8,10,11,15,4,13,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step179673 : Forces 14 118 16 [1,6,0,8,10,11,0,4,13,15,9,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step171465 : Forces 14 118 15 [1,6,0,8,10,11,0,4,13,0,9,3,2] [] Required := by
  refine splitGap ?_ step179670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179672⟩, True.intro⟩, True.intro⟩, step179673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156041 : Forces 14 118 14 [1,6,0,8,10,11,0,4,13,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171465
  decide +kernel

theorem step179674 : Forces 14 118 16 [1,6,0,8,10,11,0,4,0,13,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step179675 : Forces 14 118 16 [1,6,15,8,10,11,0,4,0,13,9,3,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step184303 : Forces 14 118 17 [1,6,0,8,10,11,15,4,0,13,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step184304 : Forces 14 118 17 [1,6,16,8,10,11,15,4,0,13,9,3,2] [] Required := by
  refine collision 1 3 9 11 22 ?_
  decide +kernel

theorem step184305 : Forces 14 118 17 [1,6,0,8,10,11,15,4,16,13,9,3,2] [] Required := by
  refine collision 3 6 8 10 29 ?_
  decide +kernel

theorem step179676 : Forces 14 118 16 [1,6,0,8,10,11,15,4,0,13,9,3,2] [] Required := by
  refine splitGap ?_ step184303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179677 : Forces 14 118 16 [1,6,0,8,10,11,0,4,15,13,9,3,2] [] Required := by
  refine priced 10 [(1,p 0xa92730839439c834518828c2)] ?_
  decide +kernel

theorem step171466 : Forces 14 118 15 [1,6,0,8,10,11,0,4,0,13,9,3,2] [] Required := by
  refine splitGap ?_ step179674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179676⟩, True.intro⟩, step179677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156042 : Forces 14 118 14 [1,6,0,8,10,11,0,4,0,13,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171466
  decide +kernel

theorem step123630 : Forces 14 118 13 [1,6,0,8,10,11,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step156038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156040⟩, True.intro⟩, step156041⟩, step156042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75869 : Forces 14 118 12 [1,6,0,8,10,11,0,4,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step123630
  decide +kernel

theorem step75870 : Forces 14 118 12 [1,6,0,8,10,0,11,4,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step75871 : Forces 14 118 12 [1,6,0,8,10,0,0,4,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x52943c631818c6)] ?_
  decide +kernel

theorem step75872 : Forces 14 118 12 [1,6,0,8,10,0,0,4,0,11,9,3,2] [] Required := by
  refine priced 10004 [(455,p 0xd9a94154c8314418834518828c2),(1363,p 0x5494a089e318a24318818c2),(909,p 0x1e318c)] ?_
  decide +kernel

theorem step39674 : Forces 14 118 11 [1,6,0,8,10,0,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step75867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75868⟩, True.intro⟩, True.intro⟩, step75869⟩, step75870⟩, True.intro⟩, step75871⟩, step75872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75873 : Forces 14 118 12 [1,6,0,8,0,10,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step75874 : Forces 14 118 12 [1,6,11,8,0,10,0,4,0,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x36a92941120e61a3148),(1,p 0x12948739c294a),(1,p 0x4a52)] ?_
  decide +kernel

theorem step156043 : Forces 14 118 14 [1,6,0,8,11,10,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156044 : Forces 14 118 14 [1,6,13,8,11,10,0,4,0,0,9,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step179678 : Forces 14 118 16 [1,6,0,8,11,10,13,4,0,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step179679 : Forces 14 118 16 [1,6,15,8,11,10,13,4,0,0,9,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step179680 : Forces 14 118 16 [1,6,0,8,11,10,13,4,15,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step179681 : Forces 14 118 16 [1,6,0,8,11,10,13,4,0,15,9,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step171467 : Forces 14 118 15 [1,6,0,8,11,10,13,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step179678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179680⟩, step179681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156045 : Forces 14 118 14 [1,6,0,8,11,10,13,4,0,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171467
  decide +kernel

theorem step179682 : Forces 14 118 16 [1,6,0,8,11,10,0,4,13,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179683 : Forces 14 118 16 [1,6,15,8,11,10,0,4,13,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step179684 : Forces 14 118 16 [1,6,0,8,11,10,15,4,13,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step179685 : Forces 14 118 16 [1,6,0,8,11,10,0,4,13,15,9,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step171468 : Forces 14 118 15 [1,6,0,8,11,10,0,4,13,0,9,3,2] [] Required := by
  refine splitGap ?_ step179682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179684⟩, True.intro⟩, True.intro⟩, step179685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156046 : Forces 14 118 14 [1,6,0,8,11,10,0,4,13,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171468
  decide +kernel

theorem step179686 : Forces 14 118 16 [1,6,0,8,11,10,0,4,0,13,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step179687 : Forces 14 118 16 [1,6,15,8,11,10,0,4,0,13,9,3,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step179688 : Forces 14 118 16 [1,6,0,8,11,10,15,4,0,13,9,3,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step179689 : Forces 14 118 16 [1,6,0,8,11,10,0,4,15,13,9,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step171469 : Forces 14 118 15 [1,6,0,8,11,10,0,4,0,13,9,3,2] [] Required := by
  refine splitGap ?_ step179686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179688⟩, True.intro⟩, step179689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156047 : Forces 14 118 14 [1,6,0,8,11,10,0,4,0,13,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171469
  decide +kernel

theorem step123631 : Forces 14 118 13 [1,6,0,8,11,10,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step156043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156045⟩, True.intro⟩, step156046⟩, step156047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75875 : Forces 14 118 12 [1,6,0,8,11,10,0,4,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step123631
  decide +kernel

theorem step75876 : Forces 14 118 12 [1,6,0,8,0,10,11,4,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948529418c6)] ?_
  decide +kernel

theorem step75877 : Forces 14 118 12 [1,6,0,8,0,10,0,4,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a0e738529418c6)] ?_
  decide +kernel

theorem step75878 : Forces 14 118 12 [1,6,0,8,0,10,0,4,0,11,9,3,2] [] Required := by
  refine priced 10005 [(455,p 0xd9a941524e622414834518828c2),(454,p 0xa94941320e61e314824418820c2),(455,p 0xa94941120e61a314824418820c2),(454,p 0x739c294a)] ?_
  decide +kernel

theorem step39675 : Forces 14 118 11 [1,6,0,8,0,10,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step75873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75874⟩, True.intro⟩, step75875⟩, True.intro⟩, step75876⟩, True.intro⟩, step75877⟩, step75878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39676 : Forces 14 118 11 [1,6,0,8,0,0,10,4,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step39677 : Forces 14 118 11 [1,6,0,8,0,0,0,4,10,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step39678 : Forces 14 118 11 [1,6,0,8,0,0,0,4,0,10,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1729282689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step21309 : Forces 14 118 10 [1,6,0,8,0,0,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step39672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39673⟩, True.intro⟩, step39674⟩, step39675⟩, step39676⟩, True.intro⟩, step39677⟩, step39678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21310 : Forces 14 118 10 [1,6,0,0,8,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
