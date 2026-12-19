import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42765 : Forces 14 118 11 [3,1,0,0,0,0,9,6,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step42766 : Forces 14 118 11 [3,1,10,0,0,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step81699 : Forces 14 118 12 [3,1,0,10,0,0,9,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81700 : Forces 14 118 12 [3,1,11,10,0,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step129904 : Forces 14 118 13 [3,1,0,10,11,0,9,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129905 : Forces 14 118 13 [3,1,12,10,11,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step129906 : Forces 14 118 13 [3,1,0,10,11,12,9,6,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step129907 : Forces 14 118 13 [3,1,0,10,11,0,9,6,8,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step159098 : Forces 14 118 14 [3,1,0,10,11,0,9,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159099 : Forces 14 118 14 [3,1,13,10,11,0,9,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step159100 : Forces 14 118 14 [3,1,0,10,11,13,9,6,8,0,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0xd9aa48b520528e2c518828c2),(834,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step159101 : Forces 14 118 14 [3,1,0,10,11,0,9,6,8,13,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step129908 : Forces 14 118 13 [3,1,0,10,11,0,9,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step159098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159099⟩, True.intro⟩, True.intro⟩, step159100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81701 : Forces 14 118 12 [3,1,0,10,11,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129905⟩, True.intro⟩, True.intro⟩, step129906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129907⟩, step129908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129909 : Forces 14 118 13 [3,1,0,10,0,11,9,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129910 : Forces 14 118 13 [3,1,12,10,0,11,9,6,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step129911 : Forces 14 118 13 [3,1,0,10,12,11,9,6,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step129912 : Forces 14 118 13 [3,1,0,10,0,11,9,6,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step159102 : Forces 14 118 14 [3,1,0,10,0,11,9,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159103 : Forces 14 118 14 [3,1,13,10,0,11,9,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step159104 : Forces 14 118 14 [3,1,0,10,13,11,9,6,8,0,12,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step159105 : Forces 14 118 14 [3,1,0,10,0,11,9,6,8,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step129913 : Forces 14 118 13 [3,1,0,10,0,11,9,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step159102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159103⟩, True.intro⟩, step159104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81702 : Forces 14 118 12 [3,1,0,10,0,11,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129910⟩, True.intro⟩, step129911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129912⟩, step129913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81703 : Forces 14 118 12 [3,1,0,10,0,0,9,6,8,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step129914 : Forces 14 118 13 [3,1,0,10,0,0,9,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step129915 : Forces 14 118 13 [3,1,12,10,0,0,9,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step129916 : Forces 14 118 13 [3,1,0,10,12,0,9,6,8,0,11,5,2] [] Required := by
  refine priced 33 [(2,p 0xd9aa48d5205a8e4c931441882c518828c2),(1,p 0x294a1e318a1c318818c2),(4,p 0xa528398c1c318818c2)] ?_
  decide +kernel

theorem step159106 : Forces 14 118 14 [3,1,0,10,0,12,9,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159107 : Forces 14 118 14 [3,1,13,10,0,12,9,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step159108 : Forces 14 118 14 [3,1,0,10,13,12,9,6,8,0,11,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step159109 : Forces 14 118 14 [3,1,0,10,0,12,9,6,8,13,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step129917 : Forces 14 118 13 [3,1,0,10,0,12,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step159106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159107⟩, True.intro⟩, step159108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129918 : Forces 14 118 13 [3,1,0,10,0,0,9,6,8,12,11,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step81704 : Forces 14 118 12 [3,1,0,10,0,0,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step129914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129915⟩, True.intro⟩, step129916⟩, step129917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42767 : Forces 14 118 11 [3,1,0,10,0,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81700⟩, True.intro⟩, step81701⟩, step81702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81703⟩, step81704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81705 : Forces 14 118 12 [3,1,0,0,10,0,9,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step81706 : Forces 14 118 12 [3,1,11,0,10,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step129919 : Forces 14 118 13 [3,1,0,11,10,0,9,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129920 : Forces 14 118 13 [3,1,12,11,10,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step129921 : Forces 14 118 13 [3,1,0,11,10,12,9,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step129922 : Forces 14 118 13 [3,1,0,11,10,0,9,6,8,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step129923 : Forces 14 118 13 [3,1,0,11,10,0,9,6,8,0,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0xd9aa48b520528e4c931439882c518828c2),(417,p 0x294a1e318a1c318818c2),(417,p 0xa528318c1c318818c2)] ?_
  decide +kernel

theorem step81707 : Forces 14 118 12 [3,1,0,11,10,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129920⟩, True.intro⟩, True.intro⟩, step129921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129922⟩, step129923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81708 : Forces 14 118 12 [3,1,0,0,10,11,9,6,8,0,0,5,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step81709 : Forces 14 118 12 [3,1,0,0,10,0,9,6,8,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81710 : Forces 14 118 12 [3,1,0,0,10,0,9,6,8,0,11,5,2] [] Required := by
  refine priced 10003 [(244,p 0x1b35491aa40a51c992629134618828c2),(488,p 0x1b354918a40a51c992628f2c518828c2),(975,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step42768 : Forces 14 118 11 [3,1,0,0,10,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81706⟩, step81707⟩, True.intro⟩, step81708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81709⟩, step81710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42769 : Forces 14 118 11 [3,1,0,0,0,10,9,6,8,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0x6db35491aa40b51c528c4d134618830c2),(555,p 0x1b6ca52452903cd24418820c2),(278,p 0x1b64a52452903cd24418820c2),(556,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step42770 : Forces 14 118 11 [3,1,0,0,0,0,9,6,8,10,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d6916b41344d2c518820c2)] ?_
  decide +kernel

theorem step42771 : Forces 14 118 11 [3,1,0,0,0,0,9,6,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step22588 : Forces 14 118 10 [3,1,0,0,0,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42766⟩, step42767⟩, step42768⟩, step42769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42770⟩, step42771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22589 : Forces 14 118 10 [3,1,0,0,0,0,0,6,8,9,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0xd9ab50d5a46ad05554cf34618828c2),(454,p 0xd9ab50d5a45ad055544d2c518828c2)] ?_
  decide +kernel

theorem step22590 : Forces 14 118 10 [3,1,0,0,0,0,0,6,8,0,9,5,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step22591 : Forces 14 118 10 [3,1,0,0,0,0,0,6,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step22592 : Forces 14 118 10 [3,1,9,0,0,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ab51729282689e68a41852082102),(769,p 0xd9ab51529282689a58841842082102),(1539,p 0x94a479a294a),(769,p 0x1a294a)] ?_
  decide +kernel

theorem step22593 : Forces 14 118 10 [3,1,0,9,0,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 10003 [(179,p 0xd9ab51b35282aaa2414834618830c2),(357,p 0xd9ab51b2d282a9a239482c518828c2),(178,p 0xd9ab51529282689e31482c518820c2),(536,p 0xd9ab51529282689e314824418820c2)] ?_
  decide +kernel

theorem step42772 : Forces 14 118 11 [3,1,0,0,9,0,0,6,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step129924 : Forces 14 118 13 [3,1,10,0,9,0,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step129925 : Forces 14 118 13 [3,1,10,12,9,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step159110 : Forces 14 118 14 [3,1,10,0,9,12,0,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159111 : Forces 14 118 14 [3,1,10,13,9,12,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step159112 : Forces 14 118 14 [3,1,10,0,9,12,13,6,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8b94940a49c68a41852082902),(2,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step159113 : Forces 14 118 14 [3,1,10,0,9,12,0,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step159114 : Forces 14 118 14 [3,1,10,0,9,12,0,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step129926 : Forces 14 118 13 [3,1,10,0,9,12,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step159110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159111⟩, True.intro⟩, True.intro⟩, step159112⟩, True.intro⟩, step159113⟩, True.intro⟩, step159114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129927 : Forces 14 118 13 [3,1,10,0,9,0,12,6,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step129928 : Forces 14 118 13 [3,1,10,0,9,0,0,6,12,8,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x366ad4356918b4154c831468a41852082902),(2,p 0x3c63182108)] ?_
  decide +kernel

theorem step129929 : Forces 14 118 13 [3,1,10,0,9,0,0,6,0,8,12,5,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a089e318a2c420c2104)] ?_
  decide +kernel

theorem step81711 : Forces 14 118 12 [3,1,10,0,9,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129925⟩, True.intro⟩, step129926⟩, step129927⟩, True.intro⟩, step129928⟩, True.intro⟩, step129929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42773 : Forces 14 118 11 [3,1,10,0,9,0,0,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step81711
  decide +kernel

theorem step42774 : Forces 14 118 11 [3,1,0,10,9,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8d9894154c8314418834618828c2),(1,p 0x6cd5a8d9694154c831439882c518828c2),(1,p 0x6cd5a8b94941344831431882c518820c2),(1,p 0x6cd5a8a949413447314318824418820c2)] ?_
  decide +kernel

theorem step81712 : Forces 14 118 12 [3,1,0,0,9,10,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step159115 : Forces 14 118 14 [3,1,11,0,9,10,0,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159116 : Forces 14 118 14 [3,1,11,13,9,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step159117 : Forces 14 118 14 [3,1,11,0,9,10,13,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step159118 : Forces 14 118 14 [3,1,11,0,9,10,0,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step159119 : Forces 14 118 14 [3,1,11,0,9,10,0,6,0,8,13,5,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc2c420c2104)] ?_
  decide +kernel

theorem step129930 : Forces 14 118 13 [3,1,11,0,9,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step159115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159116⟩, True.intro⟩, True.intro⟩, step159117⟩, True.intro⟩, step159118⟩, True.intro⟩, step159119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81713 : Forces 14 118 12 [3,1,11,0,9,10,0,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step129930
  decide +kernel

theorem step81714 : Forces 14 118 12 [3,1,0,11,9,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0x366ad46cd4a0a94730939441c834618830c2),(209,p 0x366ad46cd4a0a92730839441c834618830c2),(833,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step129931 : Forces 14 118 13 [3,1,0,0,9,10,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172853 : Forces 14 118 15 [3,1,12,0,9,10,11,6,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172854 : Forces 14 118 15 [3,1,12,14,9,10,11,6,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step180378 : Forces 14 118 16 [3,1,12,0,9,10,11,6,14,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180379 : Forces 14 118 16 [3,1,12,15,9,10,11,6,14,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step180380 : Forces 14 118 16 [3,1,12,0,9,10,11,6,14,8,15,5,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step172855 : Forces 14 118 15 [3,1,12,0,9,10,11,6,14,8,0,5,2] [] Required := by
  refine splitGap ?_ step180378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172856 : Forces 14 118 15 [3,1,12,0,9,10,11,6,0,8,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step159120 : Forces 14 118 14 [3,1,12,0,9,10,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step172853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172855⟩, True.intro⟩, step172856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129932 : Forces 14 118 13 [3,1,12,0,9,10,11,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159120
  decide +kernel

theorem step129933 : Forces 14 118 13 [3,1,0,12,9,10,11,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step129934 : Forces 14 118 13 [3,1,0,0,9,10,11,6,12,8,0,5,2] [] Required := by
  refine priced 10003 [(755,p 0x366ad435691ab40f34618830c2),(188,p 0xd96b5091c318818c2),(189,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step129935 : Forces 14 118 13 [3,1,0,0,9,10,11,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step81715 : Forces 14 118 12 [3,1,0,0,9,10,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129932⟩, step129933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129934⟩, True.intro⟩, step129935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81716 : Forces 14 118 12 [3,1,0,0,9,10,0,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step81717 : Forces 14 118 12 [3,1,0,0,9,10,0,6,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step42775 : Forces 14 118 11 [3,1,0,0,9,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step81712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81713⟩, step81714⟩, True.intro⟩, True.intro⟩, step81715⟩, True.intro⟩, step81716⟩, True.intro⟩, step81717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81718 : Forces 14 118 12 [3,1,0,0,9,0,10,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81719 : Forces 14 118 12 [3,1,11,0,9,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e44831468a41852082902),(1053,p 0x366ad454a4a04a4e44731458841842082102),(1053,p 0x94a4318c)] ?_
  decide +kernel

theorem step81720 : Forces 14 118 12 [3,1,0,11,9,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 10000 [(256,p 0x366ad46cb4a0524e4c831441882c518828c2),(257,p 0x366ad46cb4a0524e4c831439882c518828c2),(256,p 0x366ad45ca4a0524e44831439882c518828c2),(513,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step129936 : Forces 14 118 13 [3,1,0,0,9,11,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129937 : Forces 14 118 13 [3,1,12,0,9,11,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step129938 : Forces 14 118 13 [3,1,0,12,9,11,10,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step129939 : Forces 14 118 13 [3,1,0,0,9,11,10,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step129940 : Forces 14 118 13 [3,1,0,0,9,11,10,6,0,8,12,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step81721 : Forces 14 118 12 [3,1,0,0,9,11,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129937⟩, step129938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129939⟩, True.intro⟩, step129940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81722 : Forces 14 118 12 [3,1,0,0,9,0,10,6,11,8,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81723 : Forces 14 118 12 [3,1,0,0,9,0,10,6,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42776 : Forces 14 118 11 [3,1,0,0,9,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step81718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81719⟩, step81720⟩, True.intro⟩, step81721⟩, True.intro⟩, True.intro⟩, step81722⟩, True.intro⟩, step81723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42777 : Forces 14 118 11 [3,1,0,0,9,0,0,6,10,8,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34618830c2),(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a992628d2c518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step42778 : Forces 14 118 11 [3,1,0,0,9,0,0,6,0,8,10,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1b2d282a890628f2c518828c2),(476,p 0x1729282288e628d24418820c2),(953,p 0x1525282278c628b1c318818c2),(476,p 0x3c63182108)] ?_
  decide +kernel

theorem step22594 : Forces 14 118 10 [3,1,0,0,9,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step42772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42773⟩, step42774⟩, True.intro⟩, step42775⟩, step42776⟩, True.intro⟩, step42777⟩, True.intro⟩, step42778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42779 : Forces 14 118 11 [3,1,0,0,0,9,0,6,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step42780 : Forces 14 118 11 [3,1,10,0,0,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94941320e61a58841842082102),(1666,p 0x4a521ce7162108),(3334,p 0x294a)] ?_
  decide +kernel

theorem step42781 : Forces 14 118 11 [3,1,0,10,0,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 9996 [(180,p 0x6cd5a8d9a941728e626414834618830c2),(90,p 0x6cd5a8d9a941524e622414834618830c2),(45,p 0x6cd5a8d9a941524e622394834618830c2),(90,p 0x6cd5a8d96941524e622394834618830c2),(856,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step81724 : Forces 14 118 12 [3,1,0,0,10,9,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step159121 : Forces 14 118 14 [3,1,11,0,10,9,0,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159122 : Forces 14 118 14 [3,1,11,13,10,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step159123 : Forces 14 118 14 [3,1,11,0,10,9,13,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step159124 : Forces 14 118 14 [3,1,11,0,10,9,0,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step159125 : Forces 14 118 14 [3,1,11,0,10,9,0,6,0,8,13,5,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc2c420c2104)] ?_
  decide +kernel

theorem step129941 : Forces 14 118 13 [3,1,11,0,10,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step159121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159122⟩, True.intro⟩, True.intro⟩, step159123⟩, True.intro⟩, step159124⟩, True.intro⟩, step159125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81725 : Forces 14 118 12 [3,1,11,0,10,9,0,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step129941
  decide +kernel

theorem step81726 : Forces 14 118 12 [3,1,0,11,10,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0x366ad46cd4a0a94730939441c834618830c2),(209,p 0x366ad46cd4a0a92730839441c834618830c2),(833,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step129942 : Forces 14 118 13 [3,1,0,0,10,9,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172857 : Forces 14 118 15 [3,1,12,0,10,9,11,6,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172858 : Forces 14 118 15 [3,1,12,14,10,9,11,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step172859 : Forces 14 118 15 [3,1,12,0,10,9,11,6,14,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step172860 : Forces 14 118 15 [3,1,12,0,10,9,11,6,0,8,14,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step159126 : Forces 14 118 14 [3,1,12,0,10,9,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step172857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172859⟩, True.intro⟩, step172860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129943 : Forces 14 118 13 [3,1,12,0,10,9,11,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159126
  decide +kernel

theorem step129944 : Forces 14 118 13 [3,1,0,12,10,9,11,6,0,8,0,5,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352816938a4984a4a34618830c2),(111,p 0xd9ab51b2d2814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129945 : Forces 14 118 13 [3,1,0,0,10,9,11,6,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step129946 : Forces 14 118 13 [3,1,0,0,10,9,11,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step81727 : Forces 14 118 12 [3,1,0,0,10,9,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129943⟩, step129944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129945⟩, True.intro⟩, step129946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81728 : Forces 14 118 12 [3,1,0,0,10,9,0,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step81729 : Forces 14 118 12 [3,1,0,0,10,9,0,6,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step42782 : Forces 14 118 11 [3,1,0,0,10,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step81724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81725⟩, step81726⟩, True.intro⟩, True.intro⟩, step81727⟩, True.intro⟩, step81728⟩, True.intro⟩, step81729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81730 : Forces 14 118 12 [3,1,0,0,0,9,10,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step81731 : Forces 14 118 12 [3,1,11,0,0,9,10,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e68841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step81732 : Forces 14 118 12 [3,1,0,11,0,9,10,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(84,p 0x366ad46cd4a0624e292626414834618830c2),(168,p 0x366ad46cc4a0524e292626414834618830c2),(84,p 0x366ad46cc4a0524e292626414834618828c2),(1009,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step129947 : Forces 14 118 13 [3,1,0,0,11,9,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129948 : Forces 14 118 13 [3,1,12,0,11,9,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step129949 : Forces 14 118 13 [3,1,0,12,11,9,10,6,0,8,0,5,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352816938a4984a4a34618830c2),(111,p 0xd9ab51b2d2814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129950 : Forces 14 118 13 [3,1,0,0,11,9,10,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step129951 : Forces 14 118 13 [3,1,0,0,11,9,10,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81733 : Forces 14 118 12 [3,1,0,0,11,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129948⟩, step129949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129950⟩, True.intro⟩, step129951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81734 : Forces 14 118 12 [3,1,0,0,0,9,10,6,11,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step81735 : Forces 14 118 12 [3,1,0,0,0,9,10,6,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42783 : Forces 14 118 11 [3,1,0,0,0,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step81730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81731⟩, step81732⟩, step81733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81734⟩, True.intro⟩, step81735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42784 : Forces 14 118 11 [3,1,0,0,0,9,0,6,10,8,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad235682a51cc4cf34618830c2),(555,p 0x1b356a2641cc3cb24418820c2)] ?_
  decide +kernel

theorem step42785 : Forces 14 118 11 [3,1,0,0,0,9,0,6,0,8,10,5,2] [] Required := by
  refine priced 10002 [(213,p 0x1b35282a49cc44f2c518828c2),(213,p 0x1729282641cc3cd24418820c2),(851,p 0x1529282641cc3cd24418820c2),(212,p 0x1529282241cc34d24418818c2),(213,p 0x1529282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22595 : Forces 14 118 10 [3,1,0,0,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step42779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42780⟩, step42781⟩, step42782⟩, True.intro⟩, step42783⟩, True.intro⟩, step42784⟩, True.intro⟩, step42785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42786 : Forces 14 118 11 [3,1,0,0,0,0,9,6,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step42787 : Forces 14 118 11 [3,1,10,0,0,0,9,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c89e68841842082102),(834,p 0x6cd5a8a94940949c89e58841842082102),(833,p 0x94a46962108)] ?_
  decide +kernel

theorem step42788 : Forces 14 118 11 [3,1,0,10,0,0,9,6,0,8,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d96940a49c9a241482c518828c2),(222,p 0x6cd5a8d96940a49c9a239482c518828c2),(223,p 0x6cd5a8b94940a49c9a239482c518828c2),(444,p 0x6cd5a8a94940949c89e314824418820c2),(222,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step81736 : Forces 14 118 12 [3,1,0,0,10,0,9,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81737 : Forces 14 118 12 [3,1,11,0,10,0,9,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step81738 : Forces 14 118 12 [3,1,0,11,10,0,9,6,0,8,0,5,2] [] Required := by
  refine priced 10000 [(256,p 0x366ad46cb4a0524e4c831441882c518828c2),(257,p 0x366ad46cb4a0524e4c831439882c518828c2),(256,p 0x366ad45ca4a0524e44831439882c518828c2),(513,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step129952 : Forces 14 118 13 [3,1,0,0,10,11,9,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129953 : Forces 14 118 13 [3,1,12,0,10,11,9,6,0,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xd9ab517292814938949868a41852082102),(1,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step129954 : Forces 14 118 13 [3,1,0,12,10,11,9,6,0,8,0,5,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352816938a4984a4a34618830c2),(111,p 0xd9ab51b2d2814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129955 : Forces 14 118 13 [3,1,0,0,10,11,9,6,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step129956 : Forces 14 118 13 [3,1,0,0,10,11,9,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step81739 : Forces 14 118 12 [3,1,0,0,10,11,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129953⟩, step129954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129955⟩, True.intro⟩, step129956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81740 : Forces 14 118 12 [3,1,0,0,10,0,9,6,11,8,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81741 : Forces 14 118 12 [3,1,0,0,10,0,9,6,0,8,11,5,2] [] Required := by
  refine priced 5 [(1,p 0xa94940949c88e628b24418818c2)] ?_
  decide +kernel

theorem step42789 : Forces 14 118 11 [3,1,0,0,10,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step81736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81737⟩, step81738⟩, True.intro⟩, step81739⟩, True.intro⟩, True.intro⟩, step81740⟩, True.intro⟩, step81741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42790 : Forces 14 118 11 [3,1,0,0,0,10,9,6,0,8,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0x6cd5a8b94940a49c4a4c44d2c518820c2),(384,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(769,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step42791 : Forces 14 118 11 [3,1,0,0,0,0,9,6,10,8,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d6916b41344d2c518820c2)] ?_
  decide +kernel

theorem step42792 : Forces 14 118 11 [3,1,0,0,0,0,9,6,0,8,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step22596 : Forces 14 118 10 [3,1,0,0,0,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step42786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42787⟩, step42788⟩, step42789⟩, step42790⟩, True.intro⟩, True.intro⟩, step42791⟩, True.intro⟩, step42792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22597 : Forces 14 118 10 [3,1,0,0,0,0,0,6,9,8,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0xd9ab50d5a46ad05554cf34618828c2),(454,p 0xd9ab50d5a45ad055544d2c518828c2)] ?_
  decide +kernel

theorem step22598 : Forces 14 118 10 [3,1,0,0,0,0,0,6,0,8,9,5,2] [] Required := by
  refine priced 10000 [(43,p 0x366a5065544f2c518828c2),(256,p 0x366a5055144d2c518828c2),(43,p 0x2e52504d13cd24418820c2),(1154,p 0x2a52504d13cd24418820c2),(42,p 0x2a52504d134b1c318818c2)] ?_
  decide +kernel

theorem step12156 : Forces 14 118 9 [3,1,0,0,0,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22592⟩, step22593⟩, step22594⟩, step22595⟩, step22596⟩, True.intro⟩, step22597⟩, True.intro⟩, step22598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22599 : Forces 14 118 10 [3,1,0,0,0,0,0,6,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step22600 : Forces 14 118 10 [3,1,9,0,0,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

end Pure14L118
