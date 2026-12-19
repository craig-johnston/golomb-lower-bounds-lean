import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39714 : Forces 14 118 11 [1,6,0,0,8,0,0,4,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step76017 : Forces 14 118 12 [1,6,10,0,8,0,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76018 : Forces 14 118 12 [1,6,10,11,8,0,0,4,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step123852 : Forces 14 118 13 [1,6,10,0,8,11,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step123853 : Forces 14 118 13 [1,6,10,12,8,11,0,4,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step123854 : Forces 14 118 13 [1,6,10,0,8,11,12,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step123855 : Forces 14 118 13 [1,6,10,0,8,11,0,4,12,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step123856 : Forces 14 118 13 [1,6,10,0,8,11,0,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76019 : Forces 14 118 12 [1,6,10,0,8,11,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123853⟩, True.intro⟩, True.intro⟩, step123854⟩, True.intro⟩, step123855⟩, True.intro⟩, step123856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123857 : Forces 14 118 13 [1,6,10,0,8,0,11,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step123858 : Forces 14 118 13 [1,6,10,12,8,0,11,4,0,9,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step156118 : Forces 14 118 14 [1,6,10,0,8,12,11,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156119 : Forces 14 118 14 [1,6,10,13,8,12,11,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step156120 : Forces 14 118 14 [1,6,10,0,8,12,11,4,13,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step156121 : Forces 14 118 14 [1,6,10,0,8,12,11,4,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step123859 : Forces 14 118 13 [1,6,10,0,8,12,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156120⟩, True.intro⟩, step156121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123860 : Forces 14 118 13 [1,6,10,0,8,0,11,4,12,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step123861 : Forces 14 118 13 [1,6,10,0,8,0,11,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76020 : Forces 14 118 12 [1,6,10,0,8,0,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123858⟩, True.intro⟩, step123859⟩, True.intro⟩, True.intro⟩, step123860⟩, True.intro⟩, step123861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123862 : Forces 14 118 13 [1,6,10,0,8,0,0,4,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step123863 : Forces 14 118 13 [1,6,10,12,8,0,0,4,11,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step123864 : Forces 14 118 13 [1,6,10,0,8,12,0,4,11,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step123865 : Forces 14 118 13 [1,6,10,0,8,0,12,4,11,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step123866 : Forces 14 118 13 [1,6,10,0,8,0,0,4,11,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76021 : Forces 14 118 12 [1,6,10,0,8,0,0,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step123862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123863⟩, True.intro⟩, step123864⟩, step123865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76022 : Forces 14 118 12 [1,6,10,0,8,0,0,4,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39715 : Forces 14 118 11 [1,6,10,0,8,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76018⟩, True.intro⟩, step76019⟩, step76020⟩, True.intro⟩, step76021⟩, True.intro⟩, step76022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76023 : Forces 14 118 12 [1,6,0,10,8,0,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step76024 : Forces 14 118 12 [1,6,11,10,8,0,0,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step123867 : Forces 14 118 13 [1,6,0,10,8,11,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123868 : Forces 14 118 13 [1,6,12,10,8,11,0,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step156122 : Forces 14 118 14 [1,6,0,10,8,11,12,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156123 : Forces 14 118 14 [1,6,13,10,8,11,12,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step156124 : Forces 14 118 14 [1,6,0,10,8,11,12,4,13,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step156125 : Forces 14 118 14 [1,6,0,10,8,11,12,4,0,9,13,3,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step123869 : Forces 14 118 13 [1,6,0,10,8,11,12,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156124⟩, True.intro⟩, step156125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123870 : Forces 14 118 13 [1,6,0,10,8,11,0,4,12,9,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step156126 : Forces 14 118 14 [1,6,0,10,8,11,0,4,0,9,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156127 : Forces 14 118 14 [1,6,13,10,8,11,0,4,0,9,12,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step156128 : Forces 14 118 14 [1,6,0,10,8,11,13,4,0,9,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step156129 : Forces 14 118 14 [1,6,0,10,8,11,0,4,13,9,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step123871 : Forces 14 118 13 [1,6,0,10,8,11,0,4,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step156126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156128⟩, True.intro⟩, step156129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76025 : Forces 14 118 12 [1,6,0,10,8,11,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123869⟩, True.intro⟩, step123870⟩, True.intro⟩, step123871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123872 : Forces 14 118 13 [1,6,0,10,8,0,11,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123873 : Forces 14 118 13 [1,6,12,10,8,0,11,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step156130 : Forces 14 118 14 [1,6,0,10,8,12,11,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156131 : Forces 14 118 14 [1,6,13,10,8,12,11,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step156132 : Forces 14 118 14 [1,6,0,10,8,12,11,4,13,9,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad02c518828c2),(370,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step156133 : Forces 14 118 14 [1,6,0,10,8,12,11,4,0,9,13,3,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step123874 : Forces 14 118 13 [1,6,0,10,8,12,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156132⟩, True.intro⟩, step156133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123875 : Forces 14 118 13 [1,6,0,10,8,0,11,4,12,9,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123876 : Forces 14 118 13 [1,6,0,10,8,0,11,4,0,9,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76026 : Forces 14 118 12 [1,6,0,10,8,0,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123873⟩, True.intro⟩, True.intro⟩, step123874⟩, True.intro⟩, True.intro⟩, step123875⟩, True.intro⟩, step123876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76027 : Forces 14 118 12 [1,6,0,10,8,0,0,4,11,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step123877 : Forces 14 118 13 [1,6,0,10,8,0,0,4,0,9,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step123878 : Forces 14 118 13 [1,6,12,10,8,0,0,4,0,9,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step123879 : Forces 14 118 13 [1,6,0,10,8,12,0,4,0,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step123880 : Forces 14 118 13 [1,6,0,10,8,0,12,4,0,9,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123881 : Forces 14 118 13 [1,6,0,10,8,0,0,4,12,9,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step76028 : Forces 14 118 12 [1,6,0,10,8,0,0,4,0,9,11,3,2] [] Required := by
  refine splitGap ?_ step123877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123878⟩, True.intro⟩, True.intro⟩, step123879⟩, step123880⟩, True.intro⟩, step123881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39716 : Forces 14 118 11 [1,6,0,10,8,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76024⟩, True.intro⟩, True.intro⟩, step76025⟩, step76026⟩, True.intro⟩, step76027⟩, True.intro⟩, step76028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76029 : Forces 14 118 12 [1,6,0,0,8,10,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step76030 : Forces 14 118 12 [1,6,11,0,8,10,0,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step123882 : Forces 14 118 13 [1,6,0,11,8,10,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123883 : Forces 14 118 13 [1,6,12,11,8,10,0,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step156134 : Forces 14 118 14 [1,6,0,11,8,10,12,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156135 : Forces 14 118 14 [1,6,13,11,8,10,12,4,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step156136 : Forces 14 118 14 [1,6,0,11,8,10,12,4,13,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step156137 : Forces 14 118 14 [1,6,0,11,8,10,12,4,0,9,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step123884 : Forces 14 118 13 [1,6,0,11,8,10,12,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156136⟩, True.intro⟩, step156137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123885 : Forces 14 118 13 [1,6,0,11,8,10,0,4,12,9,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step156138 : Forces 14 118 14 [1,6,0,11,8,10,0,4,0,9,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156139 : Forces 14 118 14 [1,6,13,11,8,10,0,4,0,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step156140 : Forces 14 118 14 [1,6,0,11,8,10,13,4,0,9,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step156141 : Forces 14 118 14 [1,6,0,11,8,10,0,4,13,9,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step123886 : Forces 14 118 13 [1,6,0,11,8,10,0,4,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step156138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156140⟩, True.intro⟩, step156141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76031 : Forces 14 118 12 [1,6,0,11,8,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123884⟩, True.intro⟩, step123885⟩, True.intro⟩, step123886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123887 : Forces 14 118 13 [1,6,0,0,8,10,11,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step123888 : Forces 14 118 13 [1,6,12,0,8,10,11,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step156142 : Forces 14 118 14 [1,6,0,12,8,10,11,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156143 : Forces 14 118 14 [1,6,13,12,8,10,11,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step156144 : Forces 14 118 14 [1,6,0,12,8,10,11,4,13,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step156145 : Forces 14 118 14 [1,6,0,12,8,10,11,4,0,9,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step123889 : Forces 14 118 13 [1,6,0,12,8,10,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156144⟩, True.intro⟩, step156145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123890 : Forces 14 118 13 [1,6,0,0,8,10,11,4,12,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step123891 : Forces 14 118 13 [1,6,0,0,8,10,11,4,0,9,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76032 : Forces 14 118 12 [1,6,0,0,8,10,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123888⟩, step123889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123890⟩, True.intro⟩, step123891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76033 : Forces 14 118 12 [1,6,0,0,8,10,0,4,11,9,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step76034 : Forces 14 118 12 [1,6,0,0,8,10,0,4,0,9,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a0890730d24318818c2)] ?_
  decide +kernel

theorem step39717 : Forces 14 118 11 [1,6,0,0,8,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76030⟩, step76031⟩, True.intro⟩, True.intro⟩, step76032⟩, True.intro⟩, step76033⟩, True.intro⟩, step76034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76035 : Forces 14 118 12 [1,6,0,0,8,0,10,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step123892 : Forces 14 118 13 [1,6,11,0,8,0,10,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step123893 : Forces 14 118 13 [1,6,11,12,8,0,10,4,0,9,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step156146 : Forces 14 118 14 [1,6,11,0,8,12,10,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156147 : Forces 14 118 14 [1,6,11,13,8,12,10,4,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step156148 : Forces 14 118 14 [1,6,11,0,8,12,10,4,13,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step156149 : Forces 14 118 14 [1,6,11,0,8,12,10,4,0,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step123894 : Forces 14 118 13 [1,6,11,0,8,12,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156148⟩, True.intro⟩, step156149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156150 : Forces 14 118 14 [1,6,11,0,8,0,10,4,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step156151 : Forces 14 118 14 [1,6,11,13,8,0,10,4,12,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step156152 : Forces 14 118 14 [1,6,11,0,8,13,10,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step156153 : Forces 14 118 14 [1,6,11,0,8,0,10,4,12,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step123895 : Forces 14 118 13 [1,6,11,0,8,0,10,4,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step156150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156151⟩, True.intro⟩, step156152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123896 : Forces 14 118 13 [1,6,11,0,8,0,10,4,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76036 : Forces 14 118 12 [1,6,11,0,8,0,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123893⟩, True.intro⟩, step123894⟩, True.intro⟩, True.intro⟩, step123895⟩, True.intro⟩, step123896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123897 : Forces 14 118 13 [1,6,0,11,8,0,10,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123898 : Forces 14 118 13 [1,6,12,11,8,0,10,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step156154 : Forces 14 118 14 [1,6,0,11,8,12,10,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156155 : Forces 14 118 14 [1,6,13,11,8,12,10,4,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step156156 : Forces 14 118 14 [1,6,0,11,8,12,10,4,13,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step156157 : Forces 14 118 14 [1,6,0,11,8,12,10,4,0,9,13,3,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step123899 : Forces 14 118 13 [1,6,0,11,8,12,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156156⟩, True.intro⟩, step156157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123900 : Forces 14 118 13 [1,6,0,11,8,0,10,4,12,9,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step156158 : Forces 14 118 14 [1,6,0,11,8,0,10,4,0,9,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156159 : Forces 14 118 14 [1,6,13,11,8,0,10,4,0,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step156160 : Forces 14 118 14 [1,6,0,11,8,13,10,4,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step156161 : Forces 14 118 14 [1,6,0,11,8,0,10,4,13,9,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step123901 : Forces 14 118 13 [1,6,0,11,8,0,10,4,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step156158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156159⟩, True.intro⟩, True.intro⟩, step156160⟩, True.intro⟩, True.intro⟩, step156161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76037 : Forces 14 118 12 [1,6,0,11,8,0,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123898⟩, True.intro⟩, True.intro⟩, step123899⟩, True.intro⟩, True.intro⟩, step123900⟩, True.intro⟩, step123901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123902 : Forces 14 118 13 [1,6,0,0,8,11,10,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step123903 : Forces 14 118 13 [1,6,12,0,8,11,10,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step156162 : Forces 14 118 14 [1,6,0,12,8,11,10,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156163 : Forces 14 118 14 [1,6,13,12,8,11,10,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step156164 : Forces 14 118 14 [1,6,0,12,8,11,10,4,13,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step156165 : Forces 14 118 14 [1,6,0,12,8,11,10,4,0,9,13,3,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step123904 : Forces 14 118 13 [1,6,0,12,8,11,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156164⟩, True.intro⟩, step156165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123905 : Forces 14 118 13 [1,6,0,0,8,11,10,4,12,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step123906 : Forces 14 118 13 [1,6,0,0,8,11,10,4,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step76038 : Forces 14 118 12 [1,6,0,0,8,11,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123903⟩, step123904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123905⟩, True.intro⟩, step123906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76039 : Forces 14 118 12 [1,6,0,0,8,0,10,4,11,9,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76040 : Forces 14 118 12 [1,6,0,0,8,0,10,4,0,9,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39718 : Forces 14 118 11 [1,6,0,0,8,0,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76036⟩, step76037⟩, True.intro⟩, step76038⟩, True.intro⟩, True.intro⟩, step76039⟩, True.intro⟩, step76040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39719 : Forces 14 118 11 [1,6,0,0,8,0,0,4,10,9,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step39720 : Forces 14 118 11 [1,6,0,0,8,0,0,4,0,9,10,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21316 : Forces 14 118 10 [1,6,0,0,8,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39715⟩, step39716⟩, True.intro⟩, step39717⟩, step39718⟩, True.intro⟩, step39719⟩, True.intro⟩, step39720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39721 : Forces 14 118 11 [1,6,0,0,8,0,0,4,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step39722 : Forces 14 118 11 [1,6,10,0,8,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x32a9294113463142908),(1,p 0x2e99294113463142908),(1,p 0x2a99294113463142908),(1,p 0xa9294913463142908)] ?_
  decide +kernel

theorem step76041 : Forces 14 118 12 [1,6,0,10,8,0,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step76042 : Forces 14 118 12 [1,6,11,10,8,0,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step156166 : Forces 14 118 14 [1,6,0,10,8,11,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156167 : Forces 14 118 14 [1,6,13,10,8,11,0,4,0,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step156168 : Forces 14 118 14 [1,6,0,10,8,11,13,4,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step156169 : Forces 14 118 14 [1,6,0,10,8,11,0,4,13,0,9,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(357,p 0xa52841ce1c318818c2),(358,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step179707 : Forces 14 118 16 [1,6,0,10,8,11,0,4,0,13,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step179708 : Forces 14 118 16 [1,6,15,10,8,11,0,4,0,13,9,3,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step179709 : Forces 14 118 16 [1,6,0,10,8,11,15,4,0,13,9,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step179710 : Forces 14 118 16 [1,6,0,10,8,11,0,4,15,13,9,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step171535 : Forces 14 118 15 [1,6,0,10,8,11,0,4,0,13,9,3,2] [] Required := by
  refine splitGap ?_ step179707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179709⟩, True.intro⟩, step179710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156170 : Forces 14 118 14 [1,6,0,10,8,11,0,4,0,13,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171535
  decide +kernel

theorem step123907 : Forces 14 118 13 [1,6,0,10,8,11,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step156166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156168⟩, True.intro⟩, step156169⟩, step156170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76043 : Forces 14 118 12 [1,6,0,10,8,11,0,4,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step123907
  decide +kernel

theorem step76044 : Forces 14 118 12 [1,6,0,10,8,0,11,4,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step76045 : Forces 14 118 12 [1,6,0,10,8,0,0,4,11,0,9,3,2] [] Required := by
  refine priced 10004 [(517,p 0x1b35491aa4154c9314418834518828c2),(173,p 0x1b35491aa4154c8314398834518828c2),(1034,p 0xa52889a318a1c318818c2)] ?_
  decide +kernel

theorem step76046 : Forces 14 118 12 [1,6,0,10,8,0,0,4,0,11,9,3,2] [] Required := by
  refine priced 10004 [(455,p 0xd9a94154c8314418834518828c2),(1363,p 0x5494a089e318a24318818c2),(909,p 0x1e318c)] ?_
  decide +kernel

theorem step39723 : Forces 14 118 11 [1,6,0,10,8,0,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step76041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76042⟩, True.intro⟩, True.intro⟩, step76043⟩, step76044⟩, True.intro⟩, step76045⟩, step76046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76047 : Forces 14 118 12 [1,6,0,0,8,10,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step76048 : Forces 14 118 12 [1,6,11,0,8,10,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step156171 : Forces 14 118 14 [1,6,0,11,8,10,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156172 : Forces 14 118 14 [1,6,13,11,8,10,0,4,0,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step156173 : Forces 14 118 14 [1,6,0,11,8,10,13,4,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step156174 : Forces 14 118 14 [1,6,0,11,8,10,0,4,13,0,9,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(357,p 0xa52841ce1c318818c2),(358,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step179711 : Forces 14 118 16 [1,6,0,11,8,10,0,4,0,13,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step179712 : Forces 14 118 16 [1,6,15,11,8,10,0,4,0,13,9,3,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step179713 : Forces 14 118 16 [1,6,0,11,8,10,15,4,0,13,9,3,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step179714 : Forces 14 118 16 [1,6,0,11,8,10,0,4,15,13,9,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step171536 : Forces 14 118 15 [1,6,0,11,8,10,0,4,0,13,9,3,2] [] Required := by
  refine splitGap ?_ step179711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179713⟩, True.intro⟩, step179714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156175 : Forces 14 118 14 [1,6,0,11,8,10,0,4,0,13,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171536
  decide +kernel

theorem step123908 : Forces 14 118 13 [1,6,0,11,8,10,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step156171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156173⟩, True.intro⟩, step156174⟩, step156175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76049 : Forces 14 118 12 [1,6,0,11,8,10,0,4,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step123908
  decide +kernel

theorem step76050 : Forces 14 118 12 [1,6,0,0,8,10,11,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0x6d5292812938d24418820c2),(1053,p 0x6d5252812938d24318818c2),(526,p 0x2a992940b1c318818c2),(527,p 0x55325281618c6),(526,p 0x55325281218c6)] ?_
  decide +kernel

theorem step76051 : Forces 14 118 12 [1,6,0,0,8,10,0,4,11,0,9,3,2] [] Required := by
  refine priced 10004 [(517,p 0x1b35491aa41524e612729134518828c2),(173,p 0x1b35491aa41524e612728d34518828c2),(1034,p 0x294a10738b1c318818c2)] ?_
  decide +kernel

theorem step76052 : Forces 14 118 12 [1,6,0,0,8,10,0,4,0,11,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a0890730d24318818c2)] ?_
  decide +kernel

theorem step39724 : Forces 14 118 11 [1,6,0,0,8,10,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step76047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76048⟩, step76049⟩, True.intro⟩, True.intro⟩, step76050⟩, True.intro⟩, step76051⟩, step76052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39725 : Forces 14 118 11 [1,6,0,0,8,0,10,4,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step39726 : Forces 14 118 11 [1,6,0,0,8,0,0,4,10,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step39727 : Forces 14 118 11 [1,6,0,0,8,0,0,4,0,10,9,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21317 : Forces 14 118 10 [1,6,0,0,8,0,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step39721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39722⟩, step39723⟩, True.intro⟩, step39724⟩, step39725⟩, True.intro⟩, step39726⟩, step39727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21318 : Forces 14 118 10 [1,6,0,0,0,8,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step39728 : Forces 14 118 11 [1,6,9,0,0,8,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step39729 : Forces 14 118 11 [1,6,9,10,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b65529282641cc3462902946)] ?_
  decide +kernel

theorem step76053 : Forces 14 118 12 [1,6,9,0,10,8,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step76054 : Forces 14 118 12 [1,6,9,11,10,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step76055 : Forces 14 118 12 [1,6,9,0,10,8,11,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76056 : Forces 14 118 12 [1,6,9,0,10,8,0,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step123909 : Forces 14 118 13 [1,6,9,0,10,8,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step123910 : Forces 14 118 13 [1,6,9,12,10,8,0,4,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step123911 : Forces 14 118 13 [1,6,9,0,10,8,12,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step123912 : Forces 14 118 13 [1,6,9,0,10,8,0,4,12,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step123913 : Forces 14 118 13 [1,6,9,0,10,8,0,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76057 : Forces 14 118 12 [1,6,9,0,10,8,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123910⟩, True.intro⟩, True.intro⟩, step123911⟩, True.intro⟩, step123912⟩, True.intro⟩, step123913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76058 : Forces 14 118 12 [1,6,9,0,10,8,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39730 : Forces 14 118 11 [1,6,9,0,10,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76054⟩, True.intro⟩, True.intro⟩, step76055⟩, True.intro⟩, step76056⟩, step76057⟩, step76058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39731 : Forces 14 118 11 [1,6,9,0,0,8,10,4,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step76059 : Forces 14 118 12 [1,6,9,0,0,8,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step123914 : Forces 14 118 13 [1,6,9,11,0,8,0,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step123915 : Forces 14 118 13 [1,6,9,11,12,8,0,4,10,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step123916 : Forces 14 118 13 [1,6,9,11,0,8,12,4,10,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step123917 : Forces 14 118 13 [1,6,9,11,0,8,0,4,10,12,0,3,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step123918 : Forces 14 118 13 [1,6,9,11,0,8,0,4,10,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76060 : Forces 14 118 12 [1,6,9,11,0,8,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step123914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123915⟩, True.intro⟩, step123916⟩, True.intro⟩, True.intro⟩, step123917⟩, step123918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123919 : Forces 14 118 13 [1,6,9,0,11,8,0,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step156176 : Forces 14 118 14 [1,6,9,12,11,8,0,4,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step156177 : Forces 14 118 14 [1,6,9,12,11,8,13,4,10,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step156178 : Forces 14 118 14 [1,6,9,12,11,8,0,4,10,13,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step156179 : Forces 14 118 14 [1,6,9,12,11,8,0,4,10,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step123920 : Forces 14 118 13 [1,6,9,12,11,8,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step156176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156177⟩, True.intro⟩, True.intro⟩, step156178⟩, step156179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123921 : Forces 14 118 13 [1,6,9,0,11,8,12,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step156180 : Forces 14 118 14 [1,6,9,0,11,8,0,4,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step156181 : Forces 14 118 14 [1,6,9,13,11,8,0,4,10,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step186728 : Forces 14 118 19 [1,6,9,0,11,8,13,4,10,12,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186729 : Forces 14 118 19 [1,6,9,18,11,8,13,4,10,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step186730 : Forces 14 118 19 [1,6,9,0,11,8,13,4,10,12,18,3,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step186167 : Forces 14 118 18 [1,6,9,0,11,8,13,4,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step186728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184309 : Forces 14 118 17 [1,6,9,0,11,8,13,4,10,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step186167
  decide +kernel

theorem step179715 : Forces 14 118 16 [1,6,9,0,11,8,13,4,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184309
  decide +kernel

theorem step171537 : Forces 14 118 15 [1,6,9,0,11,8,13,4,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179715
  decide +kernel

theorem step156182 : Forces 14 118 14 [1,6,9,0,11,8,13,4,10,12,0,3,2] [] Required := by
  refine advance 7 9 ?_ step171537
  decide +kernel

theorem step156183 : Forces 14 118 14 [1,6,9,0,11,8,0,4,10,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step123922 : Forces 14 118 13 [1,6,9,0,11,8,0,4,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step156180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156181⟩, True.intro⟩, True.intro⟩, step156182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123923 : Forces 14 118 13 [1,6,9,0,11,8,0,4,10,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76061 : Forces 14 118 12 [1,6,9,0,11,8,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step123919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123920⟩, True.intro⟩, True.intro⟩, step123921⟩, True.intro⟩, True.intro⟩, step123922⟩, step123923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76062 : Forces 14 118 12 [1,6,9,0,0,8,11,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step123924 : Forces 14 118 13 [1,6,9,0,0,8,0,4,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step123925 : Forces 14 118 13 [1,6,9,12,0,8,0,4,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step156184 : Forces 14 118 14 [1,6,9,0,12,8,0,4,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step156185 : Forces 14 118 14 [1,6,9,13,12,8,0,4,10,11,0,3,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step156186 : Forces 14 118 14 [1,6,9,0,12,8,13,4,10,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step156187 : Forces 14 118 14 [1,6,9,0,12,8,0,4,10,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step123926 : Forces 14 118 13 [1,6,9,0,12,8,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step156184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156185⟩, True.intro⟩, True.intro⟩, step156186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123927 : Forces 14 118 13 [1,6,9,0,0,8,12,4,10,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step123928 : Forces 14 118 13 [1,6,9,0,0,8,0,4,10,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76063 : Forces 14 118 12 [1,6,9,0,0,8,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step123924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123925⟩, step123926⟩, True.intro⟩, step123927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76064 : Forces 14 118 12 [1,6,9,0,0,8,0,4,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39732 : Forces 14 118 11 [1,6,9,0,0,8,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76060⟩, step76061⟩, True.intro⟩, step76062⟩, True.intro⟩, True.intro⟩, step76063⟩, step76064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76065 : Forces 14 118 12 [1,6,9,0,0,8,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step123929 : Forces 14 118 13 [1,6,9,11,0,8,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step123930 : Forces 14 118 13 [1,6,9,11,12,8,0,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step123931 : Forces 14 118 13 [1,6,9,11,0,8,12,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step123932 : Forces 14 118 13 [1,6,9,11,0,8,0,4,12,10,0,3,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step123933 : Forces 14 118 13 [1,6,9,11,0,8,0,4,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76066 : Forces 14 118 12 [1,6,9,11,0,8,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123930⟩, True.intro⟩, step123931⟩, True.intro⟩, step123932⟩, True.intro⟩, step123933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123934 : Forces 14 118 13 [1,6,9,0,11,8,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step156188 : Forces 14 118 14 [1,6,9,12,11,8,0,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step156189 : Forces 14 118 14 [1,6,9,12,11,8,13,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step156190 : Forces 14 118 14 [1,6,9,12,11,8,0,4,13,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step156191 : Forces 14 118 14 [1,6,9,12,11,8,0,4,0,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step123935 : Forces 14 118 13 [1,6,9,12,11,8,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step156188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156189⟩, True.intro⟩, step156190⟩, True.intro⟩, step156191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123936 : Forces 14 118 13 [1,6,9,0,11,8,12,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step123937 : Forces 14 118 13 [1,6,9,0,11,8,0,4,12,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step123938 : Forces 14 118 13 [1,6,9,0,11,8,0,4,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76067 : Forces 14 118 12 [1,6,9,0,11,8,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123935⟩, True.intro⟩, True.intro⟩, step123936⟩, True.intro⟩, step123937⟩, True.intro⟩, step123938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76068 : Forces 14 118 12 [1,6,9,0,0,8,11,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76069 : Forces 14 118 12 [1,6,9,0,0,8,0,4,11,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step76070 : Forces 14 118 12 [1,6,9,0,0,8,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39733 : Forces 14 118 11 [1,6,9,0,0,8,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76066⟩, step76067⟩, True.intro⟩, step76068⟩, True.intro⟩, step76069⟩, True.intro⟩, step76070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39734 : Forces 14 118 11 [1,6,9,0,0,8,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21319 : Forces 14 118 10 [1,6,9,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39729⟩, step39730⟩, True.intro⟩, step39731⟩, True.intro⟩, step39732⟩, step39733⟩, step39734⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
