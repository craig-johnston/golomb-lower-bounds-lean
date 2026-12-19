import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32743 : Forces 14 118 11 [1,3,0,0,9,0,0,6,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step62052 : Forces 14 118 12 [1,3,10,0,9,0,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step62053 : Forces 14 118 12 [1,3,10,11,9,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step107552 : Forces 14 118 13 [1,3,10,0,9,11,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step107553 : Forces 14 118 13 [1,3,10,12,9,11,0,6,0,8,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step176873 : Forces 14 118 16 [1,3,10,0,9,11,12,6,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176874 : Forces 14 118 16 [1,3,10,15,9,11,12,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step176875 : Forces 14 118 16 [1,3,10,0,9,11,12,6,15,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step176876 : Forces 14 118 16 [1,3,10,0,9,11,12,6,0,8,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step166712 : Forces 14 118 15 [1,3,10,0,9,11,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176875⟩, True.intro⟩, step176876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147029 : Forces 14 118 14 [1,3,10,0,9,11,12,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166712
  decide +kernel

theorem step107554 : Forces 14 118 13 [1,3,10,0,9,11,12,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147029
  decide +kernel

theorem step107555 : Forces 14 118 13 [1,3,10,0,9,11,0,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step107556 : Forces 14 118 13 [1,3,10,0,9,11,0,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step62054 : Forces 14 118 12 [1,3,10,0,9,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step107553⟩, True.intro⟩, True.intro⟩, step107554⟩, True.intro⟩, step107555⟩, True.intro⟩, step107556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107557 : Forces 14 118 13 [1,3,10,0,9,0,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step107558 : Forces 14 118 13 [1,3,10,12,9,0,11,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step176877 : Forces 14 118 16 [1,3,10,0,9,12,11,6,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176878 : Forces 14 118 16 [1,3,10,15,9,12,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step176879 : Forces 14 118 16 [1,3,10,0,9,12,11,6,15,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step176880 : Forces 14 118 16 [1,3,10,0,9,12,11,6,0,8,15,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step166713 : Forces 14 118 15 [1,3,10,0,9,12,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176879⟩, True.intro⟩, step176880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147030 : Forces 14 118 14 [1,3,10,0,9,12,11,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166713
  decide +kernel

theorem step107559 : Forces 14 118 13 [1,3,10,0,9,12,11,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147030
  decide +kernel

theorem step176881 : Forces 14 118 16 [1,3,10,0,9,0,11,6,12,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176882 : Forces 14 118 16 [1,3,10,15,9,0,11,6,12,8,0,5,2] [] Required := by
  refine collision 1 5 6 10 37 ?_
  decide +kernel

theorem step176883 : Forces 14 118 16 [1,3,10,0,9,15,11,6,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 10 26 ?_
  decide +kernel

theorem step176884 : Forces 14 118 16 [1,3,10,0,9,0,11,6,12,8,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step166714 : Forces 14 118 15 [1,3,10,0,9,0,11,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step176881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176882⟩, True.intro⟩, step176883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147031 : Forces 14 118 14 [1,3,10,0,9,0,11,6,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166714
  decide +kernel

theorem step107560 : Forces 14 118 13 [1,3,10,0,9,0,11,6,12,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147031
  decide +kernel

theorem step107561 : Forces 14 118 13 [1,3,10,0,9,0,11,6,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62055 : Forces 14 118 12 [1,3,10,0,9,0,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step107558⟩, True.intro⟩, step107559⟩, True.intro⟩, True.intro⟩, step107560⟩, True.intro⟩, step107561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107562 : Forces 14 118 13 [1,3,10,0,9,0,0,6,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step107563 : Forces 14 118 13 [1,3,10,12,9,0,0,6,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step176885 : Forces 14 118 16 [1,3,10,0,9,12,0,6,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176886 : Forces 14 118 16 [1,3,10,15,9,12,0,6,11,8,0,5,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step176887 : Forces 14 118 16 [1,3,10,0,9,12,15,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step176888 : Forces 14 118 16 [1,3,10,0,9,12,0,6,11,8,15,5,2] [] Required := by
  refine priced 9 [(1,p 0xa90730839468a41852082902)] ?_
  decide +kernel

theorem step166715 : Forces 14 118 15 [1,3,10,0,9,12,0,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176886⟩, True.intro⟩, True.intro⟩, step176887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147032 : Forces 14 118 14 [1,3,10,0,9,12,0,6,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166715
  decide +kernel

theorem step107564 : Forces 14 118 13 [1,3,10,0,9,12,0,6,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147032
  decide +kernel

theorem step107565 : Forces 14 118 13 [1,3,10,0,9,0,12,6,11,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step107566 : Forces 14 118 13 [1,3,10,0,9,0,0,6,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step62056 : Forces 14 118 12 [1,3,10,0,9,0,0,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step107562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step107563⟩, True.intro⟩, step107564⟩, step107565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62057 : Forces 14 118 12 [1,3,10,0,9,0,0,6,0,8,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step32744 : Forces 14 118 11 [1,3,10,0,9,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62053⟩, True.intro⟩, step62054⟩, step62055⟩, True.intro⟩, step62056⟩, True.intro⟩, step62057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62058 : Forces 14 118 12 [1,3,0,10,9,0,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step62059 : Forces 14 118 12 [1,3,11,10,9,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step107567 : Forces 14 118 13 [1,3,0,10,9,11,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step107568 : Forces 14 118 13 [1,3,12,10,9,11,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step147033 : Forces 14 118 14 [1,3,0,10,9,11,12,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step147034 : Forces 14 118 14 [1,3,13,10,9,11,12,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step147035 : Forces 14 118 14 [1,3,0,10,9,11,12,6,13,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step147036 : Forces 14 118 14 [1,3,0,10,9,11,12,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step107569 : Forces 14 118 13 [1,3,0,10,9,11,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147035⟩, True.intro⟩, step147036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107570 : Forces 14 118 13 [1,3,0,10,9,11,0,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step107571 : Forces 14 118 13 [1,3,0,10,9,11,0,6,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step62060 : Forces 14 118 12 [1,3,0,10,9,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107569⟩, True.intro⟩, step107570⟩, True.intro⟩, step107571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107572 : Forces 14 118 13 [1,3,0,10,9,0,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107573 : Forces 14 118 13 [1,3,12,10,9,0,11,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step147037 : Forces 14 118 14 [1,3,0,10,9,12,11,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step147038 : Forces 14 118 14 [1,3,13,10,9,12,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step147039 : Forces 14 118 14 [1,3,0,10,9,12,11,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step147040 : Forces 14 118 14 [1,3,0,10,9,12,11,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step107574 : Forces 14 118 13 [1,3,0,10,9,12,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147039⟩, True.intro⟩, step147040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147041 : Forces 14 118 14 [1,3,0,10,9,0,11,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step147042 : Forces 14 118 14 [1,3,13,10,9,0,11,6,12,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step147043 : Forces 14 118 14 [1,3,0,10,9,13,11,6,12,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147044 : Forces 14 118 14 [1,3,0,10,9,0,11,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107575 : Forces 14 118 13 [1,3,0,10,9,0,11,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step147041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147042⟩, True.intro⟩, True.intro⟩, step147043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107576 : Forces 14 118 13 [1,3,0,10,9,0,11,6,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step62061 : Forces 14 118 12 [1,3,0,10,9,0,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107573⟩, True.intro⟩, True.intro⟩, step107574⟩, True.intro⟩, True.intro⟩, step107575⟩, True.intro⟩, step107576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62062 : Forces 14 118 12 [1,3,0,10,9,0,0,6,11,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step62063 : Forces 14 118 12 [1,3,0,10,9,0,0,6,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step32745 : Forces 14 118 11 [1,3,0,10,9,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62059⟩, True.intro⟩, True.intro⟩, step62060⟩, step62061⟩, True.intro⟩, step62062⟩, True.intro⟩, step62063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62064 : Forces 14 118 12 [1,3,0,0,9,10,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step107577 : Forces 14 118 13 [1,3,11,0,9,10,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step107578 : Forces 14 118 13 [1,3,11,12,9,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step147045 : Forces 14 118 14 [1,3,11,0,9,10,12,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step147046 : Forces 14 118 14 [1,3,11,13,9,10,12,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step147047 : Forces 14 118 14 [1,3,11,0,9,10,12,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step147048 : Forces 14 118 14 [1,3,11,0,9,10,12,6,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step107579 : Forces 14 118 13 [1,3,11,0,9,10,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147047⟩, True.intro⟩, step147048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147049 : Forces 14 118 14 [1,3,11,0,9,10,0,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step147050 : Forces 14 118 14 [1,3,11,13,9,10,0,6,12,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c8)] ?_
  decide +kernel

theorem step147051 : Forces 14 118 14 [1,3,11,0,9,10,13,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step147052 : Forces 14 118 14 [1,3,11,0,9,10,0,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107580 : Forces 14 118 13 [1,3,11,0,9,10,0,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step147049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147050⟩, True.intro⟩, True.intro⟩, step147051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107581 : Forces 14 118 13 [1,3,11,0,9,10,0,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62065 : Forces 14 118 12 [1,3,11,0,9,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step107578⟩, True.intro⟩, True.intro⟩, step107579⟩, True.intro⟩, step107580⟩, True.intro⟩, step107581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107582 : Forces 14 118 13 [1,3,0,11,9,10,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step107583 : Forces 14 118 13 [1,3,12,11,9,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step147053 : Forces 14 118 14 [1,3,0,11,9,10,12,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step147054 : Forces 14 118 14 [1,3,13,11,9,10,12,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step147055 : Forces 14 118 14 [1,3,0,11,9,10,12,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step147056 : Forces 14 118 14 [1,3,0,11,9,10,12,6,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step107584 : Forces 14 118 13 [1,3,0,11,9,10,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147055⟩, True.intro⟩, step147056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107585 : Forces 14 118 13 [1,3,0,11,9,10,0,6,12,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step107586 : Forces 14 118 13 [1,3,0,11,9,10,0,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62066 : Forces 14 118 12 [1,3,0,11,9,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107584⟩, True.intro⟩, step107585⟩, True.intro⟩, step107586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107587 : Forces 14 118 13 [1,3,0,0,9,10,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step147057 : Forces 14 118 14 [1,3,12,0,9,10,11,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step147058 : Forces 14 118 14 [1,3,12,13,9,10,11,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step147059 : Forces 14 118 14 [1,3,12,0,9,10,11,6,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step147060 : Forces 14 118 14 [1,3,12,0,9,10,11,6,0,8,13,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step107588 : Forces 14 118 13 [1,3,12,0,9,10,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147059⟩, True.intro⟩, step147060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107589 : Forces 14 118 13 [1,3,0,12,9,10,11,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147061 : Forces 14 118 14 [1,3,0,0,9,10,11,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step147062 : Forces 14 118 14 [1,3,13,0,9,10,11,6,12,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step147063 : Forces 14 118 14 [1,3,0,13,9,10,11,6,12,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147064 : Forces 14 118 14 [1,3,0,0,9,10,11,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107590 : Forces 14 118 13 [1,3,0,0,9,10,11,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step147061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147062⟩, step147063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107591 : Forces 14 118 13 [1,3,0,0,9,10,11,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62067 : Forces 14 118 12 [1,3,0,0,9,10,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107588⟩, step107589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107590⟩, True.intro⟩, step107591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62068 : Forces 14 118 12 [1,3,0,0,9,10,0,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step62069 : Forces 14 118 12 [1,3,0,0,9,10,0,6,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step32746 : Forces 14 118 11 [1,3,0,0,9,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62065⟩, step62066⟩, True.intro⟩, True.intro⟩, step62067⟩, True.intro⟩, step62068⟩, True.intro⟩, step62069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62070 : Forces 14 118 12 [1,3,0,0,9,0,10,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step107592 : Forces 14 118 13 [1,3,11,0,9,0,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step107593 : Forces 14 118 13 [1,3,11,12,9,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step147065 : Forces 14 118 14 [1,3,11,0,9,12,10,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step147066 : Forces 14 118 14 [1,3,11,13,9,12,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step147067 : Forces 14 118 14 [1,3,11,0,9,12,10,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step147068 : Forces 14 118 14 [1,3,11,0,9,12,10,6,0,8,13,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step107594 : Forces 14 118 13 [1,3,11,0,9,12,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147067⟩, True.intro⟩, step147068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147069 : Forces 14 118 14 [1,3,11,0,9,0,10,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step147070 : Forces 14 118 14 [1,3,11,13,9,0,10,6,12,8,0,5,2] [] Required := by
  refine collision 1 5 6 10 36 ?_
  decide +kernel

theorem step185575 : Forces 14 118 18 [1,3,11,0,9,13,10,6,12,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185576 : Forces 14 118 18 [1,3,11,17,9,13,10,6,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step185577 : Forces 14 118 18 [1,3,11,0,9,13,10,6,12,8,17,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step182719 : Forces 14 118 17 [1,3,11,0,9,13,10,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step185575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176889 : Forces 14 118 16 [1,3,11,0,9,13,10,6,12,8,0,5,2] [] Required := by
  refine advance 6 8 ?_ step182719
  decide +kernel

theorem step166716 : Forces 14 118 15 [1,3,11,0,9,13,10,6,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176889
  decide +kernel

theorem step147071 : Forces 14 118 14 [1,3,11,0,9,13,10,6,12,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166716
  decide +kernel

theorem step147072 : Forces 14 118 14 [1,3,11,0,9,0,10,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107595 : Forces 14 118 13 [1,3,11,0,9,0,10,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step147069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147070⟩, True.intro⟩, step147071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107596 : Forces 14 118 13 [1,3,11,0,9,0,10,6,0,8,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step62071 : Forces 14 118 12 [1,3,11,0,9,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step107593⟩, True.intro⟩, step107594⟩, True.intro⟩, True.intro⟩, step107595⟩, True.intro⟩, step107596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107597 : Forces 14 118 13 [1,3,0,11,9,0,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107598 : Forces 14 118 13 [1,3,12,11,9,0,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step147073 : Forces 14 118 14 [1,3,0,11,9,12,10,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step147074 : Forces 14 118 14 [1,3,13,11,9,12,10,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step147075 : Forces 14 118 14 [1,3,0,11,9,12,10,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step147076 : Forces 14 118 14 [1,3,0,11,9,12,10,6,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step107599 : Forces 14 118 13 [1,3,0,11,9,12,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147075⟩, True.intro⟩, step147076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107600 : Forces 14 118 13 [1,3,0,11,9,0,10,6,12,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step107601 : Forces 14 118 13 [1,3,0,11,9,0,10,6,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62072 : Forces 14 118 12 [1,3,0,11,9,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107598⟩, True.intro⟩, True.intro⟩, step107599⟩, True.intro⟩, True.intro⟩, step107600⟩, True.intro⟩, step107601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107602 : Forces 14 118 13 [1,3,0,0,9,11,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step107603 : Forces 14 118 13 [1,3,12,0,9,11,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step107604 : Forces 14 118 13 [1,3,0,12,9,11,10,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step107605 : Forces 14 118 13 [1,3,0,0,9,11,10,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step107606 : Forces 14 118 13 [1,3,0,0,9,11,10,6,0,8,12,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step62073 : Forces 14 118 12 [1,3,0,0,9,11,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107603⟩, step107604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107605⟩, True.intro⟩, step107606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107607 : Forces 14 118 13 [1,3,0,0,9,0,10,6,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step107608 : Forces 14 118 13 [1,3,12,0,9,0,10,6,11,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step147077 : Forces 14 118 14 [1,3,0,12,9,0,10,6,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step147078 : Forces 14 118 14 [1,3,13,12,9,0,10,6,11,8,0,5,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step147079 : Forces 14 118 14 [1,3,0,12,9,13,10,6,11,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147080 : Forces 14 118 14 [1,3,0,12,9,0,10,6,11,8,13,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step107609 : Forces 14 118 13 [1,3,0,12,9,0,10,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step147077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147078⟩, True.intro⟩, True.intro⟩, step147079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147081 : Forces 14 118 14 [1,3,0,0,9,12,10,6,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step147082 : Forces 14 118 14 [1,3,13,0,9,12,10,6,11,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step147083 : Forces 14 118 14 [1,3,0,13,9,12,10,6,11,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step147084 : Forces 14 118 14 [1,3,0,0,9,12,10,6,11,8,13,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step107610 : Forces 14 118 13 [1,3,0,0,9,12,10,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step147081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147082⟩, step147083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107611 : Forces 14 118 13 [1,3,0,0,9,0,10,6,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step62074 : Forces 14 118 12 [1,3,0,0,9,0,10,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step107607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107608⟩, step107609⟩, True.intro⟩, step107610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62075 : Forces 14 118 12 [1,3,0,0,9,0,10,6,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32747 : Forces 14 118 11 [1,3,0,0,9,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62071⟩, step62072⟩, True.intro⟩, step62073⟩, True.intro⟩, True.intro⟩, step62074⟩, True.intro⟩, step62075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62076 : Forces 14 118 12 [1,3,0,0,9,0,0,6,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step107612 : Forces 14 118 13 [1,3,11,0,9,0,0,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step107613 : Forces 14 118 13 [1,3,11,12,9,0,0,6,10,8,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1b356a16b4954473143188)] ?_
  decide +kernel

theorem step147085 : Forces 14 118 14 [1,3,11,0,9,12,0,6,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step147086 : Forces 14 118 14 [1,3,11,13,9,12,0,6,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 10 24 ?_
  decide +kernel

theorem step185578 : Forces 14 118 18 [1,3,11,0,9,12,13,6,10,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185579 : Forces 14 118 18 [1,3,11,17,9,12,13,6,10,8,0,5,2] [] Required := by
  refine collision 2 5 6 10 37 ?_
  decide +kernel

theorem step185580 : Forces 14 118 18 [1,3,11,0,9,12,13,6,10,8,17,5,2] [] Required := by
  refine collision 7 10 10 13 24 ?_
  decide +kernel

theorem step182720 : Forces 14 118 17 [1,3,11,0,9,12,13,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step185578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176890 : Forces 14 118 16 [1,3,11,0,9,12,13,6,10,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step182720
  decide +kernel

theorem step166717 : Forces 14 118 15 [1,3,11,0,9,12,13,6,10,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176890
  decide +kernel

theorem step147087 : Forces 14 118 14 [1,3,11,0,9,12,13,6,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166717
  decide +kernel

theorem step147088 : Forces 14 118 14 [1,3,11,0,9,12,0,6,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step107614 : Forces 14 118 13 [1,3,11,0,9,12,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step147085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147086⟩, True.intro⟩, True.intro⟩, step147087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107615 : Forces 14 118 13 [1,3,11,0,9,0,12,6,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step107616 : Forces 14 118 13 [1,3,11,0,9,0,0,6,10,8,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c831478c41852082902),(2,p 0x1344731468841842082102),(2,p 0x113c63142108)] ?_
  decide +kernel

theorem step62077 : Forces 14 118 12 [1,3,11,0,9,0,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step107613⟩, True.intro⟩, step107614⟩, step107615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107617 : Forces 14 118 13 [1,3,0,11,9,0,0,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c8314398834518828c2),(2,p 0xd9ab513447314318824418820c2),(2,p 0xd5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step107618 : Forces 14 118 13 [1,3,12,11,9,0,0,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step107619 : Forces 14 118 13 [1,3,0,11,9,12,0,6,10,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step107620 : Forces 14 118 13 [1,3,0,11,9,0,12,6,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step107621 : Forces 14 118 13 [1,3,0,11,9,0,0,6,10,8,12,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62078 : Forces 14 118 12 [1,3,0,11,9,0,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107618⟩, True.intro⟩, True.intro⟩, step107619⟩, step107620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107622 : Forces 14 118 13 [1,3,0,0,9,11,0,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step107623 : Forces 14 118 13 [1,3,12,0,9,11,0,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step107624 : Forces 14 118 13 [1,3,0,12,9,11,0,6,10,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step107625 : Forces 14 118 13 [1,3,0,0,9,11,12,6,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step107626 : Forces 14 118 13 [1,3,0,0,9,11,0,6,10,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step62079 : Forces 14 118 12 [1,3,0,0,9,11,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107623⟩, step107624⟩, True.intro⟩, True.intro⟩, step107625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107627 : Forces 14 118 13 [1,3,0,0,9,0,11,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step107628 : Forces 14 118 13 [1,3,12,0,9,0,11,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step147089 : Forces 14 118 14 [1,3,0,12,9,0,11,6,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step147090 : Forces 14 118 14 [1,3,13,12,9,0,11,6,10,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147091 : Forces 14 118 14 [1,3,0,12,9,13,11,6,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 10 24 ?_
  decide +kernel

theorem step147092 : Forces 14 118 14 [1,3,0,12,9,0,11,6,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step107629 : Forces 14 118 13 [1,3,0,12,9,0,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step147089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147090⟩, True.intro⟩, True.intro⟩, step147091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147093 : Forces 14 118 14 [1,3,0,0,9,12,11,6,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step147094 : Forces 14 118 14 [1,3,13,0,9,12,11,6,10,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147095 : Forces 14 118 14 [1,3,0,13,9,12,11,6,10,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147096 : Forces 14 118 14 [1,3,0,0,9,12,11,6,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step107630 : Forces 14 118 13 [1,3,0,0,9,12,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step147093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147094⟩, step147095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107631 : Forces 14 118 13 [1,3,0,0,9,0,11,6,10,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62080 : Forces 14 118 12 [1,3,0,0,9,0,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107628⟩, step107629⟩, True.intro⟩, step107630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62081 : Forces 14 118 12 [1,3,0,0,9,0,0,6,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32748 : Forces 14 118 11 [1,3,0,0,9,0,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step62076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62077⟩, step62078⟩, True.intro⟩, step62079⟩, step62080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62082 : Forces 14 118 12 [1,3,0,0,9,0,0,6,0,8,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step62083 : Forces 14 118 12 [1,3,11,0,9,0,0,6,0,8,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step107632 : Forces 14 118 13 [1,3,0,11,9,0,0,6,0,8,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step107633 : Forces 14 118 13 [1,3,12,11,9,0,0,6,0,8,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step147097 : Forces 14 118 14 [1,3,0,11,9,12,0,6,0,8,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step147098 : Forces 14 118 14 [1,3,13,11,9,12,0,6,0,8,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step147099 : Forces 14 118 14 [1,3,0,11,9,12,13,6,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 13 25 ?_
  decide +kernel

theorem step147100 : Forces 14 118 14 [1,3,0,11,9,12,0,6,13,8,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step107634 : Forces 14 118 13 [1,3,0,11,9,12,0,6,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step147097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147099⟩, True.intro⟩, step147100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107635 : Forces 14 118 13 [1,3,0,11,9,0,12,6,0,8,10,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step107636 : Forces 14 118 13 [1,3,0,11,9,0,0,6,12,8,10,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step62084 : Forces 14 118 12 [1,3,0,11,9,0,0,6,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step107632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107633⟩, True.intro⟩, True.intro⟩, step107634⟩, step107635⟩, True.intro⟩, step107636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62085 : Forces 14 118 12 [1,3,0,0,9,11,0,6,0,8,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step62086 : Forces 14 118 12 [1,3,0,0,9,0,11,6,0,8,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step62087 : Forces 14 118 12 [1,3,0,0,9,0,0,6,11,8,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step32749 : Forces 14 118 11 [1,3,0,0,9,0,0,6,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step62082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62083⟩, step62084⟩, True.intro⟩, step62085⟩, step62086⟩, True.intro⟩, step62087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17523 : Forces 14 118 10 [1,3,0,0,9,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32744⟩, step32745⟩, True.intro⟩, step32746⟩, step32747⟩, True.intro⟩, step32748⟩, True.intro⟩, step32749⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
