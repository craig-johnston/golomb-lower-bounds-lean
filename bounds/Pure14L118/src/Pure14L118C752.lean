import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10727 : Forces 14 118 9 [1,0,4,0,7,0,0,0,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f1883162882),(2,p 0x1b356a2aaa688e628d1083122082),(2,p 0xd5ac9a689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10728 : Forces 14 118 9 [1,8,4,0,7,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab5155513c731458a41842082102),(3333,p 0x2689e318c)] ?_
  decide +kernel

theorem step10729 : Forces 14 118 9 [1,0,4,8,7,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c8314398818c3162882),(2,p 0x6cd5a8aaa9a2398a18c4122082),(2,p 0x6ad64d344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20178 : Forces 14 118 10 [1,0,4,0,7,8,0,0,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f1883162882),(2,p 0xd9ab51555320e60e728d1083122082),(2,p 0x356b269a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70354 : Forces 14 118 12 [1,9,4,0,7,8,0,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step70355 : Forces 14 118 12 [1,9,4,11,7,8,0,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step116776 : Forces 14 118 13 [1,9,4,0,7,8,11,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116777 : Forces 14 118 13 [1,9,4,12,7,8,11,0,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step116778 : Forces 14 118 13 [1,9,4,0,7,8,11,12,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x366ad454a4a068a41842082102),(556,p 0xd9ab5152528162906),(3889,p 0x4a52)] ?_
  decide +kernel

theorem step116779 : Forces 14 118 13 [1,9,4,0,7,8,11,0,12,6,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x1b356a1ab495290712830841478c41852082902),(513,p 0xd9ab5132107162106),(1539,p 0x4210)] ?_
  decide +kernel

theorem step116780 : Forces 14 118 13 [1,9,4,0,7,8,11,0,0,6,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step70356 : Forces 14 118 12 [1,9,4,0,7,8,11,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116778⟩, step116779⟩, True.intro⟩, step116780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116781 : Forces 14 118 13 [1,9,4,0,7,8,0,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116782 : Forces 14 118 13 [1,9,4,12,7,8,0,11,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step183717 : Forces 14 118 17 [1,9,4,0,7,8,12,11,0,6,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step183718 : Forces 14 118 17 [1,9,4,16,7,8,12,11,0,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step183719 : Forces 14 118 17 [1,9,4,0,7,8,12,11,16,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step183720 : Forces 14 118 17 [1,9,4,0,7,8,12,11,0,6,16,3,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step178412 : Forces 14 118 16 [1,9,4,0,7,8,12,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step183717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183719⟩, True.intro⟩, step183720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169346 : Forces 14 118 15 [1,9,4,0,7,8,12,11,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step178412
  decide +kernel

theorem step151984 : Forces 14 118 14 [1,9,4,0,7,8,12,11,0,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169346
  decide +kernel

theorem step116783 : Forces 14 118 13 [1,9,4,0,7,8,12,11,0,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151984
  decide +kernel

theorem step116784 : Forces 14 118 13 [1,9,4,0,7,8,0,11,12,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839468c41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step116785 : Forces 14 118 13 [1,9,4,0,7,8,0,11,0,6,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step70357 : Forces 14 118 12 [1,9,4,0,7,8,0,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116782⟩, True.intro⟩, True.intro⟩, step116783⟩, True.intro⟩, step116784⟩, True.intro⟩, step116785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70358 : Forces 14 118 12 [1,9,4,0,7,8,0,0,11,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a990730739468c41852082902),(1,p 0x2d6b2239ce),(3,p 0x2239ce)] ?_
  decide +kernel

theorem step70359 : Forces 14 118 12 [1,9,4,0,7,8,0,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37388 : Forces 14 118 11 [1,9,4,0,7,8,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step70354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70355⟩, True.intro⟩, True.intro⟩, step70356⟩, step70357⟩, step70358⟩, True.intro⟩, step70359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20179 : Forces 14 118 10 [1,9,4,0,7,8,0,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37388
  decide +kernel

theorem step20180 : Forces 14 118 10 [1,0,4,9,7,8,0,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46d754939841ca1ce4162882),(2,p 0x1b356a2aaa641cc1ce5122082),(2,p 0x1ab5934d11ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37389 : Forces 14 118 11 [1,0,4,0,7,8,9,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f1883162882),(2,p 0x366ad4555250710830d1083122082),(2,p 0xd5ac9a6420e10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37390 : Forces 14 118 11 [1,10,4,0,7,8,9,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step37391 : Forces 14 118 11 [1,0,4,10,7,8,9,0,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step37392 : Forces 14 118 11 [1,0,4,0,7,8,9,10,0,6,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492911c831a3082),(347,p 0xd9ab515292812938d1883122082),(764,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37393 : Forces 14 118 11 [1,0,4,0,7,8,9,0,10,6,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x366ad435692e520e250610828f1883162882),(217,p 0x356b26420e10840e1882)] ?_
  decide +kernel

theorem step37394 : Forces 14 118 11 [1,0,4,0,7,8,9,0,0,6,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step20181 : Forces 14 118 10 [1,0,4,0,7,8,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step37389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37390⟩, True.intro⟩, step37391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37392⟩, step37393⟩, True.intro⟩, step37394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37395 : Forces 14 118 11 [1,0,4,0,7,8,0,9,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37396 : Forces 14 118 11 [1,10,4,0,7,8,0,9,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step37397 : Forces 14 118 11 [1,0,4,10,7,8,0,9,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37398 : Forces 14 118 11 [1,0,4,0,7,8,10,9,0,6,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492911c831a3082),(347,p 0xd9ab515292812938d1883122082),(764,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37399 : Forces 14 118 11 [1,0,4,0,7,8,0,9,10,6,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37400 : Forces 14 118 11 [1,0,4,0,7,8,0,9,0,6,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step20182 : Forces 14 118 10 [1,0,4,0,7,8,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step37395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37396⟩, True.intro⟩, step37397⟩, True.intro⟩, True.intro⟩, step37398⟩, True.intro⟩, step37399⟩, True.intro⟩, step37400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20183 : Forces 14 118 10 [1,0,4,0,7,8,0,0,9,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step20184 : Forces 14 118 10 [1,0,4,0,7,8,0,0,0,6,9,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step10730 : Forces 14 118 9 [1,0,4,0,7,8,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20179⟩, True.intro⟩, step20180⟩, True.intro⟩, True.intro⟩, step20181⟩, step20182⟩, step20183⟩, True.intro⟩, step20184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20185 : Forces 14 118 10 [1,0,4,0,7,0,8,0,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70360 : Forces 14 118 12 [1,9,4,0,7,0,8,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step70361 : Forces 14 118 12 [1,9,4,11,7,0,8,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step116786 : Forces 14 118 13 [1,9,4,0,7,11,8,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116787 : Forces 14 118 13 [1,9,4,12,7,11,8,0,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step178413 : Forces 14 118 16 [1,9,4,0,7,11,8,12,0,6,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178414 : Forces 14 118 16 [1,9,4,15,7,11,8,12,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step183721 : Forces 14 118 17 [1,9,4,0,7,11,8,12,15,6,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183722 : Forces 14 118 17 [1,9,4,16,7,11,8,12,15,6,0,3,2] [] Required := by
  refine collision 2 5 7 9 27 ?_
  decide +kernel

theorem step183723 : Forces 14 118 17 [1,9,4,0,7,11,8,12,15,6,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step178415 : Forces 14 118 16 [1,9,4,0,7,11,8,12,15,6,0,3,2] [] Required := by
  refine splitGap ?_ step183721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178416 : Forces 14 118 16 [1,9,4,0,7,11,8,12,0,6,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step169347 : Forces 14 118 15 [1,9,4,0,7,11,8,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step178413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178415⟩, True.intro⟩, step178416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151985 : Forces 14 118 14 [1,9,4,0,7,11,8,12,0,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169347
  decide +kernel

theorem step116788 : Forces 14 118 13 [1,9,4,0,7,11,8,12,0,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151985
  decide +kernel

theorem step116789 : Forces 14 118 13 [1,9,4,0,7,11,8,0,12,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step116790 : Forces 14 118 13 [1,9,4,0,7,11,8,0,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step70362 : Forces 14 118 12 [1,9,4,0,7,11,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116788⟩, step116789⟩, True.intro⟩, step116790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116791 : Forces 14 118 13 [1,9,4,0,7,0,8,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116792 : Forces 14 118 13 [1,9,4,12,7,0,8,11,0,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step116793 : Forces 14 118 13 [1,9,4,0,7,12,8,11,0,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116794 : Forces 14 118 13 [1,9,4,0,7,0,8,11,12,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c831468c41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step116795 : Forces 14 118 13 [1,9,4,0,7,0,8,11,0,6,12,3,2] [] Required := by
  refine priced 9 [(2,p 0xa92940f18c5162906),(1,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step70363 : Forces 14 118 12 [1,9,4,0,7,0,8,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116792⟩, True.intro⟩, step116793⟩, True.intro⟩, True.intro⟩, step116794⟩, True.intro⟩, step116795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70364 : Forces 14 118 12 [1,9,4,0,7,0,8,0,11,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a520e44831468c41852082902),(1,p 0x16b588420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step70365 : Forces 14 118 12 [1,9,4,0,7,0,8,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37401 : Forces 14 118 11 [1,9,4,0,7,0,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step70360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70361⟩, True.intro⟩, step70362⟩, True.intro⟩, step70363⟩, step70364⟩, True.intro⟩, step70365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20186 : Forces 14 118 10 [1,9,4,0,7,0,8,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37401
  decide +kernel

theorem step20187 : Forces 14 118 10 [1,0,4,9,7,0,8,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37402 : Forces 14 118 11 [1,0,4,0,7,9,8,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f1883162882),(2,p 0x366ad4555250710830d1083122082),(2,p 0xd5ac9a6420e10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116796 : Forces 14 118 13 [1,10,4,0,7,9,8,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116797 : Forces 14 118 13 [1,10,4,12,7,9,8,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step151986 : Forces 14 118 14 [1,10,4,0,7,9,8,12,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151987 : Forces 14 118 14 [1,10,4,13,7,9,8,12,0,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step186590 : Forces 14 118 19 [1,10,4,0,7,9,8,12,13,6,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186591 : Forces 14 118 19 [1,10,4,18,7,9,8,12,13,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step186592 : Forces 14 118 19 [1,10,4,0,7,9,8,12,13,6,18,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step185828 : Forces 14 118 18 [1,10,4,0,7,9,8,12,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step186590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183724 : Forces 14 118 17 [1,10,4,0,7,9,8,12,13,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step185828
  decide +kernel

theorem step178417 : Forces 14 118 16 [1,10,4,0,7,9,8,12,13,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183724
  decide +kernel

theorem step169348 : Forces 14 118 15 [1,10,4,0,7,9,8,12,13,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178417
  decide +kernel

theorem step151988 : Forces 14 118 14 [1,10,4,0,7,9,8,12,13,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169348
  decide +kernel

theorem step151989 : Forces 14 118 14 [1,10,4,0,7,9,8,12,0,6,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step116798 : Forces 14 118 13 [1,10,4,0,7,9,8,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151988⟩, True.intro⟩, step151989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116799 : Forces 14 118 13 [1,10,4,0,7,9,8,0,12,6,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab495290712830841478c41852082902),(2,p 0xb5ac4210)] ?_
  decide +kernel

theorem step116800 : Forces 14 118 13 [1,10,4,0,7,9,8,0,0,6,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70366 : Forces 14 118 12 [1,10,4,0,7,9,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116798⟩, step116799⟩, True.intro⟩, step116800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37403 : Forces 14 118 11 [1,10,4,0,7,9,8,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70366
  decide +kernel

theorem step37404 : Forces 14 118 11 [1,0,4,10,7,9,8,0,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step37405 : Forces 14 118 11 [1,0,4,0,7,9,8,10,0,6,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492911c831a3082),(347,p 0xd9ab515292812938d1883122082),(764,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37406 : Forces 14 118 11 [1,0,4,0,7,9,8,0,10,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step37407 : Forces 14 118 11 [1,0,4,0,7,9,8,0,0,6,10,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step20188 : Forces 14 118 10 [1,0,4,0,7,9,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step37402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37403⟩, True.intro⟩, step37404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37405⟩, step37406⟩, True.intro⟩, step37407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20189 : Forces 14 118 10 [1,0,4,0,7,0,8,9,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step20190 : Forces 14 118 10 [1,0,4,0,7,0,8,0,9,6,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628d1883162882),(477,p 0x1ab59321071e318a10840e1882)] ?_
  decide +kernel

theorem step20191 : Forces 14 118 10 [1,0,4,0,7,0,8,0,0,6,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b6ca41ca92628f1c831a3082),(31,p 0x1b5ca41ca92628f1c831a3082),(427,p 0x1b54a41c990628d1883162882),(183,p 0x1954941c990628d1883162882),(183,p 0x1554941c890628b1483122082),(122,p 0x1554941c88e628b1483122082),(609,p 0x154c841c78c628910830e1882),(61,p 0x26421018c60e1882)] ?_
  decide +kernel

theorem step10731 : Forces 14 118 9 [1,0,4,0,7,0,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20186⟩, True.intro⟩, step20187⟩, True.intro⟩, step20188⟩, True.intro⟩, step20189⟩, step20190⟩, True.intro⟩, step20191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20192 : Forces 14 118 10 [1,0,4,0,7,0,0,8,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70367 : Forces 14 118 12 [1,9,4,0,7,0,0,8,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step70368 : Forces 14 118 12 [1,9,4,11,7,0,0,8,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step116801 : Forces 14 118 13 [1,9,4,0,7,11,0,8,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116802 : Forces 14 118 13 [1,9,4,12,7,11,0,8,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step178418 : Forces 14 118 16 [1,9,4,0,7,11,12,8,0,6,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178419 : Forces 14 118 16 [1,9,4,15,7,11,12,8,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step178420 : Forces 14 118 16 [1,9,4,0,7,11,12,8,15,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step178421 : Forces 14 118 16 [1,9,4,0,7,11,12,8,0,6,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step169349 : Forces 14 118 15 [1,9,4,0,7,11,12,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step178418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178420⟩, True.intro⟩, step178421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151990 : Forces 14 118 14 [1,9,4,0,7,11,12,8,0,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169349
  decide +kernel

theorem step116803 : Forces 14 118 13 [1,9,4,0,7,11,12,8,0,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151990
  decide +kernel

theorem step116804 : Forces 14 118 13 [1,9,4,0,7,11,0,8,12,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step116805 : Forces 14 118 13 [1,9,4,0,7,11,0,8,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step70369 : Forces 14 118 12 [1,9,4,0,7,11,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116802⟩, True.intro⟩, True.intro⟩, step116803⟩, True.intro⟩, step116804⟩, True.intro⟩, step116805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116806 : Forces 14 118 13 [1,9,4,0,7,0,11,8,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116807 : Forces 14 118 13 [1,9,4,12,7,0,11,8,0,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step116808 : Forces 14 118 13 [1,9,4,0,7,12,11,8,0,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116809 : Forces 14 118 13 [1,9,4,0,7,0,11,8,12,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c831468c41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step116810 : Forces 14 118 13 [1,9,4,0,7,0,11,8,0,6,12,3,2] [] Required := by
  refine priced 9 [(2,p 0xa92940f18c5162906),(1,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step70370 : Forces 14 118 12 [1,9,4,0,7,0,11,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116807⟩, True.intro⟩, step116808⟩, True.intro⟩, True.intro⟩, step116809⟩, True.intro⟩, step116810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70371 : Forces 14 118 12 [1,9,4,0,7,0,0,8,11,6,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad4356918b4154c931478c41852082902),(476,p 0x366ad4356916b4154c831468c41852082902),(477,p 0x1e318c)] ?_
  decide +kernel

theorem step70372 : Forces 14 118 12 [1,9,4,0,7,0,0,8,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37408 : Forces 14 118 11 [1,9,4,0,7,0,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step70367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70368⟩, True.intro⟩, step70369⟩, step70370⟩, True.intro⟩, step70371⟩, True.intro⟩, step70372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20193 : Forces 14 118 10 [1,9,4,0,7,0,0,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37408
  decide +kernel

theorem step20194 : Forces 14 118 10 [1,0,4,9,7,0,0,8,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37409 : Forces 14 118 11 [1,0,4,0,7,9,0,8,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116811 : Forces 14 118 13 [1,10,4,0,7,9,0,8,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116812 : Forces 14 118 13 [1,10,4,12,7,9,0,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step151991 : Forces 14 118 14 [1,10,4,0,7,9,12,8,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151992 : Forces 14 118 14 [1,10,4,13,7,9,12,8,0,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step151993 : Forces 14 118 14 [1,10,4,0,7,9,12,8,13,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step151994 : Forces 14 118 14 [1,10,4,0,7,9,12,8,0,6,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step116813 : Forces 14 118 13 [1,10,4,0,7,9,12,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151993⟩, True.intro⟩, step151994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116814 : Forces 14 118 13 [1,10,4,0,7,9,0,8,12,6,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step116815 : Forces 14 118 13 [1,10,4,0,7,9,0,8,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step70373 : Forces 14 118 12 [1,10,4,0,7,9,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116812⟩, True.intro⟩, True.intro⟩, step116813⟩, True.intro⟩, step116814⟩, True.intro⟩, step116815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37410 : Forces 14 118 11 [1,10,4,0,7,9,0,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70373
  decide +kernel

theorem step37411 : Forces 14 118 11 [1,0,4,10,7,9,0,8,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37412 : Forces 14 118 11 [1,0,4,0,7,9,10,8,0,6,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492911c831a3082),(347,p 0xd9ab515292812938d1883122082),(764,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37413 : Forces 14 118 11 [1,0,4,0,7,9,0,8,10,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step37414 : Forces 14 118 11 [1,0,4,0,7,9,0,8,0,6,10,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step20195 : Forces 14 118 10 [1,0,4,0,7,9,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step37409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37410⟩, True.intro⟩, step37411⟩, True.intro⟩, True.intro⟩, step37412⟩, True.intro⟩, step37413⟩, True.intro⟩, step37414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20196 : Forces 14 118 10 [1,0,4,0,7,0,9,8,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step20197 : Forces 14 118 10 [1,0,4,0,7,0,0,8,9,6,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step20198 : Forces 14 118 10 [1,0,4,0,7,0,0,8,0,6,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282aa92628f1c831a3082),(31,p 0x1b2d282aa92628f1c831a3082),(427,p 0x1b29282a990628d1883162882),(183,p 0x19292826990628d1883162882),(183,p 0x15292826890628b1483122082),(122,p 0x1529282688e628b1483122082),(609,p 0x1525282278c628910830e1882),(61,p 0x12948f18c60e1882)] ?_
  decide +kernel

theorem step10732 : Forces 14 118 9 [1,0,4,0,7,0,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20193⟩, True.intro⟩, step20194⟩, True.intro⟩, step20195⟩, step20196⟩, True.intro⟩, step20197⟩, True.intro⟩, step20198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10733 : Forces 14 118 9 [1,0,4,0,7,0,0,0,8,6,0,3,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab50d5a4daaa92628d1883162882),(821,p 0xd9ab50d5a4aaa990628d1883162882),(75,p 0xd9ab50d5a4aa678e628b14830e1882),(74,p 0x18b5933cd18c50e1882),(523,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step10734 : Forces 14 118 9 [1,0,4,0,7,0,0,0,0,6,8,3,2] [] Required := by
  refine priced 10000 [(593,p 0x36ba6990628f1483162882),(85,p 0x2eba698e628d1483122082),(169,p 0x2eaa698e628d1083122082),(170,p 0x2e9a688e628d1083122082),(169,p 0x269a278c628b10830e1882),(424,p 0x9a689e318a14840e1882),(85,p 0x2699e318c10840a1082),(85,p 0xa1082)] ?_
  decide +kernel

theorem step4593 : Forces 14 118 8 [1,0,4,0,7,0,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step10727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10728⟩, True.intro⟩, step10729⟩, True.intro⟩, step10730⟩, step10731⟩, step10732⟩, step10733⟩, True.intro⟩, step10734⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
