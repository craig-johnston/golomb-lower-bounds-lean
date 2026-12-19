import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10743 : Forces 14 118 9 [1,0,4,0,0,0,7,0,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f1883162882),(2,p 0x1b356a2aa9283913cd1083122082),(2,p 0xd5ac9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10744 : Forces 14 118 9 [1,8,4,0,0,0,7,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51554941c89e58a41842082102),(1666,p 0x25291a294a)] ?_
  decide +kernel

theorem step10745 : Forces 14 118 9 [1,0,4,8,0,0,7,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c99e394818a3162882),(666,p 0x6cd5a8aaa4a0e44f18a4122082)] ?_
  decide +kernel

theorem step20221 : Forces 14 118 10 [1,0,4,0,8,0,7,0,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70411 : Forces 14 118 12 [1,9,4,0,8,0,7,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step70412 : Forces 14 118 12 [1,9,4,11,8,0,7,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step116854 : Forces 14 118 13 [1,9,4,0,8,11,7,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116855 : Forces 14 118 13 [1,9,4,12,8,11,7,0,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step116856 : Forces 14 118 13 [1,9,4,0,8,11,7,12,0,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116857 : Forces 14 118 13 [1,9,4,0,8,11,7,0,12,6,0,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step116858 : Forces 14 118 13 [1,9,4,0,8,11,7,0,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step70413 : Forces 14 118 12 [1,9,4,0,8,11,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116856⟩, step116857⟩, True.intro⟩, step116858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70414 : Forces 14 118 12 [1,9,4,0,8,0,7,11,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step70415 : Forces 14 118 12 [1,9,4,0,8,0,7,0,11,6,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x366ad435692a520e4c831468c41852082902),(278,p 0x366ad435692a520e44731458a41842082102),(556,p 0x8420318c)] ?_
  decide +kernel

theorem step70416 : Forces 14 118 12 [1,9,4,0,8,0,7,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37443 : Forces 14 118 11 [1,9,4,0,8,0,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step70411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70412⟩, True.intro⟩, step70413⟩, True.intro⟩, step70414⟩, step70415⟩, True.intro⟩, step70416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20222 : Forces 14 118 10 [1,9,4,0,8,0,7,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37443
  decide +kernel

theorem step20223 : Forces 14 118 10 [1,0,4,9,8,0,7,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37444 : Forces 14 118 11 [1,0,4,0,8,9,7,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f1883162882),(2,p 0x366ad4555250710830d1083122082),(2,p 0xd5ac9a6420e10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116859 : Forces 14 118 13 [1,10,4,0,8,9,7,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116860 : Forces 14 118 13 [1,10,4,12,8,9,7,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step152005 : Forces 14 118 14 [1,10,4,0,8,9,7,12,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step152006 : Forces 14 118 14 [1,10,4,13,8,9,7,12,0,6,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step152007 : Forces 14 118 14 [1,10,4,0,8,9,7,12,13,6,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step152008 : Forces 14 118 14 [1,10,4,0,8,9,7,12,0,6,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step116861 : Forces 14 118 13 [1,10,4,0,8,9,7,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step152005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152007⟩, True.intro⟩, step152008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152009 : Forces 14 118 14 [1,10,4,0,8,9,7,0,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step152010 : Forces 14 118 14 [1,10,4,13,8,9,7,0,12,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step152011 : Forces 14 118 14 [1,10,4,0,8,9,7,13,12,6,0,3,2] [] Required := by
  refine priced 11 [(1,p 0xd9ab50d5a478c41852082902),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step152012 : Forces 14 118 14 [1,10,4,0,8,9,7,0,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step116862 : Forces 14 118 13 [1,10,4,0,8,9,7,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step152009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152011⟩, True.intro⟩, True.intro⟩, step152012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116863 : Forces 14 118 13 [1,10,4,0,8,9,7,0,0,6,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step70417 : Forces 14 118 12 [1,10,4,0,8,9,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116861⟩, step116862⟩, True.intro⟩, step116863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37445 : Forces 14 118 11 [1,10,4,0,8,9,7,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70417
  decide +kernel

theorem step37446 : Forces 14 118 11 [1,0,4,10,8,9,7,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c2105162882),(2,p 0x6cd5a8aaa4a0e2106122082),(2,p 0x6ad64d321070e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37447 : Forces 14 118 11 [1,0,4,0,8,9,7,10,0,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step37448 : Forces 14 118 11 [1,0,4,0,8,9,7,0,10,6,0,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step37449 : Forces 14 118 11 [1,0,4,0,8,9,7,0,0,6,10,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step20224 : Forces 14 118 10 [1,0,4,0,8,9,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step37444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37445⟩, True.intro⟩, step37446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37447⟩, step37448⟩, True.intro⟩, step37449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20225 : Forces 14 118 10 [1,0,4,0,8,0,7,9,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step20226 : Forces 14 118 10 [1,0,4,0,8,0,7,0,9,6,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628d1883162882),(477,p 0x1ab59321071e318a10840e1882)] ?_
  decide +kernel

theorem step20227 : Forces 14 118 10 [1,0,4,0,8,0,7,0,0,6,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f1483162882),(357,p 0x154c941c88e628b1083122082),(358,p 0x154c941c88e628b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step10746 : Forces 14 118 9 [1,0,4,0,8,0,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20222⟩, True.intro⟩, step20223⟩, True.intro⟩, step20224⟩, True.intro⟩, step20225⟩, step20226⟩, True.intro⟩, step20227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20228 : Forces 14 118 10 [1,0,4,0,0,8,7,0,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70418 : Forces 14 118 12 [1,9,4,0,0,8,7,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step70419 : Forces 14 118 12 [1,9,4,11,0,8,7,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step116864 : Forces 14 118 13 [1,9,4,0,11,8,7,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116865 : Forces 14 118 13 [1,9,4,12,11,8,7,0,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step116866 : Forces 14 118 13 [1,9,4,0,11,8,7,12,0,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step183737 : Forces 14 118 17 [1,9,4,0,11,8,7,0,12,6,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step183738 : Forces 14 118 17 [1,9,4,16,11,8,7,0,12,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step185835 : Forces 14 118 18 [1,9,4,0,11,8,7,16,12,6,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185836 : Forces 14 118 18 [1,9,4,17,11,8,7,16,12,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step185837 : Forces 14 118 18 [1,9,4,0,11,8,7,16,12,6,17,3,2] [] Required := by
  refine collision 7 9 9 13 28 ?_
  decide +kernel

theorem step183739 : Forces 14 118 17 [1,9,4,0,11,8,7,16,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step185835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183740 : Forces 14 118 17 [1,9,4,0,11,8,7,0,12,6,16,3,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step178432 : Forces 14 118 16 [1,9,4,0,11,8,7,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step183737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183739⟩, True.intro⟩, True.intro⟩, step183740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169368 : Forces 14 118 15 [1,9,4,0,11,8,7,0,12,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step178432
  decide +kernel

theorem step152013 : Forces 14 118 14 [1,9,4,0,11,8,7,0,12,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169368
  decide +kernel

theorem step116867 : Forces 14 118 13 [1,9,4,0,11,8,7,0,12,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step152013
  decide +kernel

theorem step116868 : Forces 14 118 13 [1,9,4,0,11,8,7,0,0,6,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step70420 : Forces 14 118 12 [1,9,4,0,11,8,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116866⟩, step116867⟩, True.intro⟩, step116868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70421 : Forces 14 118 12 [1,9,4,0,0,8,7,11,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a525025271e68a41842082102),(834,p 0x1b356a2a525025271e58841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step116869 : Forces 14 118 13 [1,9,4,0,0,8,7,0,11,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step116870 : Forces 14 118 13 [1,9,4,12,0,8,7,0,11,6,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a1ab495290714830f1ca40c51852882942),(278,p 0x6cd5a86ad254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step183741 : Forces 14 118 17 [1,9,4,0,12,8,7,0,11,6,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step183742 : Forces 14 118 17 [1,9,4,16,12,8,7,0,11,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step183743 : Forces 14 118 17 [1,9,4,0,12,8,7,16,11,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step183744 : Forces 14 118 17 [1,9,4,0,12,8,7,0,11,6,16,3,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step178433 : Forces 14 118 16 [1,9,4,0,12,8,7,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step183741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183743⟩, True.intro⟩, True.intro⟩, step183744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169369 : Forces 14 118 15 [1,9,4,0,12,8,7,0,11,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step178433
  decide +kernel

theorem step152014 : Forces 14 118 14 [1,9,4,0,12,8,7,0,11,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169369
  decide +kernel

theorem step116871 : Forces 14 118 13 [1,9,4,0,12,8,7,0,11,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step152014
  decide +kernel

theorem step116872 : Forces 14 118 13 [1,9,4,0,0,8,7,12,11,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a1e58841842082102),(1666,p 0x162108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step116873 : Forces 14 118 13 [1,9,4,0,0,8,7,0,11,6,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step70422 : Forces 14 118 12 [1,9,4,0,0,8,7,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step116869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116870⟩, step116871⟩, True.intro⟩, True.intro⟩, step116872⟩, True.intro⟩, True.intro⟩, step116873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70423 : Forces 14 118 12 [1,9,4,0,0,8,7,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37450 : Forces 14 118 11 [1,9,4,0,0,8,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step70418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70419⟩, step70420⟩, True.intro⟩, True.intro⟩, step70421⟩, step70422⟩, True.intro⟩, step70423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20229 : Forces 14 118 10 [1,9,4,0,0,8,7,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37450
  decide +kernel

theorem step20230 : Forces 14 118 10 [1,0,4,9,0,8,7,0,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394818a3162882),(1,p 0x366ad4555250710830f18a4122082)] ?_
  decide +kernel

theorem step37451 : Forces 14 118 11 [1,0,4,0,9,8,7,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f1883162882),(2,p 0x366ad4555250710830d1083122082),(2,p 0xd5ac9a6420e10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37452 : Forces 14 118 11 [1,10,4,0,9,8,7,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step37453 : Forces 14 118 11 [1,0,4,10,9,8,7,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c2105162882),(2,p 0x6cd5a8aaa4a0e2106122082),(2,p 0x6ad64d321070e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37454 : Forces 14 118 11 [1,0,4,0,9,8,7,10,0,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step37455 : Forces 14 118 11 [1,0,4,0,9,8,7,0,10,6,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692e520e250610828f1883162882),(172,p 0x366ad435692a520e250610828d1483122082)] ?_
  decide +kernel

theorem step37456 : Forces 14 118 11 [1,0,4,0,9,8,7,0,0,6,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step20231 : Forces 14 118 10 [1,0,4,0,9,8,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step37451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37452⟩, True.intro⟩, step37453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37454⟩, step37455⟩, True.intro⟩, step37456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20232 : Forces 14 118 10 [1,0,4,0,0,8,7,9,0,6,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20233 : Forces 14 118 10 [1,0,4,0,0,8,7,0,9,6,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step20234 : Forces 14 118 10 [1,0,4,0,0,8,7,0,0,6,9,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step10747 : Forces 14 118 9 [1,0,4,0,0,8,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20229⟩, True.intro⟩, step20230⟩, step20231⟩, True.intro⟩, True.intro⟩, step20232⟩, step20233⟩, True.intro⟩, step20234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10748 : Forces 14 118 9 [1,0,4,0,0,0,7,8,0,6,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9ab517292814939344f1883162882),(213,p 0xd9ab517292814939144d1483122082),(638,p 0xd9ab517292814939144b1483122082),(213,p 0xd9ab515292814939144b1483122082),(212,p 0xd9ab51529281293913cb1083122082),(213,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step10749 : Forces 14 118 9 [1,0,4,0,0,0,7,0,8,6,0,3,2] [] Required := by
  refine priced 10002 [(291,p 0xd9ab50d5a4b94839544f1883162882),(97,p 0xd9ab50d5a4b94839344f1883162882),(292,p 0xd9ab50d5a4a94839344f1883162882),(291,p 0xd9ab50d5a4a94839344d1483122082),(97,p 0xd9ab50d5a4a9283913cb1083122082),(97,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step10750 : Forces 14 118 9 [1,0,4,0,0,0,7,0,0,6,8,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f1483162882),(357,p 0x2a99283913cb1083122082),(358,p 0x2a99283913cb10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step4595 : Forces 14 118 8 [1,0,4,0,0,0,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step10743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10744⟩, True.intro⟩, step10745⟩, step10746⟩, step10747⟩, True.intro⟩, step10748⟩, step10749⟩, True.intro⟩, step10750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10751 : Forces 14 118 9 [1,0,4,0,0,0,0,7,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f1883162882),(2,p 0x1b356a2a52504d13cd1083122082),(2,p 0xd5ac99294113cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10752 : Forces 14 118 9 [1,8,4,0,0,0,0,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282689e58a41842082102),(1666,p 0x25291a294a)] ?_
  decide +kernel

theorem step10753 : Forces 14 118 9 [1,0,4,8,0,0,0,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(323,p 0xd9ab51b2d282a9a2394818a3162882),(322,p 0xd9ab51729282a99e314818a3162882),(161,p 0xd9ab51529282689e314814a3122082),(323,p 0x6cd5a8a94941344f18a4122082),(161,p 0x6cd5a8a94941344d14a4122082),(162,p 0x6cb5a8a9494113cd14a4122082)] ?_
  decide +kernel

theorem step20235 : Forces 14 118 10 [1,0,4,0,8,0,0,7,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70424 : Forces 14 118 12 [1,9,4,0,8,0,0,7,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step70425 : Forces 14 118 12 [1,9,4,11,8,0,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step116874 : Forces 14 118 13 [1,9,4,0,8,11,0,7,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116875 : Forces 14 118 13 [1,9,4,12,8,11,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step116876 : Forces 14 118 13 [1,9,4,0,8,11,12,7,0,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116877 : Forces 14 118 13 [1,9,4,0,8,11,0,7,12,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step116878 : Forces 14 118 13 [1,9,4,0,8,11,0,7,0,6,12,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x2e525044839858a41842082102),(1428,p 0x264a504473982108)] ?_
  decide +kernel

theorem step70426 : Forces 14 118 12 [1,9,4,0,8,11,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116875⟩, True.intro⟩, True.intro⟩, step116876⟩, True.intro⟩, step116877⟩, True.intro⟩, step116878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70427 : Forces 14 118 12 [1,9,4,0,8,0,11,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step70428 : Forces 14 118 12 [1,9,4,0,8,0,0,7,11,6,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad4356918b4154c931478c41852082902),(476,p 0x366ad4356916b4154c831468c41852082902),(477,p 0x1e318c)] ?_
  decide +kernel

theorem step70429 : Forces 14 118 12 [1,9,4,0,8,0,0,7,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37457 : Forces 14 118 11 [1,9,4,0,8,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step70424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70425⟩, True.intro⟩, step70426⟩, step70427⟩, True.intro⟩, step70428⟩, True.intro⟩, step70429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20236 : Forces 14 118 10 [1,9,4,0,8,0,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37457
  decide +kernel

theorem step20237 : Forces 14 118 10 [1,0,4,9,8,0,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37458 : Forces 14 118 11 [1,0,4,0,8,9,0,7,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116879 : Forces 14 118 13 [1,10,4,0,8,9,0,7,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116880 : Forces 14 118 13 [1,10,4,12,8,9,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step152015 : Forces 14 118 14 [1,10,4,0,8,9,12,7,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step152016 : Forces 14 118 14 [1,10,4,13,8,9,12,7,0,6,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step152017 : Forces 14 118 14 [1,10,4,0,8,9,12,7,13,6,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step152018 : Forces 14 118 14 [1,10,4,0,8,9,12,7,0,6,13,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step116881 : Forces 14 118 13 [1,10,4,0,8,9,12,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step152015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152017⟩, True.intro⟩, step152018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116882 : Forces 14 118 13 [1,10,4,0,8,9,0,7,12,6,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step116883 : Forces 14 118 13 [1,10,4,0,8,9,0,7,0,6,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step70430 : Forces 14 118 12 [1,10,4,0,8,9,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116880⟩, True.intro⟩, True.intro⟩, step116881⟩, True.intro⟩, step116882⟩, True.intro⟩, step116883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37459 : Forces 14 118 11 [1,10,4,0,8,9,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70430
  decide +kernel

theorem step37460 : Forces 14 118 11 [1,0,4,10,8,9,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37461 : Forces 14 118 11 [1,0,4,0,8,9,10,7,0,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step37462 : Forces 14 118 11 [1,0,4,0,8,9,0,7,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step37463 : Forces 14 118 11 [1,0,4,0,8,9,0,7,0,6,10,3,2] [] Required := by
  refine priced 10002 [(30,p 0xd9a941528e612728f1c831a3082),(31,p 0xd96941528e612728f1c831a3082),(427,p 0xd94941524e610728d1883162882),(183,p 0xc94941324e610728d1883162882),(183,p 0xa94941320e610728b1483122082),(122,p 0xa94941320e60e728b1483122082),(609,p 0x5494a088e730910830e1882),(61,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step20238 : Forces 14 118 10 [1,0,4,0,8,9,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step37458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37459⟩, True.intro⟩, step37460⟩, True.intro⟩, True.intro⟩, step37461⟩, True.intro⟩, step37462⟩, True.intro⟩, step37463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20239 : Forces 14 118 10 [1,0,4,0,8,0,9,7,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step20240 : Forces 14 118 10 [1,0,4,0,8,0,0,7,9,6,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step20241 : Forces 14 118 10 [1,0,4,0,8,0,0,7,0,6,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282aa92628f1c831a3082),(31,p 0x1b2d282aa92628f1c831a3082),(427,p 0x1b29282a990628d1883162882),(183,p 0x19292826990628d1883162882),(183,p 0x15292826890628b1483122082),(122,p 0x1529282688e628b1483122082),(609,p 0x1525282278c628910830e1882),(61,p 0x12948f18c60e1882)] ?_
  decide +kernel

theorem step10754 : Forces 14 118 9 [1,0,4,0,8,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20236⟩, True.intro⟩, step20237⟩, True.intro⟩, step20238⟩, step20239⟩, True.intro⟩, step20240⟩, True.intro⟩, step20241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20242 : Forces 14 118 10 [1,0,4,0,0,8,0,7,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70431 : Forces 14 118 12 [1,9,4,0,0,8,0,7,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step70432 : Forces 14 118 12 [1,9,4,11,0,8,0,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x366ad46cd4a0a9273111ca40c51862883142),(952,p 0xd9ab51529282a41cc3c62902946),(239,p 0xd9ab51529282241cc3462902946)] ?_
  decide +kernel

theorem step116884 : Forces 14 118 13 [1,9,4,0,11,8,0,7,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116885 : Forces 14 118 13 [1,9,4,12,11,8,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step116886 : Forces 14 118 13 [1,9,4,0,11,8,12,7,0,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116887 : Forces 14 118 13 [1,9,4,0,11,8,0,7,12,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step116888 : Forces 14 118 13 [1,9,4,0,11,8,0,7,0,6,12,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x2e525044839858a41842082102),(1428,p 0x264a504473982108)] ?_
  decide +kernel

theorem step70433 : Forces 14 118 12 [1,9,4,0,11,8,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116885⟩, True.intro⟩, True.intro⟩, step116886⟩, True.intro⟩, step116887⟩, True.intro⟩, step116888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70434 : Forces 14 118 12 [1,9,4,0,0,8,11,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e58a41842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step70435 : Forces 14 118 12 [1,9,4,0,0,8,0,7,11,6,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab41528e62268c41852082902),(667,p 0x1b356a1ab49528e62268c41852082902)] ?_
  decide +kernel

theorem step70436 : Forces 14 118 12 [1,9,4,0,0,8,0,7,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37464 : Forces 14 118 11 [1,9,4,0,0,8,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step70431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70432⟩, step70433⟩, True.intro⟩, step70434⟩, True.intro⟩, step70435⟩, True.intro⟩, step70436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20243 : Forces 14 118 10 [1,9,4,0,0,8,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37464
  decide +kernel

theorem step20244 : Forces 14 118 10 [1,0,4,9,0,8,0,7,0,6,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd5a8d96941528e62241481ca31a3082),(334,p 0x6cd5a8d96941524e622394818a3162882),(133,p 0x6cd5a8b94941320e61e314814a3122082),(600,p 0x366ad454a4a0990730f18a4122082),(133,p 0x366ad454a4a0890730d18a4122082),(400,p 0x25290a1082)] ?_
  decide +kernel

theorem step37465 : Forces 14 118 11 [1,0,4,0,9,8,0,7,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116889 : Forces 14 118 13 [1,10,4,0,9,8,0,7,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116890 : Forces 14 118 13 [1,10,4,12,9,8,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step152019 : Forces 14 118 14 [1,10,4,0,9,8,12,7,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step152020 : Forces 14 118 14 [1,10,4,13,9,8,12,7,0,6,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step152021 : Forces 14 118 14 [1,10,4,0,9,8,12,7,13,6,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step152022 : Forces 14 118 14 [1,10,4,0,9,8,12,7,0,6,13,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step116891 : Forces 14 118 13 [1,10,4,0,9,8,12,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step152019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152021⟩, True.intro⟩, step152022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116892 : Forces 14 118 13 [1,10,4,0,9,8,0,7,12,6,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step116893 : Forces 14 118 13 [1,10,4,0,9,8,0,7,0,6,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step70437 : Forces 14 118 12 [1,10,4,0,9,8,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116890⟩, True.intro⟩, True.intro⟩, step116891⟩, True.intro⟩, step116892⟩, True.intro⟩, step116893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37466 : Forces 14 118 11 [1,10,4,0,9,8,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70437
  decide +kernel

theorem step37467 : Forces 14 118 11 [1,0,4,10,9,8,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37468 : Forces 14 118 11 [1,0,4,0,9,8,10,7,0,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step37469 : Forces 14 118 11 [1,0,4,0,9,8,0,7,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step37470 : Forces 14 118 11 [1,0,4,0,9,8,0,7,0,6,10,3,2] [] Required := by
  refine priced 10002 [(30,p 0xd9a941528e612728f1c831a3082),(31,p 0xd96941528e612728f1c831a3082),(427,p 0xd94941524e610728d1883162882),(183,p 0xc94941324e610728d1883162882),(183,p 0xa94941320e610728b1483122082),(122,p 0xa94941320e60e728b1483122082),(609,p 0x5494a088e730910830e1882),(61,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step20245 : Forces 14 118 10 [1,0,4,0,9,8,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step37465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37466⟩, True.intro⟩, step37467⟩, True.intro⟩, True.intro⟩, step37468⟩, True.intro⟩, step37469⟩, True.intro⟩, step37470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20246 : Forces 14 118 10 [1,0,4,0,0,8,9,7,0,6,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20247 : Forces 14 118 10 [1,0,4,0,0,8,0,7,9,6,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step20248 : Forces 14 118 10 [1,0,4,0,0,8,0,7,0,6,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282a51cc4cf1c831a3082),(31,p 0x1b2d282a51cc4cf1c831a3082),(427,p 0x1b29282a49cc44d1883162882),(183,p 0x1929282649cc44d1883162882),(183,p 0x1529282641cc44b1483122082),(122,p 0x1529282641cc3cb1483122082),(609,p 0x1525282239cc34910830e1882),(61,p 0x94a439ce14a50e1882)] ?_
  decide +kernel

theorem step10755 : Forces 14 118 9 [1,0,4,0,0,8,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20243⟩, True.intro⟩, step20244⟩, step20245⟩, True.intro⟩, step20246⟩, True.intro⟩, step20247⟩, True.intro⟩, step20248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10756 : Forces 14 118 9 [1,0,4,0,0,0,8,7,0,6,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9ab517292814939344f1883162882),(213,p 0xd9ab517292814939144d1483122082),(638,p 0xd9ab517292814939144b1483122082),(213,p 0xd9ab515292814939144b1483122082),(212,p 0xd9ab51529281293913cb1083122082),(213,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step10757 : Forces 14 118 9 [1,0,4,0,0,0,0,7,8,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9ab50d5a46ad055544f1883162882),(454,p 0xd9ab50d5a45ad055344d1883162882),(455,p 0x1e318c10840e1882),(454,p 0x18c60a1082)] ?_
  decide +kernel

theorem step10758 : Forces 14 118 9 [1,0,4,0,0,0,0,7,0,6,8,3,2] [] Required := by
  refine priced 10000 [(593,p 0x365a504d344f1483162882),(85,p 0x2e5a504d33cd1483122082),(169,p 0x2e52504d33cd1083122082),(170,p 0x2e4a504d13cd1083122082),(169,p 0x264a5044f34b10830e1882),(424,p 0x99294113cd14840e1882),(85,p 0x992940f34b10840a1082),(85,p 0xa1082)] ?_
  decide +kernel

theorem step4596 : Forces 14 118 8 [1,0,4,0,0,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step10751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10752⟩, True.intro⟩, step10753⟩, step10754⟩, step10755⟩, step10756⟩, True.intro⟩, step10757⟩, True.intro⟩, step10758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4597 : Forces 14 118 8 [1,0,4,0,0,0,0,0,7,6,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1b356a1ab49755544f1883162882),(263,p 0x1b356a1ab49755344f1883162882),(263,p 0x1b356a1ab49555344d1883162882),(264,p 0x1b356a1ab4955513cb1483122082),(263,p 0x113cd14a50e1882),(526,p 0x18c60a1082)] ?_
  decide +kernel

theorem step4598 : Forces 14 118 8 [1,0,4,0,0,0,0,0,0,6,7,3,2] [] Required := by
  refine priced 10000 [(593,p 0x6d74d344f1483162882),(85,p 0x5d74d33cd1483122082),(169,p 0x5d54d33cd1083122082),(170,p 0x5d34d13cd1083122082),(169,p 0x4d344f34b10830e1882),(424,p 0x134d13cd14840e1882),(85,p 0x134cf34b10840a1082),(85,p 0xa1082)] ?_
  decide +kernel

theorem step2043 : Forces 14 118 7 [1,0,4,0,0,0,0,0,0,0,6,3,2] [] Required := by
  refine priced 10000 [(642,p 0x1b6d755344f1883162882),(67,p 0x1b6d54d13cd1883122082),(68,p 0x1b5534d13cb1483122082),(101,p 0x1b55344f34b10830e1882),(642,p 0x174d344f34910830e1882),(203,p 0x154d344d34910830e1882),(135,p 0x4a523cd14a50a1082)] ?_
  decide +kernel

theorem step2044 : Forces 14 118 7 [1,0,0,4,0,0,0,0,0,0,0,3,2] [6] Required := by
  refine priced 58 [(4,p 0x6db6d75534472906962882),(2,p 0x6db5554d13c62904922082),(2,p 0x1b5534d13c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10759 : Forces 14 118 9 [1,6,0,4,0,0,0,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6baa9a2394834518828c2),(2,p 0x36daaaa689e314824418820c2),(2,p 0xdaa9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step10760 : Forces 14 118 9 [1,6,8,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x36aaa9a279a2948)] ?_
  decide +kernel

theorem step10761 : Forces 14 118 9 [1,6,0,4,8,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(345,p 0x1b6db5d54c8314418834518828c2),(345,p 0x1b6db5534c8314398834518828c2),(344,p 0x1b6db55344831439882c518828c2),(345,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step20249 : Forces 14 118 10 [1,6,0,4,0,8,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step20250 : Forces 14 118 10 [1,6,9,4,0,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(526,p 0x36daeaa641cc3c62902946),(527,p 0x1b6d55511ce61a3148),(1579,p 0x195554d11ce61a2948)] ?_
  decide +kernel

theorem step20251 : Forces 14 118 10 [1,6,0,4,9,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xdb6daea92730839441c834518828c2),(1,p 0xdb6daa992730839439c834518828c2)] ?_
  decide +kernel

end Pure14L118
